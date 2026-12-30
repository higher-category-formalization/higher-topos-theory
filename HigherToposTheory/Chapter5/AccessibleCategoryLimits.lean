module

public import HigherToposTheory.Chapter5.AccKappaSubcategory
public import HigherToposTheory.Chapter5.AccessibleJoyalHomotopyPullbacks
public import HigherToposTheory.Chapter5.AccessibleProducts
public import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison
public import HigherToposTheory.Chapter6.LTopLimits
import all HigherToposTheory.Chapter6.LTopLimits
import all HigherToposTheory.Chapter6.LTopProducts
import all HigherToposTheory.Chapter6.LTopSubcategory

/-!
# Small limits in `Acc` (HTT Proposition 5.4.7.3)

[HTT Proposition 5.4.7.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=467) (April 9,
2017, printed p. 449). The ∞-category `Acc` of accessible ∞-categories admits small limits, and
the inclusion `Acc ⊆ \widehat{Cat}_∞` preserves small limits.

`Acc` is the literal replete subcategory `acc.{u} ⊆ largeCatInfinity.{u}` of HTT
Definition 5.4.2.14 (`Chapter5.AccKappaSubcategory`): its objects are the accessible
∞-categories in `SSet.{u + 1}` and its morphisms are the accessible functors. It is not a full
subcategory. Shapes and accessibility ranks are `u`-small.

## Proof

The printed proof reduces, by Proposition 4.4.2.6, to pullbacks and small products, and treats
them with Theorem 4.2.4.1, Proposition 5.4.6.6 and Lemma 5.4.7.2. The same route is followed
here.

* **Products.** For a `u`-small family of accessible ∞-categories, the explicit product cone
  `largeCatInfinityProductCone` (the simplicial product with its projections) is a limit in
  `\widehat{Cat}_∞` (`isLimitDiagram_largeCatInfinityProductCone`, from Theorem 4.2.4.1). By
  Lemma 5.4.7.2 (`AccessibleProducts`) the product is accessible, the projections are
  accessible, and a functor from an accessible ∞-category into the product is accessible exactly
  when its composites with the projections are. So the cone lies in `Acc`, and it is a limit
  there by the edge-detection criterion for vertex-edge-determined subcomplexes
  (`isLimitDiagram_acc_of_detection`).
* **Pullbacks.** An arbitrary cospan in `Acc` is replaced by one whose first leg is a
  categorical fibration. The strict pullback of such a cospan is a pullback in
  `\widehat{Cat}_∞` (`isLimitDiagram_largeCatInfinityPullbackCone`). By Proposition 5.4.6.6
  (`IsJoyalHomotopyCartesian.accessibility`) the strict pullback is accessible, its projections
  are accessible, and a functor from an accessible ∞-category into it is accessible exactly
  when both composites are. So the strict pullback cone lies in `Acc` and is a limit there. An
  equivalence cylinder in `Acc` transports it back to the original cospan.
* **All small limits.** The opposite forms of Propositions 4.4.2.6 and 4.4.2.7
  (`admitsSmallLimitsOfSize_of_admitsPullbacks_and_products`,
  `preservesSmallLimitsOfSize_of_preservesPullbacks_and_products`) give all `u`-small limits in
  `Acc` and their preservation by the inclusion. Preservation holds for every limit cone in
  `Acc`, not only the ones constructed here.

The product and pullback steps follow the corresponding steps for `LTop`
(`Chapter6.LTopProducts`, `Chapter6.LTopLimits`), with the predicates of `Acc` in place of those
of `LTop`.

## Main results

* `admitsSmallLimitsOfSize_acc`, `preservesSmallLimitsOfSize_acc_ι`: HTT Proposition 5.4.7.3.
* `admitsSmallProducts_acc`, `preservesSmallProducts_acc_ι`, `admitsPullbacks_acc`,
  `preservesPullbacks_acc_ι`: the product and pullback cases.
* `isLimitDiagram_acc_of_detection`: a cone in `Acc` whose image in `\widehat{Cat}_∞` is a
  limit is a limit in `Acc` once accessible functors into its apex are detected by the legs.
-/

@[expose] public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories HigherToposTheory.RelativeNerve
open HigherToposTheory.EquivalenceCylinderBoundaryReduction
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Accessible functors -/

/-- For an accessible source, the Book's accessible functors (`κ`-continuous for some small
regular `κ`) are the functors preserving small `κ`-filtered colimits for some small regular `κ`
(`IsAccessibleFunctorInAmbient`, the predicate of Proposition 5.4.6.6). -/
theorem isAccessibleFunctor_iff_isAccessibleFunctorInAmbient_succ {C D : SSet.{u + 1}}
    [D.Quasicategory] (hC : IsAccessibleQuasicategory.{u, u + 1} C) (f : C ⟶ D) :
    IsAccessibleFunctor.{u, u + 1} f ↔ IsAccessibleFunctorInAmbient.{u, 0} f := by
  constructor
  · rintro ⟨κ, hκ⟩
    exact ⟨κ, hκ.domain.isRegular, fun hK c hc ↦ hκ.preserves_colimit hK c hc⟩
  · rintro ⟨κ, hκ, hf⟩
    obtain ⟨-, τ, hτ⟩ := hC
    have hτC : HasSmallKappaFilteredColimits.{u + 1, u, u} C τ := hτ.1
    rcases le_total κ τ with h | h
    · exact ⟨τ, ⟨hτC, inferInstance, fun hK c hc ↦ hf (hK.of_le hκ h) c hc⟩⟩
    · exact ⟨κ, ⟨hτC.of_le hκ h, inferInstance, fun hK c hc ↦ hf hK c hc⟩⟩

private theorem isAccessibleFunctor_of_eqToHom_right {X Y Y' : SSet.{u + 1}} (hY : Y = Y')
    {f : X ⟶ Y} (hf : IsAccessibleFunctor.{u, u + 1} (f ≫ eqToHom hY)) :
    IsAccessibleFunctor.{u, u + 1} f := by
  cases hY
  simpa using hf

private theorem isAccessibleFunctor_of_eqToHom_both {X X' Y Y' : SSet.{u + 1}}
    (hX : X' = X) (hY : Y = Y') {f : X ⟶ Y} (hf : IsAccessibleFunctor.{u, u + 1} f) :
    IsAccessibleFunctor.{u, u + 1} (eqToHom hX ≫ f ≫ eqToHom hY) := by
  cases hX; cases hY
  simpa using hf

/-- A categorical equivalence out of an accessible ∞-category is an accessible functor. -/
theorem isAccessibleFunctor_of_categoricalEquivalence {X Y : SSet.{u + 1}} [Y.Quasicategory]
    (hX : IsAccessibleQuasicategory.{u, u + 1} X) {e : X ⟶ Y}
    (he : SSet.categoricalEquivalences e) : IsAccessibleFunctor.{u, u + 1} e :=
  IsAccessibleFunctor.of_categoricalEquivalences_of_isAccessible hX he

/-- Precomposing with a categorical equivalence between accessible ∞-categories preserves and
reflects accessibility of functors. -/
theorem isAccessibleFunctor_comp_iff_of_categoricalEquivalence_left {X Y Z : SSet.{u + 1}}
    [X.Quasicategory] [Y.Quasicategory] [Z.Quasicategory]
    (hX : IsAccessibleQuasicategory.{u, u + 1} X) (hY : IsAccessibleQuasicategory.{u, u + 1} Y)
    {e : X ⟶ Y} (he : SSet.categoricalEquivalences e) (f : Y ⟶ Z) :
    IsAccessibleFunctor.{u, u + 1} (e ≫ f) ↔ IsAccessibleFunctor.{u, u + 1} f := by
  refine ⟨fun h ↦ ?_, fun hf ↦ (isAccessibleFunctor_of_categoricalEquivalence hX he).comp hf⟩
  obtain ⟨s, hs₁, hs₂⟩ := exists_homotopyInverse he
  have hsCat : SSet.categoricalEquivalences s := categoricalEquivalences_of_homotopyInverse hs₁ hs₂
  have hHom : AreHomotopic (s ≫ e ≫ f) f := by
    have := hs₂.comp_right f
    rwa [Category.assoc, Category.id_comp] at this
  exact ((isAccessibleFunctor_of_categoricalEquivalence hY hsCat).comp h).of_areHomotopic hHom

/-! ### Strict pullbacks along categorical fibrations (HTT Proposition 5.4.6.6) -/

/-- **HTT Proposition 5.4.6.6 for a strict pullback along a categorical fibration.** For a
cospan `X ⟶ Y ⟵ B` of accessible ∞-categories and accessible functors whose first leg is a
categorical fibration, the strict pullback is accessible, both projections are accessible, and
a functor from an accessible ∞-category into the pullback is accessible exactly when both of
its composites with the projections are. -/
theorem accessibility_pullback_of_categoricalFibration {X B Y : SSet.{u + 1}}
    [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    (p : X ⟶ Y) (q : B ⟶ Y) (hp : SSet.categoricalFibrations p)
    (hX : IsAccessibleQuasicategory.{u, u + 1} X) (hB : IsAccessibleQuasicategory.{u, u + 1} B)
    (hY : IsAccessibleQuasicategory.{u, u + 1} Y)
    (hpA : IsAccessibleFunctor.{u, u + 1} p) (hqA : IsAccessibleFunctor.{u, u + 1} q) :
    letI : (pullback p q).Quasicategory := quasicategory_pullback_of_categoricalFibration p q hp
    IsAccessibleQuasicategory.{u, u + 1} (pullback p q) ∧
      IsAccessibleFunctor.{u, u + 1} (pullback.fst p q) ∧
      IsAccessibleFunctor.{u, u + 1} (pullback.snd p q) ∧
      ∀ {Z : SSet.{u + 1}} [Z.Quasicategory], IsAccessibleQuasicategory.{u, u + 1} Z →
        ∀ f : Z ⟶ pullback p q, IsAccessibleFunctor.{u, u + 1} f ↔
          IsAccessibleFunctor.{u, u + 1} (f ≫ pullback.fst p q) ∧
            IsAccessibleFunctor.{u, u + 1} (f ≫ pullback.snd p q) := by
  let : (pullback p q).Quasicategory := quasicategory_pullback_of_categoricalFibration p q hp
  have hInd (C : SSet.{u + 1}) [C.Quasicategory] :
      IsAccessibleQuasicategory.{u, u + 1} C ↔ IsIndAccessibleQuasicategory.{u, 0} C :=
    isAccessibleQuasicategory_iff_isIndAccessibleQuasicategory.{u, 0} C
  obtain ⟨hP, hDetect, hfst, hsnd⟩ :=
    (isJoyalHomotopyCartesian_pullback_of_categoricalFibration p q hp).accessibility.{u, 0}
      ((hInd X).1 hX) ((hInd B).1 hB) ((hInd Y).1 hY)
      ((isAccessibleFunctor_iff_isAccessibleFunctorInAmbient_succ hX p).1 hpA)
      ((isAccessibleFunctor_iff_isAccessibleFunctorInAmbient_succ hB q).1 hqA)
  have hPA : IsAccessibleQuasicategory.{u, u + 1} (pullback p q) := (hInd _).2 hP
  refine ⟨hPA, (isAccessibleFunctor_iff_isAccessibleFunctorInAmbient_succ hPA _).2 hfst,
    (isAccessibleFunctor_iff_isAccessibleFunctorInAmbient_succ hPA _).2 hsnd, ?_⟩
  intro Z _ hZ f
  rw [isAccessibleFunctor_iff_isAccessibleFunctorInAmbient_succ hZ,
    isAccessibleFunctor_iff_isAccessibleFunctorInAmbient_succ hZ,
    isAccessibleFunctor_iff_isAccessibleFunctorInAmbient_succ hZ]
  exact hDetect ((hInd Z).1 hZ) f

/-! ### `Acc` as a vertex-edge-determined subcomplex -/

/-- `Acc` is determined by its vertices and edges inside `largeCatInfinity.{u}`. -/
theorem isVertexEdgeDetermined_acc : IsVertexEdgeDetermined acc.{u} := by
  rw [acc_eq_catInfinitySubcategory, accDirectSubcategory]
  exact isVertexEdgeDetermined_homotopySubcategory
    (CatInfinityHomotopySubcategory.inclusion accSpec.{u})
    (CatInfinityHomotopySubcategory.inclusion_obj_injective accSpec.{u})

/-- An edge of `largeCatInfinity.{u}` lies in `Acc` iff its endpoints are accessible
∞-categories and its underlying functor is accessible. -/
theorem mem_acc_oneSimplex_iff (e : (largeCatInfinity.{u}) _⦋1⦌) :
    e ∈ acc.{u}.obj (op ⦋1⦌) ↔
      IsAccessibleQuasicategory.{u, u + 1}
          (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e)).1 ∧
        IsAccessibleQuasicategory.{u, u + 1}
          (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e)).1 ∧
        IsAccessibleFunctor.{u, u + 1} (catInfinityOneSimplexFunctor e) :=
  mem_acc_edge_iff (Edge.mk' e)

/-- **Limit detection in `Acc`.** A left cone `q : Δ⁰ ⋆ K ⟶ Acc` whose underlying cone in
`largeCatInfinity.{u}` is a limit diagram is a limit diagram in `Acc`, provided that for every
accessible ∞-category `Z` and functor `f : Z ⟶ apex(q)` such that each composite of `f` with a
leg of the cone is accessible, `f` itself is accessible. -/
theorem isLimitDiagram_acc_of_detection {K : SSet.{u + 2}} (q : simplicialLeftCone K ⟶ acc.{u})
    (hLim : IsLimitDiagram (q ≫ acc.{u}.ι))
    (hDetect : ∀ (Z : SmallQuasicategory.{u + 1}),
      IsAccessibleQuasicategory.{u, u + 1} Z.1 →
      ∀ f : Z.1 ⟶ (catInfinity.vertexEquiv
          (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q ≫ acc.{u}.ι))).1,
      (∀ k : K _⦋0⦌,
        IsAccessibleFunctor.{u, u + 1} (f ≫
          eqToHom (congrArg (fun v ↦ (catInfinity.vertexEquiv v).1) (by
            rw [delta_yonedaEquiv, leftConeEdge, ← Category.assoc, ← Category.assoc,
              stdSimplex_δ_one_joinStdIso_inv]
            congr 1
            rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]; rfl :
            SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q ≫ acc.{u}.ι) =
              (largeCatInfinity.{u}).δ (1 : Fin 2)
                (SSet.yonedaEquiv (leftConeEdge (q ≫ acc.{u}.ι) k)))) ≫
          catInfinityOneSimplexFunctor (SSet.yonedaEquiv (leftConeEdge (q ≫ acc.{u}.ι) k)))) →
      IsAccessibleFunctor.{u, u + 1} f) :
    IsLimitDiagram q := by
  apply isLimitDiagram_of_subcomplex_edgeDetection isVertexEdgeDetermined_acc q hLim
  intro z e he₁ he₀ hComp
  rw [mem_acc_oneSimplex_iff]
  have hSrc : (largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e) =
      acc.{u}.ι.app (op ⦋0⦌) z := by
    rw [delta_yonedaEquiv, he₁, Equiv.apply_symm_apply]
  have hTgt : (largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv e) =
      SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q ≫ acc.{u}.ι) := by
    rw [delta_yonedaEquiv, he₀]
  have hZ : IsAccessibleQuasicategory.{u, u + 1} (catInfinity.vertexEquiv
      ((largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e))).1 := by
    rw [hSrc]
    exact (mem_acc_vertex_iff _).1 z.property
  have hA : IsAccessibleQuasicategory.{u, u + 1} (catInfinity.vertexEquiv
      ((largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv e))).1 := by
    rw [hTgt]
    have hMem : SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q ≫ acc.{u}.ι) ∈
        acc.{u}.obj (op ⦋0⦌) := by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q)).property
    exact (mem_acc_vertex_iff _).1 hMem
  refine ⟨hZ, hA, ?_⟩
  let Z := catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e))
  let A := catInfinity.vertexEquiv (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q ≫ acc.{u}.ι))
  have hTgtEq : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv e)) = A :=
    congrArg catInfinity.vertexEquiv hTgt
  let f : Z.1 ⟶ A.1 :=
      catInfinityOneSimplexFunctor (SSet.yonedaEquiv e) ≫ eqToHom (congrArg Subtype.val hTgtEq)
  apply isAccessibleFunctor_of_eqToHom_right (congrArg Subtype.val hTgtEq)
  apply hDetect Z hZ f
  intro k
  obtain ⟨σ, hσ₂, hσ₀, hσ₁⟩ := hComp k
  have hLong : IsAccessibleFunctor.{u, u + 1} (
      catInfinityOneSimplexFunctor (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ))) :=
    ((mem_acc_oneSimplex_iff _).1 hσ₁).2.2
  have hConeSrc : (largeCatInfinity.{u}).δ (1 : Fin 2)
      (SSet.yonedaEquiv (leftConeEdge (q ≫ acc.{u}.ι) k)) =
      SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q ≫ acc.{u}.ι) := by
    rw [delta_yonedaEquiv, leftConeEdge, ← Category.assoc, ← Category.assoc,
      stdSimplex_δ_one_joinStdIso_inv]
    congr 1
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]; rfl
  let B := catInfinity.vertexEquiv
    ((largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv (leftConeEdge (q ≫ acc.{u}.ι) k)))
  have hConeSrcEq : catInfinity.vertexEquiv
      ((largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv (leftConeEdge (q ≫ acc.{u}.ι) k))) = A :=
    congrArg catInfinity.vertexEquiv hConeSrc
  let g : A.1 ⟶ B.1 := eqToHom (congrArg Subtype.val hConeSrcEq.symm) ≫
    catInfinityOneSimplexFunctor (SSet.yonedaEquiv (leftConeEdge (q ≫ acc.{u}.ι) k))
  have hLongSrc : (largeCatInfinity.{u}).δ (1 : Fin 2)
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ)) =
      (largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e) := by
    rw [delta_yonedaEquiv, delta_yonedaEquiv, ← Category.assoc, ← hσ₂, ← Category.assoc]
    congr 1; congr 1; apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t; rfl
  have hLongTgt : (largeCatInfinity.{u}).δ (0 : Fin 2)
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ)) =
      (largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv (leftConeEdge (q ≫ acc.{u}.ι) k)) := by
    rw [delta_yonedaEquiv, delta_yonedaEquiv, ← Category.assoc, ← hσ₀, ← Category.assoc]
    congr 1
  have hLS : catInfinity.vertexEquiv
      ((largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ))) = Z :=
    congrArg catInfinity.vertexEquiv hLongSrc
  have hLT : catInfinity.vertexEquiv
      ((largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ))) = B :=
    congrArg catInfinity.vertexEquiv hLongTgt
  let h : Z.1 ⟶ B.1 := eqToHom (congrArg Subtype.val hLS.symm) ≫
    catInfinityOneSimplexFunctor (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ)) ≫
    eqToHom (congrArg Subtype.val hLT)
  have hHom : AreHomotopic h (f ≫ g) := by
    apply areHomotopic_catInfinity_twoSimplex σ
    · rw [hσ₂]
      have hEq := catInfinity_edgeEquiv_symm_eqToHom (C₀' := Z) (C₁' := A) rfl rfl
        (SSet.yonedaEquiv e) rfl hTgtEq
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hEq
      exact (Equiv.symm_apply_apply SSet.yonedaEquiv e).symm.trans hEq.symm
    · rw [hσ₀]
      have hEq := catInfinity_edgeEquiv_symm_eqToHom (C₀' := A) (C₁' := B) rfl rfl
        (SSet.yonedaEquiv (leftConeEdge (q ≫ acc.{u}.ι) k)) hConeSrcEq rfl
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hEq
      exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm.trans hEq.symm
    · have hEq := catInfinity_edgeEquiv_symm_eqToHom (C₀' := Z) (C₁' := B) rfl rfl
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ)) hLS hLT
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hEq
      exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm.trans hEq.symm
  have hAccH : IsAccessibleFunctor.{u, u + 1} h :=
    isAccessibleFunctor_of_eqToHom_both (congrArg Subtype.val hLS.symm)
      (congrArg Subtype.val hLT) hLong
  exact hAccH.of_areHomotopic hHom


/-! ### Small products (HTT Lemma 5.4.7.2) -/

/-- A functor from an accessible ∞-category into a `u`-small product of accessible
∞-categories is accessible if and only if each of its coordinates is accessible. -/
theorem isAccessibleFunctor_into_pi_iff {ι : Type (u + 1)} [Small.{u} ι] {Z : SSet.{u + 1}}
    (X : ι → SSet.{u + 1}) (hX : ∀ i, (X i).Quasicategory)
    (hZ : IsAccessibleQuasicategory.{u, u + 1} Z) (f : Z ⟶ ∏ᶜ X) :
    IsAccessibleFunctor.{u, u + 1} f ↔
      ∀ i : ι, IsAccessibleFunctor.{u, u + 1} (f ≫ Limits.Pi.π X i) :=
  AccessibleProducts.isAccessibleFunctor_pi_iff hZ hX f

private theorem isAccessibleFunctor_productConeArrow {I : Type (u + 1)} [Small.{u} I]
    (C : I → SmallQuasicategory.{u + 1})
    (hC : ∀ i, IsAccessibleQuasicategory.{u, u + 1} (C i).1)
    {x y : ProductConePoset (ULift.{u + 2} I)} (h : x ≤ y) :
    IsAccessibleFunctor.{u, u + 1} (productConeArrow C h) := by
  cases x with
  | none =>
    cases y with
    | none =>
      exact IsAccessibleFunctor.id (AccessibleProducts.isAccessibleQuasicategory_pi hC)
    | some j =>
      exact AccessibleProducts.isAccessibleFunctor_piProjection hC j.down
  | some j =>
    cases y with
    | none => exact (productConePoset_not_some_le_none h).elim
    | some k =>
      have hjk := productConePoset_some_eq h
      subst hjk
      exact IsAccessibleFunctor.id (hC j.down)

set_option maxHeartbeats 1000000 in
/-- Every edge of `simplicialLeftCone (nerve (Discrete J))` mapped by
`largeCatInfinityProductCone C` lies in `acc.{u}` when all factors `C i` are accessible ∞-categories. -/
private theorem largeCatInfinityProductCone_factors_acc {ι : Type u}
    (C : ULift.{u + 1} ι → SmallQuasicategory.{u + 1})
    (hC : ∀ i, IsAccessibleQuasicategory.{u, u + 1} (C i).1) :
    ∃ qL : simplicialLeftCone (nerve (Discrete (ULift.{u + 2} (ULift.{u + 1} ι)))) ⟶ acc.{u},
      qL ≫ acc.{u}.ι = largeCatInfinityProductCone C := by
  let I := ULift.{u + 1} ι
  let J := ULift.{u + 2} I
  let q := largeCatInfinityProductCone C
  let F := optionULiftDownFunctor I ⋙ largeCatInfinityProductFunctor C
  let P : SmallQuasicategory.{u + 1} :=
    ⟨∏ᶜ (fun i : I ↦ (C i).1), quasicategory_pi_of_factors (fun i ↦ (C i).2)⟩
  have hPAcc : IsAccessibleQuasicategory.{u, u + 1} P.1 :=
    AccessibleProducts.isAccessibleQuasicategory_pi (C := fun i : I ↦ (C i).1) hC
  have hAccObj (x : ProductConePoset J) : IsAccessibleQuasicategory.{u, u + 1} (F.obj x).1 := by
    cases x with
    | none => exact hPAcc
    | some j => exact hC j.down
  have hVert : ∀ v : (simplicialLeftCone (nerve (Discrete J))) _⦋0⦌,
      q.app (op ⦋0⦌) v ∈ acc.{u}.obj (op ⦋0⦌) := by
    intro v
    rw [mem_acc_vertex_iff]
    have hEval : catInfinity.vertexEquiv (q.app (op ⦋0⦌) v) =
        F.obj (((nerveLeftCone (productConeInPoset J)).app (op ⦋0⦌) v).obj 0) :=
      (coherentNerveVertexEquiv_eval _).trans
        (ordinaryChainSimplex_obj ((nerveMap F).app (op ⦋0⦌) _) ⟨⟨0⟩⟩)
    rw [hEval]
    exact hAccObj _
  have hEdge : ∀ e : (simplicialLeftCone (nerve (Discrete J))) _⦋1⦌,
      q.app (op ⦋1⦌) e ∈ acc.{u}.obj (op ⦋1⦌) := by
    intro e
    let arr : ComposableArrows (ProductConePoset J) 1 :=
      (nerveLeftCone (productConeInPoset J)).app (op ⦋1⦌) e
    have hSrc : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) (q.app (op ⦋1⦌) e)) =
        F.obj (arr.obj 0) := by
      have hN := NatTrans.naturality_apply (nerveMap F ≫ ordinaryToSimplicialNerve
        (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}))
        (SimplexCategory.δ (1 : Fin 2)).op arr
      have hD : (largeCatInfinity.{u}).δ (1 : Fin 2) (q.app (op ⦋1⦌) e) =
          (nerveMap F ≫ ordinaryToSimplicialNerve
            (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})).app (op ⦋0⦌)
            ((nerve (ProductConePoset J)).δ (1 : Fin 2) arr) := hN.symm
      rw [hD]
      exact (coherentNerveVertexEquiv_eval _).trans
        (ordinaryChainSimplex_obj ((nerveMap F).app (op ⦋0⦌) _) ⟨⟨0⟩⟩)
    have hTgt : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) (q.app (op ⦋1⦌) e)) =
        F.obj (arr.obj 1) := by
      have hN := NatTrans.naturality_apply (nerveMap F ≫ ordinaryToSimplicialNerve
        (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}))
        (SimplexCategory.δ (0 : Fin 2)).op arr
      have hD : (largeCatInfinity.{u}).δ (0 : Fin 2) (q.app (op ⦋1⦌) e) =
          (nerveMap F ≫ ordinaryToSimplicialNerve
            (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})).app (op ⦋0⦌)
            ((nerve (ProductConePoset J)).δ (0 : Fin 2) arr) := hN.symm
      rw [hD]
      exact (coherentNerveVertexEquiv_eval _).trans
        (ordinaryChainSimplex_obj ((nerveMap F).app (op ⦋0⦌) _) ⟨⟨0⟩⟩)
    rw [mem_acc_oneSimplex_iff]
    refine ⟨by rw [hSrc]; exact hAccObj _, by rw [hTgt]; exact hAccObj _, ?_⟩
    have hle : arr.obj 0 ≤ arr.obj 1 := leOfHom (arr.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
    let fArr := productConeArrow C hle
    have hEqF : (catInfinity.edgeEquiv (F.obj (arr.obj 0)) (F.obj (arr.obj 1)))
        ⟨SSet.yonedaEquiv.symm (q.app (op ⦋1⦌) e),
          by rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; exact hSrc,
          by rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; exact hTgt⟩ = fArr := by
      apply (catInfinity.homVertexEquiv (F.obj (arr.obj 0)) (F.obj (arr.obj 1))).symm.injective
      rw [catInfinity.edgeEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
      apply (SSet.unitHomEquiv _).symm.injective
      rw [coherentNerveEdgeEquiv_apply, Equiv.symm_apply_apply]
      have hRHS : (SSet.unitHomEquiv _).symm
          ((catInfinity.homVertexEquiv (F.obj (arr.obj 0)) (F.obj (arr.obj 1))).symm fArr) =
          catInfinity.homPointEquiv (F.obj (arr.obj 0)) (F.obj (arr.obj 1)) fArr := by
        simp [catInfinity.homVertexEquiv]
      rw [hRHS]
      have hY : SSet.yonedaEquiv (SSet.yonedaEquiv.symm (q.app (op ⦋1⦌) e)) =
          ordinaryChainSimplex ((nerveMap F).app (op ⦋1⦌) arr) := Equiv.apply_symm_apply _ _
      have hMap := ordinaryChainSimplex_map ((nerveMap F).app (op ⦋1⦌) arr)
        ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ (by decide : (0 : Fin 2) ≤ 1)
      have hFMap : (((nerveMap F).app (op ⦋1⦌) arr).map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) =
          (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv _ _ fArr) := by
        change F.map (arr.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) = _
        have hSub : arr.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) = homOfLE hle :=
          Subsingleton.elim _ _
        rw [hSub]
        exact largeCatInfinityProductFunctor_map_eq C hle
      have hGen : ∀ (G : EnrichedFunctor SSet.{u + 2} (cosimplicialThickening.{u + 2}.obj ⦋1⦌)
          catInfinitySimplicial.{u + 1}) (hG : G = ordinaryChainSimplex ((nerveMap F).app (op ⦋1⦌) arr))
          (h0 : G.obj ⟨⟨0⟩⟩ = F.obj (arr.obj 0)) (h1 : G.obj ⟨⟨1⟩⟩ = F.obj (arr.obj 1)),
          RightMappingComparison.homMap (a := ⟨⟨0⟩⟩) (b := ⟨⟨1⟩⟩) G h0 h1 =
            SemiCartesianMonoidalCategory.toUnit _ ≫ catInfinity.homPointEquiv _ _ fArr := by
        rintro G rfl h0 h1
        change (ordinaryChainSimplex ((nerveMap F).app (op ⦋1⦌) arr)).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫ 𝟙 _ = _
        rw [Category.comp_id, hMap, hFMap, Equiv.apply_symm_apply]
      have hHomMap := hGen _ hY (by rw [hY]; rfl) (by rw [hY]; rfl)
      rw [hHomMap, ← Category.assoc,
        show coherentIntervalPathIso.hom ≫ SemiCartesianMonoidalCategory.toUnit _ = 𝟙 (𝟙_ SSet.{u + 2}) from
          SemiCartesianMonoidalCategory.toUnit_unique _ _, Category.id_comp]
    have hEdgeF : catInfinityOneSimplexFunctor (q.app (op ⦋1⦌) e) =
        eqToHom (congrArg Subtype.val hSrc) ≫ fArr ≫ eqToHom (congrArg Subtype.val hTgt.symm) := by
      have h := catInfinity_edgeEquiv_symm_eqToHom (C₀' := F.obj (arr.obj 0))
        (C₁' := F.obj (arr.obj 1)) rfl rfl (q.app (op ⦋1⦌) e) hSrc hTgt
      let ce : CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from F.obj (arr.obj 0))
          (F.obj (arr.obj 1)) :=
        ⟨SSet.yonedaEquiv.symm (q.app (op ⦋1⦌) e),
          by rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; exact hSrc,
          by rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; exact hTgt⟩
      have h' := congrArg (catInfinity.edgeEquiv (F.obj (arr.obj 0)) (F.obj (arr.obj 1)))
        (Subtype.ext h.symm : ce = (catInfinity.edgeEquiv (F.obj (arr.obj 0)) (F.obj (arr.obj 1))).symm _)
      rw [Equiv.apply_symm_apply] at h'
      have h'' := h'.symm.trans hEqF
      have hCancel := congrArg (fun m ↦ eqToHom (congrArg Subtype.val hSrc) ≫ m ≫
        eqToHom (congrArg Subtype.val hTgt.symm)) h''
      simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.comp_id] using hCancel
    rw [hEdgeF]
    exact isAccessibleFunctor_of_eqToHom_both (congrArg Subtype.val hSrc) (congrArg Subtype.val hTgt.symm)
      (isAccessibleFunctor_productConeArrow C hC hle)
  refine ⟨Subcomplex.lift q (by
    rintro d _ ⟨x, rfl⟩
    cases d with
    | op d =>
      apply isVertexEdgeDetermined_acc.{u} (q.app (op d) x)
      · intro v
        have := NatTrans.naturality_apply q (SimplexCategory.const ⦋0⦌ d v).op x
        rw [← this]; exact hVert _
      · intro α
        have := NatTrans.naturality_apply q α.op x
        rw [← this]; exact hEdge _), Subcomplex.lift_ι _ _⟩

/-- **Products in `Acc` (HTT Lemma 5.4.7.2).** For a `u`-small family of accessible
∞-categories `C i`, the product `∏ C i` with its projections, i.e. the cone
`largeCatInfinityProductCone C` in `\widehat{Cat}_∞` (with apex
`largeCatInfinityProductCone_point` and legs `largeCatInfinityProductCone_edge`), factors through
`Acc` and is a product (limit) diagram there. -/
theorem exists_isLimitDiagram_acc_productCone {ι : Type u}
    (C : ULift.{u + 1} ι → SmallQuasicategory.{u + 1})
    (hC : ∀ i, IsAccessibleQuasicategory.{u, u + 1} (C i).1) :
    ∃ q : simplicialLeftCone (nerve (Discrete (ULift.{u + 2} (ULift.{u + 1} ι)))) ⟶ acc.{u},
      q ≫ acc.{u}.ι = largeCatInfinityProductCone C ∧ IsLimitDiagram q := by
  let I := ULift.{u + 1} ι
  let J := ULift.{u + 2} I
  obtain ⟨qJ, hqJ⟩ := largeCatInfinityProductCone_factors_acc C hC
  refine ⟨qJ, hqJ, ?_⟩

  let P : SmallQuasicategory.{u + 1} :=
    ⟨∏ᶜ (fun i : I ↦ (C i).1), quasicategory_pi_of_factors (fun i ↦ (C i).2)⟩
  have hPt : catInfinity.vertexEquiv (SSet.yonedaEquiv
      (simplicialLeftConePoint.app (nerve (Discrete J)) ≫ qJ ≫ acc.{u}.ι)) = P := by
    rw [hqJ, largeCatInfinityProductCone_point, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply isLimitDiagram_acc_of_detection qJ (by rw [hqJ]; exact isLimitDiagram_largeCatInfinityProductCone C)
  intro Z hZ f hf
  apply isAccessibleFunctor_of_eqToHom_right (congrArg Subtype.val hPt)
  apply (isAccessibleFunctor_into_pi_iff (fun i : I ↦ (C i).1) (fun i ↦ (C i).2) hZ _).2
  intro i
  let k : (nerve (Discrete J)) _⦋0⦌ := nerveEquiv.symm (Discrete.mk (ULift.up i))
  have hfk := hf k
  have hEdgeEq : leftConeEdge (qJ ≫ acc.{u}.ι) k =
      ((catInfinity.edgeEquiv P (C i)).symm (Limits.Pi.π (fun j : I ↦ (C j).1) i)).val := by
    rw [hqJ]
    exact largeCatInfinityProductCone_edge C k
  have hSrcEq : (largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv (leftConeEdge (qJ ≫ acc.{u}.ι) k)) =
      SSet.yonedaEquiv (simplicialLeftConePoint.app (nerve (Discrete J)) ≫ qJ ≫ acc.{u}.ι) := by
    rw [hEdgeEq, hqJ, largeCatInfinityProductCone_point]
    have h1 := ((catInfinity.edgeEquiv P (C i)).symm (Limits.Pi.π (fun j : I ↦ (C j).1) i)).property.1
    apply catInfinity.vertexEquiv.injective
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2)
      (SSet.yonedaEquiv ((catInfinity.edgeEquiv P (C i)).symm (Limits.Pi.π (fun j : I ↦ (C j).1) i)).val)) = P
    rw [← SSet.yonedaEquiv_naturality] at h1
    exact h1
  have hTgtEq : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2)
      (SSet.yonedaEquiv (leftConeEdge (qJ ≫ acc.{u}.ι) k))) = C i := by
    rw [hEdgeEq]
    have h0 := ((catInfinity.edgeEquiv P (C i)).symm (Limits.Pi.π (fun j : I ↦ (C j).1) i)).property.2
    rw [← SSet.yonedaEquiv_naturality] at h0
    exact h0
  have hFComp : f ≫ eqToHom (congrArg Subtype.val hPt) ≫ Limits.Pi.π (fun j : I ↦ (C j).1) i =
      (f ≫ eqToHom (congrArg Subtype.val (congrArg catInfinity.vertexEquiv hSrcEq.symm)) ≫
        catInfinityOneSimplexFunctor (SSet.yonedaEquiv (leftConeEdge (qJ ≫ acc.{u}.ι) k))) ≫
        eqToHom (congrArg Subtype.val hTgtEq) := by
    have hFun : catInfinityOneSimplexFunctor (SSet.yonedaEquiv (leftConeEdge (qJ ≫ acc.{u}.ι) k)) =
        eqToHom (congrArg Subtype.val (congrArg catInfinity.vertexEquiv hSrcEq)) ≫
        eqToHom (congrArg Subtype.val hPt) ≫ Limits.Pi.π (fun j : I ↦ (C j).1) i ≫
        eqToHom (congrArg Subtype.val hTgtEq.symm) := by
      have hSymm := catInfinity_edgeEquiv_symm_eqToHom (C₀' := P) (C₁' := C i) rfl rfl
        (SSet.yonedaEquiv (leftConeEdge (qJ ≫ acc.{u}.ι) k))
        ((congrArg catInfinity.vertexEquiv hSrcEq).trans hPt) hTgtEq
      rw [Equiv.symm_apply_apply] at hSymm
      have hInj := (catInfinity.edgeEquiv P (C i)).symm.injective (Subtype.ext (hSymm.trans hEdgeEq))
      have hRes := congrArg (fun m ↦ eqToHom (congrArg Subtype.val (congrArg catInfinity.vertexEquiv hSrcEq)) ≫
        eqToHom (congrArg Subtype.val hPt) ≫ m ≫ eqToHom (congrArg Subtype.val hTgtEq.symm)) hInj
      simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.comp_id] using hRes
    rw [hFun]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id]
  rw [Category.assoc, hFComp]
  exact isAccessibleFunctor_of_eqToHom_right (congrArg Subtype.val hTgtEq.symm)
    (by simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using hfk)

/-- Every `u`-small family of objects of `Acc` has a product cone in `Acc` that is preserved by
the inclusion `acc.{u}.ι : acc.{u} ⟶ largeCatInfinity.{u}`. -/
theorem exists_preserved_smallProduct_acc (A : Type (u + 2)) [Small.{u} A]
    (X : A → (acc.{u} : SSet.{u + 2}) _⦋0⦌) :
    ∃ q : simplicialLeftCone (nerve (Discrete A)) ⟶ acc.{u},
      simplicialLeftConeDiagram.app (nerve (Discrete A)) ≫ q = discreteDiagram X ∧
        IsLimitDiagram q ∧ IsLimitDiagram (q ≫ acc.{u}.ι) := by
  let e : A ≃ ULift.{u + 2} (ULift.{u + 1} (Shrink.{u} A)) :=
    (equivShrink.{u} A).trans (Equiv.ulift.symm.trans Equiv.ulift.symm)
  let I := ULift.{u + 1} (Shrink.{u} A)
  let J := ULift.{u + 2} I
  let eCat : Discrete A ≌ Discrete J := Discrete.equivalence e
  let eNerve : nerve (Discrete A) ≅ nerve (Discrete J) :=
    { hom := nerveMap eCat.functor
      inv := nerveMap eCat.inverse
      hom_inv_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro c
        apply nerve.ext_of_isThin (C := Discrete A)
        funext i; exact Discrete.ext (e.symm_apply_apply (c.obj i).as)
      inv_hom_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro c
        apply nerve.ext_of_isThin (C := Discrete J)
        funext i; exact Discrete.ext (e.apply_symm_apply (c.obj i).as) }
  let C : I → SmallQuasicategory.{u + 1} := fun i ↦
    catInfinity.vertexEquiv (acc.{u}.ι.app (op ⦋0⦌) (X (e.symm (ULift.up i))))
  have hC : ∀ i, IsAccessibleQuasicategory.{u, u + 1} (C i).1 := fun i ↦
    (mem_acc_vertex_iff _).1 (X (e.symm (ULift.up i))).property
  obtain ⟨qJ, hqJ, hqJlim⟩ := exists_isLimitDiagram_acc_productCone C hC
  let qA : simplicialLeftCone (nerve (Discrete A)) ⟶ acc.{u} :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ eNerve.hom) ≫ qJ
  have hqAIota : qA ≫ acc.{u}.ι =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ eNerve.hom) ≫
        largeCatInfinityProductCone C := by
    dsimp only [qA]; rw [Category.assoc, hqJ]
  have hBase : simplicialLeftConeDiagram.app (nerve (Discrete A)) ≫ qA = discreteDiagram X := by
    apply (cancel_mono acc.{u}.ι).1
    rw [Category.assoc, hqAIota]
    change (simplicialJoinInr (Δ[0] : SSet.{u + 2}) (nerve (Discrete A)) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ eNerve.hom)) ≫
      largeCatInfinityProductCone C = _
    rw [simplicialJoinInr_naturality, Category.assoc]
    change eNerve.hom ≫ simplicialLeftConeDiagram.app (nerve (Discrete J)) ≫
      largeCatInfinityProductCone C = _
    rw [largeCatInfinityProductCone_diagram]
    apply (cancel_epi (discreteNerveIsoCoproduct A).inv).1
    apply Sigma.hom_ext; intro a
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc (Sigma.ι _ a),
      discreteNerveIsoCoproduct_inv_comp_ι, ← Category.assoc (discreteNerveVertex A a),
      discreteNerveVertex_comp_discreteDiagram]
    have hV : discreteNerveVertex A a ≫ eNerve.hom = discreteNerveVertex J (e a) := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_comp]; exact ComposableArrows.ext₀ rfl
    rw [hV, discreteNerveVertex_comp_discreteDiagram]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    dsimp only [C]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hLimJ : IsLimitDiagram qJ := hqJlim
  have hTransport {S : SSet.{u + 2}} (r : simplicialLeftCone (nerve (Discrete J)) ⟶ S)
      (hr : IsLimitDiagram r) :
      IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ eNerve.hom) ≫ r) := by
    let rA := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ eNerve.hom) ≫ r
    let bA : nerve (Discrete A) ⟶ S := simplicialLeftConeDiagram.app (nerve (Discrete A)) ≫ rA
    let bJ : nerve (Discrete J) ⟶ S := simplicialLeftConeDiagram.app (nerve (Discrete J)) ≫ r
    have hb : bA = eNerve.hom ≫ bJ := by
      dsimp only [bA, bJ, rA]; rw [← Category.assoc]
      change (simplicialJoinInr Δ[0] (nerve (Discrete A)) ≫
          simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ eNerve.hom)) ≫ r = _
      rw [simplicialJoinInr_naturality, Category.assoc]; rfl
    let hHom : simplicialOvercategory bA ⟶ simplicialOvercategory bJ :=
      (simplicialOvercategoryHomEquiv bJ _).symm
        ⟨simplicialJoinBifunctor.map (𝟙 _ ×ₘ eNerve.inv) ≫
          (simplicialOvercategoryHomEquiv bA _ (𝟙 _)).val, by
          rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
            (simplicialOvercategoryHomEquiv bA _ (𝟙 _)).property, hb,
            ← Category.assoc, eNerve.inv_hom_id, Category.id_comp]⟩
    let hInv : simplicialOvercategory bJ ⟶ simplicialOvercategory bA :=
      (simplicialOvercategoryHomEquiv bA _).symm
        ⟨simplicialJoinBifunctor.map (𝟙 _ ×ₘ eNerve.hom) ≫
          (simplicialOvercategoryHomEquiv bJ _ (𝟙 _)).val, by
          rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
            (simplicialOvercategoryHomEquiv bJ _ (𝟙 _)).property, hb]⟩
    let hIso : simplicialOvercategory bA ≅ simplicialOvercategory bJ :=
      { hom := hHom, inv := hInv
        hom_inv_id := by
          apply (simplicialOvercategoryHomEquiv bA _).injective; apply Subtype.ext
          rw [simplicialOvercategoryHomEquiv_naturality]; dsimp only [hInv]
          rw [Equiv.apply_symm_apply, ← Category.assoc, ← Functor.map_comp]
          have hSwap : (hHom ×ₘ 𝟙 (nerve (Discrete A))) ≫ (𝟙 _ ×ₘ eNerve.hom) =
              (𝟙 _ ×ₘ eNerve.hom) ≫ (hHom ×ₘ 𝟙 (nerve (Discrete J))) := by ext <;> simp
          rw [hSwap, Functor.map_comp, Category.assoc, ← simplicialOvercategoryHomEquiv_naturality]
          dsimp only [hHom]
          rw [Category.comp_id, Equiv.apply_symm_apply, ← Category.assoc, ← Functor.map_comp]
          have hCancel : (𝟙 (simplicialOvercategory bA) ×ₘ eNerve.hom) ≫
              (𝟙 _ ×ₘ eNerve.inv) = 𝟙 _ := by ext <;> simp
          rw [hCancel, simplicialJoinBifunctor.map_id, Category.id_comp]
        inv_hom_id := by
          apply (simplicialOvercategoryHomEquiv bJ _).injective; apply Subtype.ext
          rw [simplicialOvercategoryHomEquiv_naturality]; dsimp only [hHom]
          rw [Equiv.apply_symm_apply, ← Category.assoc, ← Functor.map_comp]
          have hSwap : (hInv ×ₘ 𝟙 (nerve (Discrete J))) ≫ (𝟙 _ ×ₘ eNerve.inv) =
              (𝟙 _ ×ₘ eNerve.inv) ≫ (hInv ×ₘ 𝟙 (nerve (Discrete A))) := by ext <;> simp
          rw [hSwap, Functor.map_comp, Category.assoc, ← simplicialOvercategoryHomEquiv_naturality]
          dsimp only [hInv]
          rw [Category.comp_id, Equiv.apply_symm_apply, ← Category.assoc, ← Functor.map_comp]
          have hCancel : (𝟙 (simplicialOvercategory bJ) ×ₘ eNerve.inv) ≫
              (𝟙 _ ×ₘ eNerve.hom) = 𝟙 _ := by ext <;> simp
          rw [hCancel, simplicialJoinBifunctor.map_id, Category.id_comp] }
    let xJ : (simplicialOvercategory bJ) _⦋0⦌ := (simplicialOvercategoryVertexEquiv bJ).symm ⟨r, rfl⟩
    let xA : (simplicialOvercategory bA) _⦋0⦌ := (simplicialOvercategoryVertexEquiv bA).symm ⟨rA, rfl⟩
    have hMap : hIso.inv.app (op ⦋0⦌) xJ = xA := by
      apply (simplicialOvercategoryVertexEquiv bA).injective; apply Subtype.ext
      rw [simplicialOvercategoryVertexEquiv_apply_val, simplicialOvercategoryVertexEquiv_apply_val]
      have hY : SSet.yonedaEquiv.symm (hIso.inv.app (op ⦋0⦌) xJ) = SSet.yonedaEquiv.symm xJ ≫ hIso.inv := by
        apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [hY, simplicialOvercategoryHomEquiv_naturality]; dsimp only [hIso, hInv]
      rw [Equiv.apply_symm_apply, ← Category.assoc, ← Functor.map_comp]
      have hSwap : (SSet.yonedaEquiv.symm xJ ×ₘ 𝟙 (nerve (Discrete A))) ≫ (𝟙 _ ×ₘ eNerve.hom) =
          (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ eNerve.hom) ≫ (SSet.yonedaEquiv.symm xJ ×ₘ 𝟙 (nerve (Discrete J))) := by
        ext <;> simp
      rw [hSwap, Functor.map_comp, Category.assoc, ← simplicialOvercategoryHomEquiv_naturality,
        Category.comp_id]
      have hxJ : (simplicialOvercategoryHomEquiv bJ Δ[0] (SSet.yonedaEquiv.symm xJ)).val = r := by
        rw [← simplicialOvercategoryVertexEquiv_apply_val]; exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      have hxA : (simplicialOvercategoryHomEquiv bA Δ[0] (SSet.yonedaEquiv.symm xA)).val = rA := by
        rw [← simplicialOvercategoryVertexEquiv_apply_val]; exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      rw [hxJ, hxA]
    have hLimJ' : IsFinal (simplicialOvercategory bJ) xJ :=
      (isInfinityLimit_iff_isLimitDiagram bJ xJ).2 (by rw [Equiv.apply_symm_apply]; exact hr)
    have hLimA : IsFinal (simplicialOvercategory bA) xA := by
      rw [← hMap]; exact IsFinal.map_iso hLimJ' hIso.symm
    have hRes := (isInfinityLimit_iff_isLimitDiagram bA xA).1 hLimA
    rwa [Equiv.apply_symm_apply] at hRes
  refine ⟨qA, hBase, hTransport qJ hLimJ, ?_⟩
  rw [hqAIota]
  exact hTransport (largeCatInfinityProductCone C) (isLimitDiagram_largeCatInfinityProductCone C)

/-- `Acc` admits all `u`-small products. -/
theorem admitsSmallProducts_acc :
    AdmitsSmallProducts.{u, u + 2} (acc.{u} : SSet.{u + 2}) := by
  intro A _ X
  obtain ⟨q, hBase, hLim, _⟩ := exists_preserved_smallProduct_acc A X
  exact ⟨q, hBase, hLim⟩

/-- The inclusion `acc.{u}.ι : acc.{u} ⟶ largeCatInfinity.{u}` preserves all `u`-small
products. -/
theorem preservesSmallProducts_acc_ι :
    PreservesSmallProducts.{u, u + 2} acc.{u}.ι := by
  intro A _ q hq
  let : (acc.{u} : SSet.{u + 2}).Quasicategory := quasicategory_acc.{u}
  let X : A → (acc.{u} : SSet.{u + 2}) _⦋0⦌ := fun a ↦
    SSet.yonedaEquiv (discreteNerveVertex A a ≫ simplicialLeftConeDiagram.app (nerve (Discrete A)) ≫ q)
  have hBaseEq : simplicialLeftConeDiagram.app (nerve (Discrete A)) ≫ q = discreteDiagram X := by
    apply (cancel_epi (discreteNerveIsoCoproduct A).inv).1
    apply Sigma.hom_ext; intro a
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc (Sigma.ι _ a),
      discreteNerveIsoCoproduct_inv_comp_ι, discreteNerveVertex_comp_discreteDiagram]
    dsimp only [X]
    rw [Category.assoc, Equiv.symm_apply_apply]
  obtain ⟨q₁, hBase₁, hLim₁, hLim₁Iota⟩ := exists_preserved_smallProduct_acc A X
  exact isLimitDiagram_postcomp_of_exists_preserved_limit acc.{u}.ι
    (hBase₁.trans hBaseEq.symm) hLim₁ hq hLim₁Iota

/-! ### Pullbacks (HTT Proposition 5.4.6.6) -/

/-- A categorical equivalence between accessible ∞-categories represents an invertible edge in
`Acc`. -/
theorem isIso_acc_edge_of_categoricalEquivalence {C D : SmallQuasicategory.{u + 1}}
    (hC : IsAccessibleQuasicategory.{u, u + 1} C.1) (hD : IsAccessibleQuasicategory.{u, u + 1} D.1)
    {e : C.1 ⟶ D.1} (he : SSet.categoricalEquivalences e)
    (eL : (acc.{u} : SSet.{u + 2}) _⦋1⦌)
    (heL : acc.{u}.ι.app (op ⦋1⦌) eL = SSet.yonedaEquiv ((catInfinity.edgeEquiv C D).symm e).val) :
    IsIso (HomotopyCategory.homMk (Edge.mk' eL)) := by
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  obtain ⟨s, hs₁, hs₂⟩ := exists_homotopyInverse he
  have hsCat : SSet.categoricalEquivalences s := categoricalEquivalences_of_homotopyInverse hs₁ hs₂
  obtain ⟨σ₁, hσ₁₂, hσ₁₀, hσ₁₁⟩ := exists_catInfinity_twoSimplex_of_areHomotopic hs₁.symm
  obtain ⟨σ₂, hσ₂₂, hσ₂₀, hσ₂₁⟩ := exists_catInfinity_twoSimplex_of_areHomotopic hs₂.symm
  have hMemEdge (A B : SmallQuasicategory.{u + 1}) (hA : IsAccessibleQuasicategory.{u, u + 1} A.1)
      (hB : IsAccessibleQuasicategory.{u, u + 1} B.1) (k : A.1 ⟶ B.1) (hk : IsAccessibleFunctor.{u, u + 1} k) :
      SSet.yonedaEquiv ((catInfinity.edgeEquiv A B).symm k).val ∈ acc.{u}.obj (op ⦋1⦌) := by
    rw [mem_acc_oneSimplex_iff]
    have hSrc : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2)
        (SSet.yonedaEquiv ((catInfinity.edgeEquiv A B).symm k).val)) = A := by
      rw [delta_yonedaEquiv]; exact ((catInfinity.edgeEquiv A B).symm k).property.1
    have hTgt : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2)
        (SSet.yonedaEquiv ((catInfinity.edgeEquiv A B).symm k).val)) = B := by
      rw [delta_yonedaEquiv]; exact ((catInfinity.edgeEquiv A B).symm k).property.2
    refine ⟨by rw [hSrc]; exact hA, by rw [hTgt]; exact hB, ?_⟩
    have hEdge := catInfinity_edgeEquiv_symm_eqToHom (C₀' := A) (C₁' := B) rfl rfl
      (SSet.yonedaEquiv ((catInfinity.edgeEquiv A B).symm k).val) hSrc hTgt
    have hEq := congrArg (catInfinity.edgeEquiv A B)
      (Subtype.ext (hEdge.trans (Equiv.symm_apply_apply SSet.yonedaEquiv _)) :
        (catInfinity.edgeEquiv A B).symm _ = (catInfinity.edgeEquiv A B).symm k)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hEq
    have hK :
        catInfinityOneSimplexFunctor (SSet.yonedaEquiv ((catInfinity.edgeEquiv A B).symm k).val) =
        eqToHom (congrArg Subtype.val hSrc) ≫ k ≫ eqToHom (congrArg Subtype.val hTgt.symm) := by
      have hCancel := congrArg (fun m ↦ eqToHom (congrArg Subtype.val hSrc) ≫ m ≫
        eqToHom (congrArg Subtype.val hTgt.symm)) hEq
      simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.comp_id] using hCancel
    rw [hK]
    exact isAccessibleFunctor_of_eqToHom_both (congrArg Subtype.val hSrc) (congrArg Subtype.val hTgt.symm) hk
  have hMem2 {A B E : SmallQuasicategory.{u + 1}} (hA : IsAccessibleQuasicategory.{u, u + 1} A.1)
      (hB : IsAccessibleQuasicategory.{u, u + 1} B.1) (hE : IsAccessibleQuasicategory.{u, u + 1} E.1)
      {f : A.1 ⟶ B.1} {g : B.1 ⟶ E.1} {h : A.1 ⟶ E.1}
      (hf : IsAccessibleFunctor.{u, u + 1} f) (hg : IsAccessibleFunctor.{u, u + 1} g) (hh : IsAccessibleFunctor.{u, u + 1} h)
      (σ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
      (h2 : stdSimplex.δ (2 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv A B).symm f).val)
      (h0 : stdSimplex.δ (0 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv B E).symm g).val)
      (h1 : stdSimplex.δ (1 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv A E).symm h).val) :
      SSet.yonedaEquiv σ ∈ acc.{u}.obj (op ⦋2⦌) := by
    have hVert2 (v : Fin 3) :
        (largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ v).op (SSet.yonedaEquiv σ) ∈
          acc.{u}.obj (op ⦋0⦌) := by
      rw [mem_acc_vertex_iff, SSet.yonedaEquiv_naturality]
      fin_cases v
      · have hEq : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) =
            stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
        change IsAccessibleQuasicategory.{u, u + 1} (catInfinity.vertexEquiv
          (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) ≫ σ))).1
        rw [hEq, Category.assoc, h2]
        have hV := ((catInfinity.edgeEquiv A B).symm f).property.1
        erw [hV]; exact hA
      · have hEq : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) =
            stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
        change IsAccessibleQuasicategory.{u, u + 1} (catInfinity.vertexEquiv
          (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) ≫ σ))).1
        rw [hEq, Category.assoc, h2]
        have hV := ((catInfinity.edgeEquiv A B).symm f).property.2
        erw [hV]; exact hB
      · have hEq : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) =
            stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
        change IsAccessibleQuasicategory.{u, u + 1} (catInfinity.vertexEquiv
          (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) ≫ σ))).1
        rw [hEq, Category.assoc, h0]
        have hV := ((catInfinity.edgeEquiv B E).symm g).property.2
        erw [hV]; exact hE
    apply isVertexEdgeDetermined_acc.{u} (SSet.yonedaEquiv σ) hVert2
    intro α
    have hDegOrFace :
        (∃ v : Fin 3, α = SimplexCategory.const ⦋1⦌ ⦋2⦌ v) ∨
        α = SimplexCategory.δ (2 : Fin 3) ∨
        α = SimplexCategory.δ (0 : Fin 3) ∨
        α = SimplexCategory.δ (1 : Fin 3) := by
      have h01 := α.toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
      generalize ha0 : α.toOrderHom 0 = a0 at h01
      generalize ha1 : α.toOrderHom 1 = a1 at h01
      fin_cases a0 <;> fin_cases a1
      · exact Or.inl ⟨0, by ext i; fin_cases i <;> simp [ha0, ha1]⟩
      · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [ha0, ha1]; rfl; rfl))
      · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp [ha0, ha1]; rfl; rfl)))
      · exact absurd h01 (by decide)
      · exact Or.inl ⟨1, by ext i; fin_cases i <;> simp [ha0, ha1]⟩
      · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [ha0, ha1]; rfl; rfl)))
      · exact absurd h01 (by decide)
      · exact absurd h01 (by decide)
      · exact Or.inl ⟨2, by ext i; fin_cases i <;> simp [ha0, ha1]⟩
    rcases hDegOrFace with ⟨v, rfl⟩ | rfl | rfl | rfl
    · have hFactor : SimplexCategory.const ⦋1⦌ ⦋2⦌ v =
          SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋2⦌ v := by
        ext i; rfl
      rw [hFactor, op_comp, (largeCatInfinity.{u}).map_comp]
      exact acc.{u}.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (hVert2 v)
    · rw [SSet.yonedaEquiv_naturality]
      change SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ) ∈ acc.{u}.obj (op ⦋1⦌)
      rw [h2]; exact hMemEdge A B hA hB f hf
    · rw [SSet.yonedaEquiv_naturality]
      change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ) ∈ acc.{u}.obj (op ⦋1⦌)
      rw [h0]; exact hMemEdge B E hB hE g hg
    · rw [SSet.yonedaEquiv_naturality]
      change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ) ∈ acc.{u}.obj (op ⦋1⦌)
      rw [h1]; exact hMemEdge A E hA hE h hh
  let sL : (acc.{u} : SSet.{u + 2}) _⦋1⦌ :=
    ⟨SSet.yonedaEquiv ((catInfinity.edgeEquiv D C).symm s).val,
      hMemEdge D C hD hC s (isAccessibleFunctor_of_categoricalEquivalence hD hsCat)⟩
  let σ₁L : (acc.{u} : SSet.{u + 2}) _⦋2⦌ :=
    ⟨SSet.yonedaEquiv σ₁, hMem2 hC hD hC (isAccessibleFunctor_of_categoricalEquivalence hC he)
      (isAccessibleFunctor_of_categoricalEquivalence hD hsCat) (IsAccessibleFunctor.id hC) σ₁ hσ₁₂ hσ₁₀ hσ₁₁⟩
  let σ₂L : (acc.{u} : SSet.{u + 2}) _⦋2⦌ :=
    ⟨SSet.yonedaEquiv σ₂, hMem2 hD hC hD (isAccessibleFunctor_of_categoricalEquivalence hD hsCat)
      (isAccessibleFunctor_of_categoricalEquivalence hC he) (IsAccessibleFunctor.id hD) σ₂ hσ₂₂ hσ₂₀ hσ₂₁⟩
  have hSrc (A B : SmallQuasicategory.{u + 1}) (k : A.1 ⟶ B.1) :
      (largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv ((catInfinity.edgeEquiv A B).symm k).val) =
        catInfinity.vertexEquiv.symm A := by
    rw [delta_yonedaEquiv]; apply catInfinity.vertexEquiv.injective
    rw [Equiv.apply_symm_apply]; exact ((catInfinity.edgeEquiv A B).symm k).property.1
  have hTgt (A B : SmallQuasicategory.{u + 1}) (k : A.1 ⟶ B.1) :
      (largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv ((catInfinity.edgeEquiv A B).symm k).val) =
        catInfinity.vertexEquiv.symm B := by
    rw [delta_yonedaEquiv]; apply catInfinity.vertexEquiv.injective
    rw [Equiv.apply_symm_apply]; exact ((catInfinity.edgeEquiv A B).symm k).property.2
  apply (isIso_homMk_iff_nonempty_invStruct _).2
  refine ⟨⟨Edge.mk sL
      (Subtype.ext ((hSrc D C s).trans ((hTgt C D e).symm.trans (congrArg _ heL.symm))))
      (Subtype.ext ((hTgt D C s).trans ((hSrc C D e).symm.trans (congrArg _ heL.symm)))),
    Edge.CompStruct.mk σ₁L
      (Subtype.ext (by change (largeCatInfinity.{u}).δ 2 (SSet.yonedaEquiv σ₁) = eL.1
                       rw [delta_yonedaEquiv, hσ₁₂, ← heL]; rfl))
      (Subtype.ext (by change (largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv σ₁) = sL.1
                       rw [delta_yonedaEquiv, hσ₁₀]))
      (Subtype.ext (by change (largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv σ₁) =
                         (Edge.id ((acc.{u} : SSet.{u + 2}).δ 1 eL)).edge.1
                       rw [delta_yonedaEquiv, hσ₁₁, catInfinity_edgeEquiv_symm_id C,
                         ← edge_id_eq_yonedaEquiv_const]
                       exact congrArg (fun x ↦ (Edge.id x).edge)
                         ((hSrc C D e).symm.trans (congrArg _ heL.symm)))),
    Edge.CompStruct.mk σ₂L
      (Subtype.ext (by change (largeCatInfinity.{u}).δ 2 (SSet.yonedaEquiv σ₂) = sL.1
                       rw [delta_yonedaEquiv, hσ₂₂]))
      (Subtype.ext (by change (largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv σ₂) = eL.1
                       rw [delta_yonedaEquiv, hσ₂₀, ← heL]; rfl))
      (Subtype.ext (by change (largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv σ₂) =
                         (Edge.id ((acc.{u} : SSet.{u + 2}).δ 0 eL)).edge.1
                       rw [delta_yonedaEquiv, hσ₂₁, catInfinity_edgeEquiv_symm_id D,
                         ← edge_id_eq_yonedaEquiv_const]
                       exact congrArg (fun x ↦ (Edge.id x).edge)
                         ((hTgt C D e).symm.trans (congrArg _ heL.symm))))⟩⟩

/-- Any map `A ⟶ largeCatInfinity.{u}` factoring through `nerveMap F ≫ ordinaryToSimplicialNerve`
for a poset diagram `F` of accessible ∞-categories and accessible functors lifts to `Acc`. -/
private theorem ordinaryPosetDiagram_factors_acc {D : Type (u + 2)} [PartialOrder D]
    (F : D ⥤ ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})
    (hObj : ∀ d : D, IsAccessibleQuasicategory.{u, u + 1} (F.obj d).1)
    (hMor : ∀ {a b : D} (h : a ≤ b),
      ∃ k : (F.obj a).1 ⟶ (F.obj b).1,
        F.map (homOfLE h) = (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv (F.obj a) (F.obj b) k) ∧
        IsAccessibleFunctor.{u, u + 1} k)
    {A : SSet.{u + 2}} (φ : A ⟶ nerve D) :
    ∃ ψ : A ⟶ acc.{u},
      ψ ≫ acc.{u}.ι =
        φ ≫ nerveMap F ≫ ordinaryToSimplicialNerve
          (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}) := by
  let q := φ ≫ nerveMap F ≫ ordinaryToSimplicialNerve
      (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})
  have hVert : ∀ v : A _⦋0⦌, q.app (op ⦋0⦌) v ∈ acc.{u}.obj (op ⦋0⦌) := by
    intro v
    rw [mem_acc_vertex_iff]
    have hEval : catInfinity.vertexEquiv (q.app (op ⦋0⦌) v) =
        F.obj ((φ.app (op ⦋0⦌) v).obj 0) :=
      (coherentNerveVertexEquiv_eval _).trans
        (ordinaryChainSimplex_obj ((nerveMap F).app (op ⦋0⦌) _) ⟨⟨0⟩⟩)
    rw [hEval]; exact hObj _
  have hEdge : ∀ e : A _⦋1⦌, q.app (op ⦋1⦌) e ∈ acc.{u}.obj (op ⦋1⦌) := by
    intro e
    let arr : ComposableArrows D 1 := φ.app (op ⦋1⦌) e
    have hSrc : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) (q.app (op ⦋1⦌) e)) =
        F.obj (arr.obj 0) := by
      have hN := NatTrans.naturality_apply (nerveMap F ≫ ordinaryToSimplicialNerve
        (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}))
        (SimplexCategory.δ (1 : Fin 2)).op arr
      have hD : (largeCatInfinity.{u}).δ (1 : Fin 2) (q.app (op ⦋1⦌) e) =
          (nerveMap F ≫ ordinaryToSimplicialNerve _).app (op ⦋0⦌)
            ((nerve D).δ (1 : Fin 2) arr) := hN.symm
      rw [hD]
      exact (coherentNerveVertexEquiv_eval _).trans
        (ordinaryChainSimplex_obj ((nerveMap F).app (op ⦋0⦌) _) ⟨⟨0⟩⟩)
    have hTgt : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) (q.app (op ⦋1⦌) e)) =
        F.obj (arr.obj 1) := by
      have hN := NatTrans.naturality_apply (nerveMap F ≫ ordinaryToSimplicialNerve
        (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}))
        (SimplexCategory.δ (0 : Fin 2)).op arr
      have hD : (largeCatInfinity.{u}).δ (0 : Fin 2) (q.app (op ⦋1⦌) e) =
          (nerveMap F ≫ ordinaryToSimplicialNerve _).app (op ⦋0⦌)
            ((nerve D).δ (0 : Fin 2) arr) := hN.symm
      rw [hD]
      exact (coherentNerveVertexEquiv_eval _).trans
        (ordinaryChainSimplex_obj ((nerveMap F).app (op ⦋0⦌) _) ⟨⟨0⟩⟩)
    rw [mem_acc_oneSimplex_iff]
    refine ⟨by rw [hSrc]; exact hObj _, by rw [hTgt]; exact hObj _, ?_⟩
    have hle : arr.obj 0 ≤ arr.obj 1 := leOfHom (arr.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
    obtain ⟨k, hkMap, hkAcc⟩ := hMor hle
    have hArrEq : arr = ComposableArrows.mk₁ (homOfLE hle) :=
      CategoryTheory.Functor.ext (fun t ↦ by fin_cases t <;> rfl)
        (fun _ _ _ ↦ Subsingleton.elim _ _)
    have hVal : q.app (op ⦋1⦌) e =
        SSet.yonedaEquiv ((catInfinity.edgeEquiv (F.obj (arr.obj 0)) (F.obj (arr.obj 1))).symm k).val := by
      have hApp := congrArg (fun x ↦ (nerveMap F ≫ ordinaryToSimplicialNerve
        (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})).app (op ⦋1⦌) x) hArrEq
      exact hApp.trans (ordinaryToSimplicialNerve_catInfinity_edge F (homOfLE hle) k hkMap)
    have hEdgeF : catInfinityOneSimplexFunctor (q.app (op ⦋1⦌) e) =
        eqToHom (congrArg Subtype.val hSrc) ≫ k ≫ eqToHom (congrArg Subtype.val hTgt.symm) := by
      have hEq := catInfinity_edgeEquiv_symm_eqToHom (C₀' := F.obj (arr.obj 0))
        (C₁' := F.obj (arr.obj 1)) rfl rfl (q.app (op ⦋1⦌) e) hSrc hTgt
      have hApply := congrArg (catInfinity.edgeEquiv (F.obj (arr.obj 0)) (F.obj (arr.obj 1)))
        (Subtype.ext (hEq.trans (by rw [hVal, Equiv.symm_apply_apply])) :
          (catInfinity.edgeEquiv _ _).symm _ = (catInfinity.edgeEquiv _ _).symm _)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hApply
      have hCancel := congrArg (fun m ↦ eqToHom (congrArg Subtype.val hSrc) ≫ m ≫
        eqToHom (congrArg Subtype.val hTgt.symm)) hApply
      simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.comp_id] using hCancel
    rw [hEdgeF]
    exact isAccessibleFunctor_of_eqToHom_both (congrArg Subtype.val hSrc) (congrArg Subtype.val hTgt.symm) hkAcc
  refine ⟨Subcomplex.lift q (by
    rintro ⟨d⟩ _ ⟨x, rfl⟩
    apply isVertexEdgeDetermined_acc.{u} (q.app (op d) x)
    · intro v
      have hNat := NatTrans.naturality_apply q (SimplexCategory.const ⦋0⦌ d v).op x
      exact hNat ▸ hVert _
    · intro α
      have hNat := NatTrans.naturality_apply q α.op x
      exact hNat ▸ hEdge _), Subcomplex.lift_ι _ _⟩

private theorem largeCatInfinityPullbackCone_factors_acc
    {X B Y : SmallQuasicategory.{u + 1}}
    (hX : IsAccessibleQuasicategory.{u, u + 1} X.1) (hB : IsAccessibleQuasicategory.{u, u + 1} B.1)
    (hY : IsAccessibleQuasicategory.{u, u + 1} Y.1)
    (p : X.1 ⟶ Y.1) (q : B.1 ⟶ Y.1)
    (hp : SSet.categoricalFibrations p) (hpL : IsAccessibleFunctor.{u, u + 1} p) (hqL : IsAccessibleFunctor.{u, u + 1} q) :
    ∃ qL : simplicialLeftCone (Λ[2, 2] : SSet.{u + 2}) ⟶ acc.{u},
      qL ≫ acc.{u}.ι = largeCatInfinityPullbackCone p q hp ∧ IsLimitDiagram qL := by
  let : X.1.Quasicategory := X.2
  let : B.1.Quasicategory := B.2
  let : Y.1.Quasicategory := Y.2
  obtain ⟨hPAcc, hFstL, hSndL, hInto⟩ :=
    accessibility_pullback_of_categoricalFibration p q hp hX hB hY hpL hqL
  let F := largeCatInfinityPullbackFunctor p q hp
  let qc := largeCatInfinityPullbackCone p q hp
  have hAccObj (a : SquarePoset.{u + 2}) : IsAccessibleQuasicategory.{u, u + 1} (F.obj a).1 := by
    rcases a with ⟨⟨a₁, a₂⟩⟩
    fin_cases a₁ <;> fin_cases a₂
    · exact hPAcc
    · exact hB
    · exact hX
    · exact hY
  have hAccMap {a b : SquarePoset.{u + 2}} (h : a ≤ b) :
      IsAccessibleFunctor.{u, u + 1} (pullbackSquareMap p q hp h) := by
    rcases a with ⟨⟨a₁, a₂⟩⟩
    rcases b with ⟨⟨b₁, b₂⟩⟩
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      first
      | exact (not_le_squarePoset (by decide) h).elim
      | exact IsAccessibleFunctor.id hPAcc
      | exact IsAccessibleFunctor.id hX
      | exact IsAccessibleFunctor.id hB
      | exact IsAccessibleFunctor.id hY
      | exact hFstL
      | exact hSndL
      | exact hpL
      | exact hqL
      | exact hFstL.comp hpL
  obtain ⟨qL, hqLι⟩ := ordinaryPosetDiagram_factors_acc F hAccObj
    (fun h ↦ ⟨pullbackSquareMap p q hp h, rfl, hAccMap h⟩) squareConeChart.{u + 2}
  refine ⟨qL, hqLι, ?_⟩
  let P : SmallQuasicategory.{u + 1} :=
    ⟨pullback p q, quasicategory_pullback_of_categoricalFibration p q hp⟩
  have hPt : catInfinity.vertexEquiv (SSet.yonedaEquiv
      (simplicialLeftConePoint.app (Λ[2, 2] : SSet.{u + 2}) ≫ qL ≫ acc.{u}.ι)) = P := by
    rw [hqLι]
    change catInfinity.vertexEquiv (SSet.yonedaEquiv
      ((simplicialLeftConePoint.app _ ≫ squareConeChart.{u + 2}) ≫
        nerveMap F ≫ ordinaryToSimplicialNerve _)) = P
    rw [squareConeChart_apex]
    exact (coherentNerveVertexEquiv_eval _).trans
      (ordinaryChainSimplex_obj ((nerveMap F).app (op ⦋0⦌) _) ⟨⟨0⟩⟩)
  apply isLimitDiagram_acc_of_detection qL (by rw [hqLι]; exact isLimitDiagram_largeCatInfinityPullbackCone p q hp)
  intro Z hZ f hf
  let : Z.1.Quasicategory := Z.2
  apply isAccessibleFunctor_of_eqToHom_right (congrArg Subtype.val hPt)
  apply (hInto hZ _).2
  have hConeProj (v : (Λ[2, 2] : SSet.{u + 2}) _⦋0⦌) (a : SquarePoset.{u + 2})
      (hv : (squareConeChart.{u + 2}.app (op ⦋0⦌)
        ((simplicialLeftConeDiagram.app _).app (op ⦋0⦌) v)).obj 0 = a)
      (hle : (⟨(0, 0)⟩ : SquarePoset.{u + 2}) ≤ a) :
      IsAccessibleFunctor.{u, u + 1} (f ≫ eqToHom (congrArg Subtype.val hPt) ≫ pullbackSquareMap p q hp hle) := by
    have hfv := hf v
    let rawEdge : (Δ[1] : SSet.{u + 2}) ⟶ simplicialLeftCone (Λ[2, 2] : SSet.{u + 2}) :=
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ SSet.yonedaEquiv.symm v)
    have hEdgeArr : squareConeChart.{u + 2}.app (op ⦋1⦌) (SSet.yonedaEquiv rawEdge) =
        ComposableArrows.mk₁ (homOfLE hle) := by
      refine CategoryTheory.Functor.ext (fun t ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      fin_cases t
      · have hSrcEdge : stdSimplex.δ (1 : Fin 2) ≫ rawEdge =
            simplicialLeftConePoint.app (Λ[2, 2] : SSet.{u + 2}) := by
          dsimp only [rawEdge]
          rw [← Category.assoc, stdSimplex_δ_one_joinStdIso_inv,
            simplicialJoinInl_naturality, Category.id_comp]; rfl
        have hApp0 : (squareConeChart.{u + 2}.app (op ⦋1⦌) (SSet.yonedaEquiv rawEdge)).obj 0 =
            (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ rawEdge ≫ squareConeChart.{u + 2})).obj 0 := by
          rw [← SSet.yonedaEquiv_comp, ← delta_yonedaEquiv]; rfl
        change (squareConeChart.{u + 2}.app (op ⦋1⦌) (SSet.yonedaEquiv rawEdge)).obj 0 = _
        rw [hApp0, ← Category.assoc, hSrcEdge, squareConeChart_apex]; rfl
      · have hTgtEdge : stdSimplex.δ (0 : Fin 2) ≫ rawEdge =
            SSet.yonedaEquiv.symm v ≫ simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 2}) := by
          dsimp only [rawEdge]
          rw [← Category.assoc, stdSimplex_δ_zero_joinStdIso_inv,
            simplicialJoinInr_naturality]; rfl
        have hApp1 : (squareConeChart.{u + 2}.app (op ⦋1⦌) (SSet.yonedaEquiv rawEdge)).obj 1 =
            (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ rawEdge ≫ squareConeChart.{u + 2})).obj 0 := by
          rw [← SSet.yonedaEquiv_comp, ← delta_yonedaEquiv]; rfl
        change (squareConeChart.{u + 2}.app (op ⦋1⦌) (SSet.yonedaEquiv rawEdge)).obj 1 = _
        rw [hApp1, ← Category.assoc, hTgtEdge, Category.assoc, SSet.yonedaEquiv_comp,
          Equiv.apply_symm_apply]
        exact hv
    have hEdgeVal : SSet.yonedaEquiv (leftConeEdge (qL ≫ acc.{u}.ι) v) =
        SSet.yonedaEquiv ((catInfinity.edgeEquiv P (F.obj a)).symm (pullbackSquareMap p q hp hle)).val := by
      have hFactor : leftConeEdge (qL ≫ acc.{u}.ι) v =
          rawEdge ≫ squareConeChart.{u + 2} ≫ nerveMap F ≫ ordinaryToSimplicialNerve _ := by
        dsimp only [leftConeEdge, rawEdge]
        simp only [Category.assoc, hqLι]
        rfl
      rw [hFactor, SSet.yonedaEquiv_comp]
      change (nerveMap F ≫ ordinaryToSimplicialNerve _).app (op ⦋1⦌)
        (squareConeChart.{u + 2}.app (op ⦋1⦌) (SSet.yonedaEquiv rawEdge)) = _
      have hApp := congrArg (fun x ↦ (nerveMap F ≫ ordinaryToSimplicialNerve
        (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})).app (op ⦋1⦌) x) hEdgeArr
      exact hApp.trans (ordinaryToSimplicialNerve_catInfinity_edge F (homOfLE hle)
        (pullbackSquareMap p q hp hle) rfl)
    have hSrcEq : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2)
        (SSet.yonedaEquiv (leftConeEdge (qL ≫ acc.{u}.ι) v))) = P := by
      rw [hEdgeVal, delta_yonedaEquiv]
      exact ((catInfinity.edgeEquiv P (F.obj a)).symm (pullbackSquareMap p q hp hle)).property.1
    have hTgtEq : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2)
        (SSet.yonedaEquiv (leftConeEdge (qL ≫ acc.{u}.ι) v))) = F.obj a := by
      rw [hEdgeVal, delta_yonedaEquiv]
      exact ((catInfinity.edgeEquiv P (F.obj a)).symm (pullbackSquareMap p q hp hle)).property.2
    have hEdgeF :
        catInfinityOneSimplexFunctor (SSet.yonedaEquiv (leftConeEdge (qL ≫ acc.{u}.ι) v)) =
        eqToHom (congrArg Subtype.val hSrcEq) ≫ pullbackSquareMap p q hp hle ≫
          eqToHom (congrArg Subtype.val hTgtEq.symm) := by
      have hEq := catInfinity_edgeEquiv_symm_eqToHom (C₀' := P) (C₁' := F.obj a) rfl rfl
        (SSet.yonedaEquiv (leftConeEdge (qL ≫ acc.{u}.ι) v)) hSrcEq hTgtEq
      have hApply := congrArg (catInfinity.edgeEquiv P (F.obj a))
        (Subtype.ext (hEq.trans (by rw [hEdgeVal, Equiv.symm_apply_apply])) :
          (catInfinity.edgeEquiv P (F.obj a)).symm _ = (catInfinity.edgeEquiv P (F.obj a)).symm _)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hApply
      have hCancel := congrArg (fun m ↦ eqToHom (congrArg Subtype.val hSrcEq) ≫ m ≫
        eqToHom (congrArg Subtype.val hTgtEq.symm)) hApply
      simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.comp_id] using hCancel
    have hComp : f ≫ eqToHom (congrArg Subtype.val hPt) ≫ pullbackSquareMap p q hp hle =
        (f ≫ eqToHom (congrArg (fun x ↦ (catInfinity.vertexEquiv x).1)
          (catInfinity.vertexEquiv.injective (hPt.trans hSrcEq.symm))) ≫
          catInfinityOneSimplexFunctor (SSet.yonedaEquiv (leftConeEdge (qL ≫ acc.{u}.ι) v))) ≫
          eqToHom (congrArg Subtype.val hTgtEq) := by
      rw [hEdgeF]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [hComp]
    simpa only [eqToHom_refl, Category.id_comp] using
      isAccessibleFunctor_of_eqToHom_both rfl (congrArg Subtype.val hTgtEq) hfv
  constructor
  · rw [Category.assoc]
    exact hConeProj ⟨stdSimplex.obj₀Equiv.symm 0, by
        rw [horn_obj]; intro h
        have h1 : (1 : Fin 3) ∈ Set.range (stdSimplex.asOrderHom
            (stdSimplex.obj₀Equiv.symm (0 : Fin 3))) ∪ {2} := by rw [h]; trivial
        rcases h1 with ⟨i, hi⟩ | h2
        · fin_cases i; exact absurd hi (by decide)
        · exact absurd h2 (by decide)⟩
      ⟨(1, 0)⟩
      (by
        change ((simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 2}) ≫
          squareConeChart.{u + 2}).app (op ⦋0⦌) _).obj 0 = _
        rw [squareConeChart_base]; rfl)
      (ULift.up_le.{0, u + 2}.2 (by decide))
  · rw [Category.assoc]
    exact hConeProj ⟨stdSimplex.obj₀Equiv.symm 1, by
        rw [horn_obj]; intro h
        have h0 : (0 : Fin 3) ∈ Set.range (stdSimplex.asOrderHom
            (stdSimplex.obj₀Equiv.symm (1 : Fin 3))) ∪ {2} := by rw [h]; trivial
        rcases h0 with ⟨i, hi⟩ | h2
        · fin_cases i; exact absurd hi (by decide)
        · exact absurd h2 (by decide)⟩
      ⟨(0, 1)⟩
      (by
        change ((simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 2}) ≫
          squareConeChart.{u + 2}).app (op ⦋0⦌) _).obj 0 = _
        rw [squareConeChart_base]; rfl)
      (ULift.up_le.{0, u + 2}.2 (by decide))

private theorem isEquivalenceCylinder_cospanCyl_acc {X X' B Y : SmallQuasicategory.{u + 1}}
    (hX : IsAccessibleQuasicategory.{u, u + 1} X.1) (hX' : IsAccessibleQuasicategory.{u, u + 1} X'.1)
    (hB : IsAccessibleQuasicategory.{u, u + 1} B.1) (hY : IsAccessibleQuasicategory.{u, u + 1} Y.1)
    (p : X.1 ⟶ Y.1) (p' : X'.1 ⟶ Y.1) (q : B.1 ⟶ Y.1) (i : X.1 ⟶ X'.1) (hi : i ≫ p' = p)
    (hiCat : SSet.categoricalEquivalences i)
    (HL : (Λ[2, 2] : SSet.{u + 2}) ⊗ (Δ[1] : SSet.{u + 2}) ⟶ acc.{u})
    (hHLι : HL ≫ acc.{u}.ι =
      horn22CylinderIsoNerve.{u + 2}.hom ≫
        nerveMap (cospanCylFunctor (X := X) (X' := X') (B := B) (Y := Y) p p' q i hi) ≫
        ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})) :
    IsEquivalenceCylinder HL := by
  let G := cospanCylFunctor (X := X) (X' := X') (B := B) (Y := Y) p p' q i hi
  let H₀ : (Λ[2, 2] : SSet.{u + 2}) ⊗ (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
    horn22CylinderIsoNerve.{u + 2}.hom ≫ nerveMap G ≫
      ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})
  apply (isEquivalenceCylinder_iff HL).2
  rintro ⟨x, hx⟩
  obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  have hCylVal (j : Fin 3) (hj : stdSimplex.obj₀Equiv.symm j ∈ (horn 2 (2 : Fin 3)).obj (op ⦋0⦌)) :
      acc.{u}.ι.app (op ⦋1⦌) (cylinderEdge HL ⟨stdSimplex.obj₀Equiv.symm j, hj⟩) =
      cylinderEdge H₀ ⟨stdSimplex.obj₀Equiv.symm j, hj⟩ := by
    rw [← cylinderEdge_comp, hHLι]
  fin_cases k
  · change IsIso (HomotopyCategory.homMk (Edge.mk' (cylinderEdge HL ⟨stdSimplex.obj₀Equiv.symm 0, hx⟩)))
    apply isIso_acc_edge_of_categoricalEquivalence hX hX' hiCat
    rw [hCylVal 0 hx]
    dsimp only [H₀]
    rw [cylinderEdge_comp]
    let f₀ : (⟨⟨⟨(1, 0), by decide⟩⟩, 0⟩ : CospanCylPoset.{u + 2}) ⟶ ⟨⟨⟨(1, 0), by decide⟩⟩, 1⟩ :=
      homOfLE ⟨ULift.up_le.{0, u + 2}.2 (by decide), by decide⟩
    have hArr' : cylinderEdge horn22CylinderIsoNerve.{u + 2}.hom ⟨stdSimplex.obj₀Equiv.symm 0, hx⟩ =
        ComposableArrows.mk₁ f₀ := by
      refine CategoryTheory.Functor.ext (fun t ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      fin_cases t <;> rfl
    rw [hArr']; exact ordinaryToSimplicialNerve_catInfinity_edge G f₀ i rfl
  · change IsIso (HomotopyCategory.homMk (Edge.mk' (cylinderEdge HL ⟨stdSimplex.obj₀Equiv.symm 1, hx⟩)))
    apply isIso_acc_edge_of_categoricalEquivalence hB hB (SSet.categoricalEquivalences.id_mem B.1)
    rw [hCylVal 1 hx]
    dsimp only [H₀]
    rw [cylinderEdge_comp]
    let f₁ : (⟨⟨⟨(0, 1), by decide⟩⟩, 0⟩ : CospanCylPoset.{u + 2}) ⟶ ⟨⟨⟨(0, 1), by decide⟩⟩, 1⟩ :=
      homOfLE ⟨ULift.up_le.{0, u + 2}.2 (by decide), by decide⟩
    have hArr' : cylinderEdge horn22CylinderIsoNerve.{u + 2}.hom ⟨stdSimplex.obj₀Equiv.symm 1, hx⟩ =
        ComposableArrows.mk₁ f₁ := by
      refine CategoryTheory.Functor.ext (fun t ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      fin_cases t <;> rfl
    rw [hArr']; exact ordinaryToSimplicialNerve_catInfinity_edge G f₁ (𝟙 B.1) rfl
  · change IsIso (HomotopyCategory.homMk (Edge.mk' (cylinderEdge HL ⟨stdSimplex.obj₀Equiv.symm 2, hx⟩)))
    apply isIso_acc_edge_of_categoricalEquivalence hY hY (SSet.categoricalEquivalences.id_mem Y.1)
    rw [hCylVal 2 hx]
    dsimp only [H₀]
    rw [cylinderEdge_comp]
    let f₂ : (⟨⟨⟨(1, 1), by decide⟩⟩, 0⟩ : CospanCylPoset.{u + 2}) ⟶ ⟨⟨⟨(1, 1), by decide⟩⟩, 1⟩ :=
      homOfLE ⟨ULift.up_le.{0, u + 2}.2 (by decide), by decide⟩
    have hArr' : cylinderEdge horn22CylinderIsoNerve.{u + 2}.hom ⟨stdSimplex.obj₀Equiv.symm 2, hx⟩ =
        ComposableArrows.mk₁ f₂ := by
      refine CategoryTheory.Functor.ext (fun t ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      fin_cases t <;> rfl
    rw [hArr']; exact ordinaryToSimplicialNerve_catInfinity_edge G f₂ (𝟙 Y.1) rfl

/-- Every cospan in `Acc` admits a pullback cone in `Acc` that is preserved by the inclusion
`acc.{u}.ι : acc.{u} ⟶ largeCatInfinity.{u}`. -/
theorem exists_preserved_pullback_acc
    (d : (Λ[2, 2] : SSet.{u + 2}) ⟶ acc.{u}) :
    ∃ q : simplicialLeftCone (Λ[2, 2] : SSet.{u + 2}) ⟶ acc.{u},
      simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 2}) ≫ q = d ∧
        IsLimitDiagram q ∧ IsLimitDiagram (q ≫ acc.{u}.ι) := by
  let d₀ := d ≫ acc.{u}.ι
  let e₀₂ := horn₂₂.ι₀₂ ≫ d₀
  let e₁₂ := horn₂₂.ι₁₂ ≫ d₀
  let X : SmallQuasicategory.{u + 1} := catInfinity.vertexEquiv
    ((largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e₀₂))
  let B : SmallQuasicategory.{u + 1} := catInfinity.vertexEquiv
    ((largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e₁₂))
  let Y : SmallQuasicategory.{u + 1} := catInfinity.vertexEquiv
    ((largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv e₀₂))
  have hY : catInfinity.vertexEquiv
      ((largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv e₁₂)) = Y :=
    congrArg catInfinity.vertexEquiv (by
      rw [delta_yonedaEquiv, delta_yonedaEquiv]
      exact congrArg SSet.yonedaEquiv (horn₂₂.isPushout.w_assoc d₀).symm)
  let p : X.1 ⟶ Y.1 := catInfinityOneSimplexFunctor (SSet.yonedaEquiv e₀₂)
  let q : B.1 ⟶ Y.1 := catInfinityOneSimplexFunctor (SSet.yonedaEquiv e₁₂) ≫
    eqToHom (congrArg Subtype.val hY)
  have h₀₂ : SSet.yonedaEquiv (horn₂₂.ι₀₂ ≫ d₀) =
      SSet.yonedaEquiv ((catInfinity.edgeEquiv X Y).symm p).val := by
    have hEq := catInfinity_edgeEquiv_symm_eqToHom (C₀' := X) (C₁' := Y) rfl rfl
      (SSet.yonedaEquiv e₀₂) rfl rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hEq
    exact (congrArg SSet.yonedaEquiv (hEq.trans (Equiv.symm_apply_apply SSet.yonedaEquiv e₀₂))).symm
  have h₁₂ : SSet.yonedaEquiv (horn₂₂.ι₁₂ ≫ d₀) =
      SSet.yonedaEquiv ((catInfinity.edgeEquiv B Y).symm q).val := by
    have hEq := catInfinity_edgeEquiv_symm_eqToHom (C₀' := B) (C₁' := Y) rfl rfl
      (SSet.yonedaEquiv e₁₂) rfl hY
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hEq
    exact (congrArg SSet.yonedaEquiv (hEq.trans (Equiv.symm_apply_apply SSet.yonedaEquiv e₁₂))).symm
  have hMem₀₂ : SSet.yonedaEquiv e₀₂ ∈ acc.{u}.obj (op ⦋1⦌) := by
    have : e₀₂ = (horn₂₂.ι₀₂ ≫ d) ≫ acc.{u}.ι := (Category.assoc _ _ _).symm
    rw [this, SSet.yonedaEquiv_comp]
    exact (SSet.yonedaEquiv (horn₂₂.ι₀₂ ≫ d)).property
  have hMem₁₂ : SSet.yonedaEquiv e₁₂ ∈ acc.{u}.obj (op ⦋1⦌) := by
    have : e₁₂ = (horn₂₂.ι₁₂ ≫ d) ≫ acc.{u}.ι := (Category.assoc _ _ _).symm
    rw [this, SSet.yonedaEquiv_comp]
    exact (SSet.yonedaEquiv (horn₂₂.ι₁₂ ≫ d)).property
  obtain ⟨hX, hYAcc, hpL⟩ := (mem_acc_oneSimplex_iff _).1 hMem₀₂
  obtain ⟨hB, _, hqL₀⟩ := (mem_acc_oneSimplex_iff _).1 hMem₁₂
  have hqL : IsAccessibleFunctor.{u, u + 1} q := by
    simpa only [q, eqToHom_refl, Category.id_comp] using
      isAccessibleFunctor_of_eqToHom_both rfl (congrArg Subtype.val hY) hqL₀
  obtain ⟨X', i, p', hi, hiCat, hp'⟩ := exists_categoricalFibration_factorization p
  let : X.1.Quasicategory := X.2
  let : X'.1.Quasicategory := X'.2
  let : B.1.Quasicategory := B.2
  let : Y.1.Quasicategory := Y.2
  have hX'Acc : IsAccessibleQuasicategory.{u, u + 1} X'.1 :=
    hX.of_categoricalEquivalences hiCat
  have hiL : IsAccessibleFunctor.{u, u + 1} i := isAccessibleFunctor_of_categoricalEquivalence hX hiCat
  have hp'L : IsAccessibleFunctor.{u, u + 1} p' :=
    (isAccessibleFunctor_comp_iff_of_categoricalEquivalence_left hX hX'Acc hiCat p').1
      (hi.symm ▸ hpL)
  obtain ⟨qL, hqLι, hqLLim⟩ :=
    largeCatInfinityPullbackCone_factors_acc (X := X') (B := B) (Y := Y)
      hX'Acc hB hYAcc p' q hp' hp'L hqL
  let G := cospanCylFunctor (X := X) (X' := X') (B := B) (Y := Y) p p' q i hi
  obtain ⟨hH₀, hH₁⟩ := cospan_extract_cylinder (X := X) (X' := X') (B := B) (Y := Y)
    d₀ p p' q i hi hp' h₀₂ h₁₂
  have hGObj (a : CospanCylPoset.{u + 2}) : IsAccessibleQuasicategory.{u, u + 1} (G.obj a).1 := by
    change IsAccessibleQuasicategory.{u, u + 1} (cospanCylObjIdx (X := X) (X' := X') (B := B) (Y := Y)
      (cospanCylIdxOf a)).1
    cases cospanCylIdxOf a
    · exact hX
    · exact hX'Acc
    · exact hB
    · exact hB
    · exact hYAcc
    · exact hYAcc
  have hGMapIdx {ia ib : CospanCylIdx} (h' : cospanCylIdxLE ia ib) :
      IsAccessibleFunctor.{u, u + 1} (cospanCylMapIdx (X := X) (X' := X') (B := B) (Y := Y)
        p p' q i h') :=
    match ia, ib, h' with
    | .x0, .x0, _ => IsAccessibleFunctor.id hX
    | .x0, .x1, _ => hiL
    | .x0, .y0, _ => hpL
    | .x0, .y1, _ => hpL
    | .x1, .x1, _ => IsAccessibleFunctor.id hX'Acc
    | .x1, .y1, _ => hp'L
    | .b0, .b0, _ => IsAccessibleFunctor.id hB
    | .b0, .b1, _ => IsAccessibleFunctor.id hB
    | .b0, .y0, _ => hqL
    | .b0, .y1, _ => hqL
    | .b1, .b1, _ => IsAccessibleFunctor.id hB
    | .b1, .y1, _ => hqL
    | .y0, .y0, _ => IsAccessibleFunctor.id hYAcc
    | .y0, .y1, _ => IsAccessibleFunctor.id hYAcc
    | .y1, .y1, _ => IsAccessibleFunctor.id hYAcc
  have hGMap {a b : CospanCylPoset.{u + 2}} (h : a ≤ b) :
      IsAccessibleFunctor.{u, u + 1} (cospanCylMapIdx (X := X) (X' := X') (B := B) (Y := Y)
        p p' q i (cospanCylIdxLE_of_le h)) :=
    hGMapIdx (cospanCylIdxLE_of_le h)
  obtain ⟨HL, hHLι⟩ := ordinaryPosetDiagram_factors_acc G hGObj
    (fun h ↦ ⟨cospanCylMapIdx p p' q i (cospanCylIdxLE_of_le h), rfl, hGMap h⟩)
    horn22CylinderIsoNerve.{u + 2}.hom
  have hHL₀ : SSet.ι₀ ≫ HL = d := by
    apply (cancel_mono acc.{u}.ι).1; rw [Category.assoc, hHLι, hH₀]
  have hHL₁ : SSet.ι₁ ≫ HL = simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 2}) ≫ qL := by
    apply (cancel_mono acc.{u}.ι).1; rw [Category.assoc, hHLι, hH₁, Category.assoc, hqLι]
  have hHLEquiv : IsEquivalenceCylinder HL :=
    isEquivalenceCylinder_cospanCyl_acc (X := X) (X' := X') (B := B) (Y := Y)
      hX hX'Acc hB hYAcc p p' q i hi hiCat HL hHLι
  exact exists_preserved_limit_of_equivalenceCylinder acc.{u}.ι qL HL hHLEquiv hHL₀ hHL₁
    hqLLim (by rw [hqLι]; exact isLimitDiagram_largeCatInfinityPullbackCone (X := X') p' q hp')

/-- `Acc` admits pullbacks. -/
theorem admitsPullbacks_acc : AdmitsPullbacks (acc.{u} : SSet.{u + 2}) := fun d ↦ by
  obtain ⟨q, hq, hLim, _⟩ := exists_preserved_pullback_acc d
  exact ⟨q, hq, hLim⟩

/-- The inclusion `acc.{u}.ι : acc.{u} ⟶ largeCatInfinity.{u}` preserves pullbacks: it carries
every pullback diagram in `Acc` to a pullback diagram. -/
theorem preservesPullbacks_acc_ι : PreservesPullbacks acc.{u}.ι := fun c hc ↦ by
  obtain ⟨q₁, hBase, h₁, hF₁⟩ :=
    exists_preserved_pullback_acc (simplicialLeftConeDiagram.app _ ≫ c)
  exact isLimitDiagram_postcomp_of_exists_preserved_limit acc.{u}.ι hBase h₁ hc hF₁

/-! ### HTT Proposition 5.4.7.3 -/

/-- **HTT Proposition 5.4.7.3 (existence of small limits).** The ∞-category `Acc` of accessible
∞-categories and accessible functors admits all `u`-small limits. -/
theorem admitsSmallLimitsOfSize_acc : AdmitsSmallLimitsOfSize.{u, u + 2} (acc.{u} : SSet.{u + 2}) :=
  admitsSmallLimitsOfSize_of_admitsPullbacks_and_products admitsPullbacks_acc.{u}
    admitsSmallProducts_acc.{u}

/-- **HTT Proposition 5.4.7.3 (preservation of small limits).** The inclusion
`acc.{u}.ι : Acc ⟶ \widehat{Cat}_∞` carries every `u`-small limit diagram in `Acc` to a limit
diagram. -/
theorem preservesSmallLimitsOfSize_acc_ι : PreservesSmallLimitsOfSize.{u, u + 2} acc.{u}.ι :=
  preservesSmallLimitsOfSize_of_preservesPullbacks_and_products admitsPullbacks_acc.{u}
    admitsSmallProducts_acc.{u} preservesPullbacks_acc_ι.{u} preservesSmallProducts_acc_ι.{u}

/-- **HTT Proposition 5.4.7.3.** The ∞-category `Acc` admits `u`-small limits, and the inclusion
`Acc ⊆ \widehat{Cat}_∞` preserves `u`-small limits. -/
theorem acc_admitsSmallLimits_and_preserves :
    AdmitsSmallLimitsOfSize.{u, u + 2} (acc.{u} : SSet.{u + 2}) ∧
      PreservesSmallLimitsOfSize.{u, u + 2} acc.{u}.ι :=
  ⟨admitsSmallLimitsOfSize_acc, preservesSmallLimitsOfSize_acc_ι⟩

end

end HigherToposTheory
