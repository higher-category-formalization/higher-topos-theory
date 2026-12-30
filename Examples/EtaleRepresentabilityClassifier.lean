module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherToposTheory.Chapter6.EtaleGeometricMorphisms
import HigherToposTheory.Chapter6.EtaleRepresentabilityClassifier
import HigherToposTheory.Chapter6.FinalInfinityTopos
import HigherToposTheory.Chapter6.LTopSlicePushouts

/-!
# Examples and Negative Controls for `EtaleRepresentabilityClassifier` (toward HTT Lemma 6.3.5.25)

This file uses narrow imports only (never `import HigherToposTheory`) and exercises the exported
declarations of `HigherToposTheory.Chapter6.EtaleRepresentabilityClassifier` at a symbolic
universe `u`, together with sharp negative controls:

1. **Étale arrow ∞-category `Fun^{ét}(Δ¹, LTop)` and coherent slice classifier**:
   - `example_lTopEtaleArrows_idSection`: evaluates `lTopEtaleArrowsIdSection` at `spaces.{u}`,
     verifying `mem_lTopEtaleArrows_obj_zero`, `lTopEtaleArrowsIdSection_comp_source`,
     `lTopEtaleArrowsIdSection_comp_target`, and `isQuasicategoryLeftAdjoint_lTopEtaleArrowsIdSection`.
   - `example_pushoutSquare_lTopEtaleArrows`: instantiates `exists_pushoutSquare_lTopEtaleArrows`
     on the non-equivalence étale slice `π : 𝒮_{/twoPoints} ⟶ 𝒮` (over the two-point space
     `discreteKan (ULift Bool)`) and the identity geometric morphism of `spaces.{u}`, producing an
     actual edge in `lTopEtaleArrows.{u}` whose uncurried square is a pushout square in `LTop.{u}`.
   - `example_coherentSliceClassifier_self`: exercises `coherentSliceClassifier_of_etaleArrows`,
     `CoherentSliceClassifier.categoricalEquivalences_comparison`, and
     `categoricalEquivalences_etaleSliceFunctor_of_isFullyFaithful` on `isInfinityTopos_spaces.{u}`.
   - `example_cocartesianFibrationEquivalence_id`: exercises
     `cocartesianFibrationEquivalence_of_vertexFibers` on any coCartesian fibration `p : A ⟶ S`.

2. **Marked Yoneda `β`, mate cancellation `δ_Y^f γ_S ≃ γ_W L δ_X`, and sheafhood**:
   - `example_markedArrowOver_fin3`: on the non-discrete quasicategory `nerve (ULift.{u} (Fin 3))`,
     applies `exists_markedArrowOver_of_homMk_eq` and `exists_markedYoneda_lift` to the
     non-degenerate composable pair `0 ⟶ 1 ⟶ 2`, producing an explicit 2-simplex `MarkedArrowOver`
     and checking `MarkedArrowOver.homMk_comp`.
   - `example_mateCancellation_positive`: on `nerve (Type u)` with a genuine non-identity
     automorphism `Bool.not` on `ULift Bool`, applies `isIso_fiberComparison_of_mateSquare` to
     deduce `IsIso (homMk δ_Y)`.
   - `example_mateCancellation_negative_without_universality` (**negative control**): shows that
     dropping `IsIso (homMk γ_W)` (the universality pullback condition) breaks `IsIso (homMk δ_Y)`
     even when `L = id`, `δ_X = id`, `γ_S = id`, and `homMk γ_S ≫ homMk δ_Y = homMk (δ_X.map L) ≫ homMk γ_W`.
   - `example_markedYoneda_sheafhood_and_conjugation`: exercises `isIso_markedYoneda_at_topos`,
     `isEquivalenceEdge_markedYoneda_of_mateTransport`, `isLTopSheaf_of_markedYoneda_equivalence`,
     `evalLTopPresheafEdge`, and `isPullbackSquare_iff_of_equivalence_conjugation`.

3. **Counterexample to bare absolute endpoint equivalence (`@Yonoha`
   `#3650#issuecomment-8131642964` §3)**:
   For `L = diag : Type u ⟶ Type u × Type u ⊣ R = prod : Type u × Type u ⟶ Type u`,
   `A_F = PUnit ⊂ A_G = ULift Bool`, `B_F = (PUnit, PUnit) ⊂ B_G = (ULift Bool, ULift Bool)`:
   - `yonohaCounterexample_native_mate_isPullback`: BOTH coordinate squares of the native mate
     `θ : L(A) ⟶ B` are pullbacks in `Type u` (`IsPullback`).
   - `yonohaCounterexample_direct_equiv_comm`: the automorphism `c : R(B_G) ≃ R(B_G)` fixing
     `(false, false)` and `(true, false)` and swapping `(true, true) ↔ (false, true)` commutes
     strictly with `R(b) : R(B_F) ⟶ R(B_G)`, so the twisted direct map `d' = c ∘ d` is naturally
     isomorphic to `d`.
   - `yonohaCounterexample_twisted_first_mate_not_isPullback`: the first coordinate square of the
     twisted mate `θ' : L(A) ⟶ B` is **NOT** a pullback (`¬ IsPullback`), proving bare absolute
     endpoint equivalence is genuinely insufficient for pullback invariance of mates without
     geometric coherence (`E_h`).
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.UniversalToposSheafMorphisms
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.EtaleRepresentabilityClassifier
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.Examples.EtaleRepresentabilityClassifier

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Part 1: `Fun^{ét}(Δ¹, LTop)` and coherent slice classifier -/

/-- Evaluating `lTopEtaleArrowsIdSection` at `spaces.{u}` yields a vertex of `lTopEtaleArrows.{u}`
whose underlying arrow in `LTop.{u}` is an étale left geometric morphism, and
`lTopEtaleArrowsIdSection ⊣ lTopEtaleArrowsSource` unconditionally. -/
theorem example_lTopEtaleArrows_idSection :
    let vSpaces : (LTop.{u} : SSet.{u + 2}) _⦋0⦌ := lTopVertex (.of isInfinityTopos_spaces.{u})
    let arr : (lTopEtaleArrows.{u} : SSet.{u + 2}) _⦋0⦌ :=
      lTopEtaleArrowsIdSection.{u}.app (op ⦋0⦌) vSpaces
    IsQuasicategoryLeftAdjoint lTopEtaleArrowsIdSection.{u} lTopEtaleArrowsSource.{u} ∧
    lTopEtaleArrowsSource.{u}.app (op ⦋0⦌) arr = vSpaces ∧
    lTopEtaleArrowsTarget.{u}.app (op ⦋0⦌) arr = vSpaces ∧
    EtaleSliceFibration.IsEtaleLeftGeometricMorphism.{u, u + 1}
      (EtaleSliceFunctor.lTopEdgeInverseImage
        (Edge.mk' (SSet.yonedaEquiv
          ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 2})
            (LTop.{u} : SSet.{u + 2})).symm arr.val)))) := by
  intro vSpaces arr
  refine ⟨isQuasicategoryLeftAdjoint_lTopEtaleArrowsIdSection.{u}, ?_, ?_, ?_⟩
  · exact ConcreteCategory.congr_hom
      (NatTrans.congr_app lTopEtaleArrowsIdSection_comp_source.{u} (op ⦋0⦌)) vSpaces
  · exact ConcreteCategory.congr_hom
      (NatTrans.congr_app lTopEtaleArrowsIdSection_comp_target.{u} (op ⦋0⦌)) vSpaces
  · exact (mem_lTopEtaleArrows_obj_zero arr.val).1 arr.property

/-- Instantiating `exists_pushoutSquare_lTopEtaleArrows` on a concrete non-equivalence étale slice
`π : 𝒮_{/twoPoints} ⟶ 𝒮` and `f = id_𝒮` produces an actual edge in `lTopEtaleArrows.{u}` whose
uncurried square in `LTop.{u}` is a pushout square. -/
theorem example_pushoutSquare_lTopEtaleArrows :
    let twoPts : spaces.{u} _⦋0⦌ := spaces.ofKan (discreteKan (ULift.{u} Bool))
    ∃ (_ : GeometricMorphism.{u, u + 1}
        (simplicialOvercategory (SSet.const twoPts : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
        spaces.{u})
      (e : (Δ[1] : SSet.{u + 2}) ⟶ (lTopEtaleArrows.{u} : SSet.{u + 2})),
      IsPushoutSquare ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫
        uncurry (e ≫ lTopEtaleArrows.{u}.ι)) := by
  intro twoPts
  let f : GeometricMorphism.{u, u + 1} spaces.{u} spaces.{u} :=
    geometricMorphismId isInfinityTopos_spaces.{u}
  have : spaces.{u}.Quasicategory := isInfinityTopos_spaces.{u}.quasicategory_ambient
  have : (simplicialOvercategory (SSet.const twoPts : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have : (simplicialOvercategory
      (SSet.const (f.inverseImage.app (op ⦋0⦌) twoPts) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨π, hAdj, hπEt⟩ := isInfinityTopos_spaces.{u}.exists_isEtale_slice twoPts
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hAdj
  have _ := isEtaleLeftGeometricMorphism_lTopEdge_of_isEtale π hπEt
  obtain ⟨e, _, _, _, hPo, _⟩ :=
    exists_pushoutSquare_lTopEtaleArrows f π η hη π η hη hπEt hπEt
  exact ⟨π, e, hPo⟩

/-- Exercising `coherentSliceClassifier_of_etaleArrows`,
`CoherentSliceClassifier.categoricalEquivalences_comparison`, and
`categoricalEquivalences_etaleSliceFunctor_of_isFullyFaithful` on `spaces.{u}`. -/
theorem example_coherentSliceClassifier_self
    (hE : IsCocartesianFibration lTopEtaleArrowsSource.{u})
    (hFF : SimplicialMap.IsFullyFaithful
      (EtaleSliceFunctor.etaleSliceFunctor isInfinityTopos_spaces.{u})) :
    SSet.categoricalEquivalences (coherentSliceClassifier_of_etaleArrows.{u} hE).comparison ∧
    SSet.categoricalEquivalences
      (EtaleSliceFunctor.etaleSliceFunctor isInfinityTopos_spaces.{u}) :=
  ⟨(coherentSliceClassifier_of_etaleArrows.{u} hE).categoricalEquivalences_comparison hE,
    categoricalEquivalences_etaleSliceFunctor_of_isFullyFaithful isInfinityTopos_spaces.{u} hFF⟩

/-- Exercising `cocartesianFibrationEquivalence_of_vertexFibers` on any coCartesian fibration
`p : A ⟶ S` with `T = 𝟙 A`. -/
theorem example_cocartesianFibrationEquivalence_id {A S : SSet.{u}} {p : A ⟶ S}
    (hp : IsCocartesianFibration p) :
    SSet.categoricalEquivalences (𝟙 A) :=
  cocartesianFibrationEquivalence_of_vertexFibers hp hp (𝟙 A) (Category.id_comp p)
    (fun e he ↦ by rwa [Category.comp_id])
    (fun s ↦ by
      have hId : baseChangeMap (r := 𝟙 A) (p := p) (q := p) (Category.id_comp p) s = 𝟙 _ := by
        apply pullback.hom_ext
        · rw [baseChangeMap_fst, Category.comp_id, Category.id_comp]
        · rw [baseChangeMap_snd, Category.id_comp]
      rw [hId]
      exact categoricalEquivalences.id_mem _)

/-! ### Part 2: Marked Yoneda `β`, mate cancellation, negative control, and sheafhood -/

/-- Positive non-degenerate witness for `exists_markedArrowOver_of_homMk_eq`,
`exists_markedYoneda_lift`, and `MarkedArrowOver.homMk_comp` in `nerve (ULift.{u} (Fin 3))` on the
strictly increasing chain `0 ⟶ 1 ⟶ 2`. -/
theorem example_markedArrowOver_fin3 :
    let P : SSet.{u} := nerve (ULift.{u} (Fin 3))
    let v0 : P _⦋0⦌ := ComposableArrows.mk₀ (ULift.up (0 : Fin 3))
    let v1 : P _⦋0⦌ := ComposableArrows.mk₀ (ULift.up (1 : Fin 3))
    let v2 : P _⦋0⦌ := ComposableArrows.mk₀ (ULift.up (2 : Fin 3))
    let f12 : (ULift.up (1 : Fin 3) : ULift.{u} (Fin 3)) ⟶ ULift.up (2 : Fin 3) :=
      homOfLE (show (ULift.up (1 : Fin 3) : ULift.{u} (Fin 3)) ≤ ULift.up 2 from by decide)
    let f02 : (ULift.up (0 : Fin 3) : ULift.{u} (Fin 3)) ⟶ ULift.up (2 : Fin 3) :=
      homOfLE (show (ULift.up (0 : Fin 3) : ULift.{u} (Fin 3)) ≤ ULift.up 2 from by decide)
    let α : Edge v1 v2 := Edge.mk (ComposableArrows.mk₁ f12)
      (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
    let gρ : Edge v0 v2 := Edge.mk (ComposableArrows.mk₁ f02)
      (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
    ∃ m : MarkedArrowOver α gρ,
      homMk m.hom ≫ homMk α = homMk gρ := by
  intro P v0 v1 v2 f12 f02 α gρ
  let f01 : (ULift.up (0 : Fin 3) : ULift.{u} (Fin 3)) ⟶ ULift.up (1 : Fin 3) :=
    homOfLE (show (ULift.up (0 : Fin 3) : ULift.{u} (Fin 3)) ≤ ULift.up 1 from by decide)
  let β : Edge v0 v1 := Edge.mk (ComposableArrows.mk₁ f01)
    (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
  have hTri : Edge.CompStruct β α gρ :=
    Edge.CompStruct.mk (ComposableArrows.mk₂ f01 f12)
      (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))
      (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))
      (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))
  have hComm : homMk β ≫ homMk α = homMk gρ := HomotopyCategory.homMk_comp_homMk hTri
  obtain ⟨m⟩ := exists_markedArrowOver_of_homMk_eq β hComm
  have _ : Nonempty (MarkedArrowOver α gρ) := exists_markedYoneda_lift α gρ ⟨β, hComm⟩
  exact ⟨m, MarkedArrowOver.homMk_comp m⟩

/-- Positive moving mate-cancellation witness (`isIso_fiberComparison_of_mateSquare`):
in `nerve (Type u)` with `L = 𝟙 _`, taking `δ_X` to be the non-identity involution `Bool.not` on
`ULift Bool`, `γ_S = swap`, `γ_W = id`, and `δ_Y = id`, `isIso_fiberComparison_of_mateSquare`
certifies `IsIso (homMk δ_Y)`. -/
theorem example_mateCancellation_positive :
    let D : SSet.{u + 1} := nerve (Type u)
    let B : D _⦋0⦌ := ComposableArrows.mk₀ (ULift.{u} Bool)
    let idEdge : Edge B B := Edge.id B
    IsIso (homMk idEdge) := by
  intro D B idEdge
  let swapFn : ULift.{u} Bool ⟶ ULift.{u} Bool := TypeCat.ofHom fun x ↦ ULift.up (!x.down)
  let swapEdge : Edge B B := Edge.mk (ComposableArrows.mk₁ swapFn)
    (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
  have hSwapSq : swapFn ≫ swapFn = 𝟙 (ULift.{u} Bool) := by
    ext ⟨b⟩; cases b <;> rfl
  have hSwapIso : IsIso (homMk swapEdge) := by
    have hC : Edge.CompStruct swapEdge swapEdge idEdge :=
      Edge.CompStruct.mk (ComposableArrows.mk₂ swapFn swapFn)
        (ComposableArrows.ext₁ rfl rfl (by
          change swapFn = swapFn; rfl))
        (ComposableArrows.ext₁ rfl rfl (by
          change swapFn = swapFn; rfl))
        (ComposableArrows.ext₁ rfl rfl (by
          change swapFn ≫ swapFn = 𝟙 _; exact hSwapSq))
    have hSq : homMk swapEdge ≫ homMk swapEdge = 𝟙 _ :=
      (HomotopyCategory.homMk_comp_homMk hC).trans (HomotopyCategory.homMk_id B)
    exact ⟨⟨homMk swapEdge, hSq, hSq⟩⟩
  have hIdIso : IsIso (homMk idEdge) := by
    rw [HomotopyCategory.homMk_id]; infer_instance
  have hMate : homMk swapEdge ≫ homMk idEdge = homMk (swapEdge.map (𝟙 D)) ≫ homMk idEdge := by
    have : swapEdge.map (𝟙 D) = swapEdge := by ext; rfl
    rw [this]
  exact isIso_fiberComparison_of_mateSquare (𝟙 D) swapEdge swapEdge idEdge idEdge
    hSwapIso hSwapIso hIdIso hMate

/-- **Negative control for `isIso_fiberComparison_of_mateSquare` (dropping universality `γ_W`)**:
in `nerve (Type u)` with `L = 𝟙 _`, `δ_X = id` and `γ_S = id` are invertible and
`homMk γ_S ≫ homMk δ_Y = homMk (δ_X.map L) ≫ homMk γ_W` holds strictly, yet when `γ_W` is the
non-bijective collapse `ULift Bool ⟶ PUnit`, `δ_Y = γ_W` is **not** invertible in the homotopy
category. -/
theorem example_mateCancellation_negative_without_universality :
    let D : SSet.{u + 1} := nerve (Type u)
    let B : D _⦋0⦌ := ComposableArrows.mk₀ (ULift.{u} Bool)
    let U : D _⦋0⦌ := ComposableArrows.mk₀ PUnit.{u + 1}
    let collapseFn : ULift.{u} Bool ⟶ PUnit.{u + 1} := TypeCat.ofHom fun _ ↦ PUnit.unit
    let collapse : Edge B U := Edge.mk (ComposableArrows.mk₁ collapseFn)
      (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
    let idB : Edge B B := Edge.id B
    IsIso (homMk idB) ∧
    homMk idB ≫ homMk collapse = homMk (idB.map (𝟙 D)) ≫ homMk collapse ∧
    ¬ IsIso (homMk collapse) := by
  intro D B U collapseFn collapse idB
  have hId : IsIso (homMk idB) := by
    rw [HomotopyCategory.homMk_id]; infer_instance
  have hComm : homMk idB ≫ homMk collapse = homMk (idB.map (𝟙 D)) ≫ homMk collapse := by
    have : idB.map (𝟙 D) = idB := by ext; rfl
    rw [this]
  refine ⟨hId, hComm, fun hIso ↦ ?_⟩
  obtain ⟨g, hg⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective
    ((homotopyCategoryIsoEdgeHomotopyCategory D).hom.toFunctor.map (inv (homMk collapse)))
  have h2 : SSet.Truncated.HomotopyCategory₂.homMk collapse.toTruncated ≫
      SSet.Truncated.HomotopyCategory₂.homMk g =
      SSet.Truncated.HomotopyCategory₂.homMk idB.toTruncated := by
    rw [hg, ← homotopyCategoryIsoEdgeHomotopyCategory_hom_map, ← Functor.map_comp,
      IsIso.hom_inv_id, ← HomotopyCategory.homMk_id B,
      homotopyCategoryIsoEdgeHomotopyCategory_hom_map]
  let t : Edge.CompStruct collapse (Edge.ofTruncated g) idB :=
    Edge.CompStruct.ofTruncated (SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac h2)
  let σ : ComposableArrows (Type u) 2 := t.simplex
  have hTrans : ∀ {a b : ComposableArrows (Type u) 1} (h : a = b),
      a.map' 0 1 = eqToHom (congrArg (fun c : ComposableArrows (Type u) 1 ↦ c.obj 0) h) ≫
        b.map' 0 1 ≫ eqToHom (congrArg (fun c : ComposableArrows (Type u) 1 ↦ c.obj 1) h.symm) := by
    rintro a _ rfl; simp
  have h0 : σ.obj 0 = ULift.{u} Bool :=
    congrArg (fun c : ComposableArrows (Type u) 1 ↦ c.obj 0) t.d₂
  have h1 : σ.obj 1 = PUnit.{u + 1} :=
    congrArg (fun c : ComposableArrows (Type u) 1 ↦ c.obj 1) t.d₂
  have h2obj : σ.obj 2 = ULift.{u} Bool :=
    congrArg (fun c : ComposableArrows (Type u) 1 ↦ c.obj 1) t.d₁
  have hId02 : σ.map' 0 2 = eqToHom h0 ≫ 𝟙 (ULift.{u} Bool) ≫ eqToHom h2obj.symm := by
    have hD1 := hTrans t.d₁
    have hIdB : (idB.edge : ComposableArrows (Type u) 1).map' 0 1 = 𝟙 (ULift.{u} Bool) := by
      change B.map (𝟙 (0 : Fin 1)) = 𝟙 (ULift.{u} Bool)
      exact B.map_id 0
    exact hD1.trans (by rw [hIdB])
  have hComp : σ.map' 0 1 ≫ σ.map' 1 2 = σ.map' 0 2 := by
    exact (σ.map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1))
      (homOfLE (by decide : (1 : Fin 3) ≤ 2))).symm
  have hFact : (eqToHom h0.symm ≫ σ.map' 0 1 ≫ eqToHom h1) ≫
      (eqToHom h1.symm ≫ σ.map' 1 2 ≫ eqToHom h2obj) = 𝟙 (ULift.{u} Bool) := by
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (σ.map' 0 1), hComp, hId02]
    simp
  have hEq : (eqToHom h1.symm ≫ σ.map' 1 2 ≫ eqToHom h2obj) PUnit.unit = ULift.up false ∧
      (eqToHom h1.symm ≫ σ.map' 1 2 ≫ eqToHom h2obj) PUnit.unit = ULift.up true := by
    constructor
    · exact congrArg (fun f : ULift.{u} Bool ⟶ ULift.{u} Bool ↦ f (ULift.up false)) hFact
    · exact congrArg (fun f : ULift.{u} Bool ⟶ ULift.{u} Bool ↦ f (ULift.up true)) hFact
  exact Bool.false_ne_true (congrArg ULift.down (hEq.1.symm.trans hEq.2))

/-- Exercising `isIso_markedYoneda_at_topos`, `isEquivalenceEdge_markedYoneda_of_mateTransport`,
`isLTopSheaf_of_markedYoneda_equivalence`, `evalLTopPresheafEdge`, and
`isPullbackSquare_iff_of_equivalence_conjugation`. -/
theorem example_markedYoneda_sheafhood_and_conjugation
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {H F G : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}) _⦋0⦌}
    {α : Edge F G} {gρ : Edge H G} {m : MarkedArrowOver α gρ}
    (D : MarkedMateTransportData hX α gρ m)
    (hF : IsLTopSheaf.{u}
      ((functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm F))
    (v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌)
    (sq : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ spaces.{u + 1}) :
    IsIso (homMk (evalLTopPresheafEdge m.hom v)) ∧
    IsEquivalenceEdge (SSet.yonedaEquiv.symm m.hom.edge) ∧
    IsLTopSheaf.{u}
      ((functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm H) ∧
    (IsPullbackSquare sq ↔ IsPullbackSquare sq) := by
  refine ⟨isIso_markedYoneda_at_topos hX D v,
    isEquivalenceEdge_markedYoneda_of_mateTransport hX D,
    (isLTopSheaf_of_markedYoneda_equivalence hX D hF).1,
    isPullbackSquare_iff_of_equivalence_conjugation
      (E := 𝟙 spaces.{u + 1}) (categoricalEquivalences.id_mem _)
      (by rw [Category.comp_id]; exact AreHomotopic.refl sq)⟩

/-! ### Part 3: `@Yonoha` `#3650#issuecomment-8131642964` §3 counterexample to bare absolute endpoint equivalence -/

/-- Inclusion of `{false}` into `Bool` (`A_F = PUnit ⟶ A_G = ULift Bool`). -/
def yonohaIncl : PUnit.{u + 1} ⟶ ULift.{u} Bool := TypeCat.ofHom fun _ ↦ ULift.up false

/-- Native direct map `d_G : A_G = ULift Bool ⟶ R(B_G) = ULift Bool × ULift Bool` sending
`x ↦ (x, x)` (diagonal). -/
def yonohaDirectNativeG : ULift.{u} Bool ⟶ ULift.{u} Bool × ULift.{u} Bool :=
  TypeCat.ofHom fun x ↦ (x, x)

/-- Native direct map `d_F : A_F = PUnit ⟶ R(B_F) = PUnit × PUnit`. -/
def yonohaDirectNativeF : PUnit.{u + 1} ⟶ PUnit.{u + 1} × PUnit.{u + 1} :=
  TypeCat.ofHom fun _ ↦ (PUnit.unit, PUnit.unit)

/-- The product map `R(b) : PUnit × PUnit ⟶ ULift Bool × ULift Bool` including `(false, false)`. -/
def yonohaRb : PUnit.{u + 1} × PUnit.{u + 1} ⟶ ULift.{u} Bool × ULift.{u} Bool :=
  TypeCat.ofHom fun _ ↦ (ULift.up false, ULift.up false)

/-- The automorphism `c : R(B_G) ≃ R(B_G)` (`Bool × Bool ≃ Bool × Bool`) fixing
`(false, false)` and `(true, false)` and swapping `(true, true) ↔ (false, true)`
(`@Yonoha` `#3650#issuecomment-8131642964` §3). -/
def yonohaTwist : ULift.{u} Bool × ULift.{u} Bool ≃ ULift.{u} Bool × ULift.{u} Bool where
  toFun
    | (ULift.up false, ULift.up false) => (ULift.up false, ULift.up false)
    | (ULift.up true, ULift.up false) => (ULift.up true, ULift.up false)
    | (ULift.up true, ULift.up true) => (ULift.up false, ULift.up true)
    | (ULift.up false, ULift.up true) => (ULift.up true, ULift.up true)
  invFun
    | (ULift.up false, ULift.up false) => (ULift.up false, ULift.up false)
    | (ULift.up true, ULift.up false) => (ULift.up true, ULift.up false)
    | (ULift.up true, ULift.up true) => (ULift.up false, ULift.up true)
    | (ULift.up false, ULift.up true) => (ULift.up true, ULift.up true)
  left_inv := fun ⟨⟨a⟩, ⟨b⟩⟩ ↦ by cases a <;> cases b <;> rfl
  right_inv := fun ⟨⟨a⟩, ⟨b⟩⟩ ↦ by cases a <;> cases b <;> rfl

/-- `yonohaTwist` as an isomorphism in `Type u`. -/
def yonohaTwistHom : ULift.{u} Bool × ULift.{u} Bool ⟶ ULift.{u} Bool × ULift.{u} Bool :=
  TypeCat.ofHom yonohaTwist

/-- Twisted direct map `d'_G = c ∘ d_G : A_G ⟶ R(B_G)` sending `false ↦ (false, false)` and
`true ↦ (false, true)`. -/
def yonohaDirectTwistedG : ULift.{u} Bool ⟶ ULift.{u} Bool × ULift.{u} Bool :=
  yonohaDirectNativeG ≫ yonohaTwistHom

/-- **Direct-arrow equivalence**: `(id_A, c)` is a strict natural isomorphism of arrows in
`Type u` from `(yonohaDirectNativeF, yonohaDirectNativeG)` to
`(yonohaDirectNativeF, yonohaDirectTwistedG)`. -/
theorem yonohaCounterexample_direct_equiv_comm :
    IsIso yonohaTwistHom.{u} ∧
    yonohaIncl.{u} ≫ yonohaDirectNativeG.{u} = yonohaDirectNativeF.{u} ≫ yonohaRb.{u} ∧
    yonohaRb.{u} ≫ yonohaTwistHom.{u} = yonohaRb.{u} ∧
    yonohaIncl.{u} ≫ yonohaDirectTwistedG.{u} = yonohaDirectNativeF.{u} ≫ yonohaRb.{u} := by
  refine ⟨⟨⟨TypeCat.ofHom yonohaTwist.{u}.symm, ?_, ?_⟩⟩, ?_, ?_, ?_⟩
  · ext ⟨⟨a⟩, ⟨b⟩⟩ <;> cases a <;> cases b <;> rfl
  · ext ⟨⟨a⟩, ⟨b⟩⟩ <;> cases a <;> cases b <;> rfl
  · ext _ <;> rfl
  · ext _ <;> rfl
  · ext _ <;> rfl

/-- **Native mates are pullbacks**: under `L = diag ⊣ R = prod`, the mate of
`(yonohaDirectNativeF, yonohaDirectNativeG)` has BOTH first and second coordinate squares equal to
`(id_{PUnit}, id_{ULift Bool})` between `yonohaIncl` and `yonohaIncl`, which is a pullback square
in `Type u`. -/
theorem yonohaCounterexample_native_mate_isPullback :
    let mate₁F : PUnit.{u + 1} ⟶ PUnit.{u + 1} := TypeCat.ofHom fun x ↦ (yonohaDirectNativeF x).1
    let mate₁G : ULift.{u} Bool ⟶ ULift.{u} Bool := TypeCat.ofHom fun x ↦ (yonohaDirectNativeG x).1
    let mate₂F : PUnit.{u + 1} ⟶ PUnit.{u + 1} := TypeCat.ofHom fun x ↦ (yonohaDirectNativeF x).2
    let mate₂G : ULift.{u} Bool ⟶ ULift.{u} Bool := TypeCat.ofHom fun x ↦ (yonohaDirectNativeG x).2
    IsPullback mate₁F yonohaIncl.{u} yonohaIncl.{u} mate₁G ∧
    IsPullback mate₂F yonohaIncl.{u} yonohaIncl.{u} mate₂G := by
  have hPb : IsPullback (𝟙 PUnit.{u + 1}) yonohaIncl.{u} yonohaIncl.{u} (𝟙 (ULift.{u} Bool)) :=
    IsPullback.of_horiz_isIso ⟨by ext _; rfl⟩
  exact ⟨hPb, hPb⟩

/-- **Twisted first mate is NOT a pullback (`@Yonoha` `#3650#issuecomment-8131642964` §3)**:
the first coordinate of the mate of `d' = c ∘ d` collapses all of `ULift Bool` to `false`, so its
fiber over `yonohaIncl () = false` has two points (`false` and `true`) whereas `A_F = PUnit` has
only one. Hence bare absolute endpoint equivalence `(c ∘ d = d')` does NOT preserve the pullback
property of mates. -/
theorem yonohaCounterexample_twisted_first_mate_not_isPullback :
    let mate₁'F : PUnit.{u + 1} ⟶ PUnit.{u + 1} := TypeCat.ofHom fun x ↦ (yonohaDirectNativeF x).1
    let mate₁'G : ULift.{u} Bool ⟶ ULift.{u} Bool := TypeCat.ofHom fun x ↦ (yonohaDirectTwistedG x).1
    ¬ IsPullback mate₁'F yonohaIncl.{u} yonohaIncl.{u} mate₁'G := by
  intro mate₁'F mate₁'G hPb
  let cFst : PUnit.{u + 1} ⟶ PUnit.{u + 1} := TypeCat.ofHom fun _ ↦ PUnit.unit
  let cSnd : PUnit.{u + 1} ⟶ ULift.{u} Bool := TypeCat.ofHom fun _ ↦ ULift.up true
  have hComm : cFst ≫ yonohaIncl.{u} = cSnd ≫ mate₁'G := by
    ext _; rfl
  have hSnd := congrArg (fun f : PUnit.{u + 1} ⟶ ULift.{u} Bool ↦ f PUnit.unit)
    (hPb.lift_snd cFst cSnd hComm)
  -- `yonohaIncl (lift ()) = ULift.up false` while `cSnd () = ULift.up true`!
  exact Bool.false_ne_true (congrArg ULift.down hSnd)

end

end HigherToposTheory.Examples.EtaleRepresentabilityClassifier
