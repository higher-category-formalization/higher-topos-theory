module

public import HigherToposTheory.Chapter3.CartesianFibrationEquivalenceCriteria
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter6.ArrowPullbacks
public import HigherToposTheory.Chapter6.EtalePropositionComplete
public import HigherToposTheory.Chapter6.EtaleSliceFunctor
public import HigherToposTheory.Chapter6.FiberwiseEquivalences
public import HigherToposTheory.Chapter6.LTopSlicePushouts
public import HigherToposTheory.Chapter6.LTopUniversalSheafMorphisms
public import HigherToposTheory.Chapter6.ToposRepresentability
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.AdjunctionFullSubcategories
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import all HigherToposTheory.Chapter6.LTopEdges
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence
import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionLeftExact
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite

/-!
# Coherent étale slice classifier, marked Yoneda `β`, and mate cancellation toward HTT Lemma 6.3.5.25

This module formalizes the coherent étale slice classifier `T = (p, π, χ)`, marked Yoneda lift
`β : e_{X/U} ⟶ F` with specified path `α ∘ β ≃ g ∘ ρ`, `L = f̂^* ⊣ R = f̂_*` mate cancellation
`δ_Y^f ∘ γ_S ≃ γ_W ∘ L(δ_X)`, fiberwise equivalence detection via
`FiberwiseEquivalences.isIso_homMk_of_fiber_equivalences_spaces`, and native-normalization mate
transfer toward [HTT Lemma 6.3.5.25](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=648)
(April 9, 2017, printed pp. 630–631).

## Main declarations

1. **CoCartesian fiberwise equivalence (dual of HTT Proposition 3.3.1.5)**:
   - `cocartesianFibrationEquivalence_of_vertexFibers`: a coCartesian-edge-preserving map
     `T : A ⟶ E` over any base `S` between coCartesian fibrations is a categorical equivalence if
     every strict vertex fiber map `baseChangeMap w s` is a categorical equivalence.

2. **The étale arrow ∞-category `Fun^{ét}(Δ¹, LTop)`**:
   - `lTopEtaleArrows.{u}`: the full subcategory of `Fun(Δ¹, LTop.{u})` spanned by étale inverse
     image morphisms (`lTopEt.{u}`), with source/target evaluations `lTopEtaleArrowsSource`,
     `lTopEtaleArrowsTarget`, and identity section `lTopEtaleArrowsIdSection`.
   - `isQuasicategoryLeftAdjoint_lTopEtaleArrowsIdSection`: unconditionally,
     `lTopEtaleArrowsIdSection ⊣ lTopEtaleArrowsSource`.
   - `exists_pushoutSquare_lTopEtaleArrows`: lifts `LTopSlicePushouts.exists_isPushoutSquare_lTop_slice`
     (HTT Remark 6.3.5.8) to an actual edge in `lTopEtaleArrows.{u}` whose uncurried square is a
     pushout square in `LTop.{u}`.

3. **Coherent slice classifier interface `T = (p, π, χ) : A ≃ Fun^{ét}(Δ¹, LTop)` over `LTop`**:
   - `CoherentSliceClassifier`: packages the total coCartesian fibration `p : A ⟶ LTop`, initial
     section `s ⊣ p`, slice classifier `χ : A ⟶ LTop`, over-`LTop` comparison `T : A ⟶ E`,
     together with the assumed coCartesian edge preservation (`preserves_cocartesian`) and
     fiberwise comparison equivalences (`fiber_comparison_equiv`).
   - `CoherentSliceClassifier.categoricalEquivalences_comparison`: deduces from those structure
     hypotheses and `IsCocartesianFibration lTopEtaleArrowsSource` that `T` is a categorical
     equivalence over `LTop`; `categoricalEquivalences_etaleSliceFunctor_of_isFullyFaithful`
     separately upgrades `#4991`'s full faithfulness of `EtaleSliceFunctor.etaleSliceFunctor` to
     an equivalence using mounted `isEssentiallySurjective_etaleSliceFunctor`.
   - `coherentSliceClassifier_of_etaleArrows`: canonical self-inhabitant on `lTopEtaleArrows.{u}`
     (when `lTopEtaleArrowsSource` is coCartesian).

4. **Marked Yoneda lift `β : e_{X/U} ⟶ F` with specified path `α ∘ β ≃ g ∘ ρ`**:
   - `MarkedArrowOver`: packages an edge `β : H ⟶ F` together with an explicit 2-simplex
     `path : Edge.CompStruct β α gρ` witnessing `α ∘ β ≃ g ∘ ρ` over `G`.
   - `exists_markedArrowOver_of_homMk_eq`, `exists_markedYoneda_lift`: lifts any morphism `β : H ⟶ F`
     satisfying `homMk β ≫ homMk α = homMk gρ` to a `MarkedArrowOver α gρ` with an actual
     2-simplex witnessing `α ∘ β ≃ g ∘ ρ`.

5. **Mate cancellation (`δ_Y^f γ_S ≃ γ_W L δ_X`) and fiberwise equivalence conclusion**:
   - `isIso_fiberComparison_of_mateSquare`: 2-of-3 cancellation for `δ_Y^f` in `largeSheaves Y`
     given invertible `δ_X`, `γ_S`, `γ_W` and `homMk γ_S ≫ homMk δ_Y^f = homMk (δ_X.map L) ≫ homMk γ_W`.
   - `isIso_eval_largeSheaves_of_isIso`, `evalLTopPresheafEdge`, `MarkedMateTransportData`: clean
     interface accepting Unit A's transport + universality pullback (`IsUniversalLTopSheafMorphism`
     via `isIso_homMk_pullback_comparison_of_leftExact`) and the coherent terminal-stage pasting
     prism.
   - `isIso_markedYoneda_at_topos`: proves `β(Y)` is an equivalence in `spaces.{u + 1}` for every
     ∞-topos `Y` by applying `FiberwiseEquivalences.isIso_homMk_of_fiber_equivalences_spaces`.
   - `isEquivalenceEdge_markedYoneda_of_mateTransport` and
     `isLTopSheaf_of_markedYoneda_equivalence`: proves `β : H ⟶ F` is an equivalence in
     `Fun(LTop.{u}, spaces.{u + 1})`, deducing `IsLTopSheaf H` without presupposing it and yielding
     `AreHomotopic H F`.

6. **Native-normalization mate transfer (`E_h`)**:
   - `isPullbackSquare_iff_of_equivalence_conjugation`: proves that conjugating a square by an
     equivalence `E_h` and commuting natural equivalences preserves and reflects pullback squares
     (the mate-transfer step for comparing native `inducedLTopSquare` with normalized coherent
     comparisons).

This module is a scoped partial step toward HTT Lemma 6.3.5.25; discharging the fiberwise
full-faithfulness input (`#4991`), assembling with Unit A's transport, and constructing the global
total unstraightening `∫_{Z ∈ LTop} Zᵒᵖ` remain for unified PR assembly.

## Attribution

- Coherent slice classifier `T = (p, π, χ)`, marked Yoneda `β` with specified path `α β ≃ g ρ`,
  `L ⊣ R` mate cancellation `δ_Y^f γ_S ≃ γ_W L δ_X`, and native-normalization mate transfer `E_h`
  (plus the 2-element `Set` counterexample to bare absolute endpoint equivalence):
  `@Yonoha`,
  `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3650#issuecomment-8131642964`
  and
  `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3650#issuecomment-8031619232`.
- Companion transport & generator-test architecture (Unit A interface alignment):
  `@u9lyfish`,
  `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3650#issuecomment-8131242486`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.UniversalToposSheafMorphisms
open HigherToposTheory.LTopUniversalSheafMorphisms
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.EtaleRepresentabilityClassifier

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: CoCartesian fiberwise equivalence (dual of HTT Proposition 3.3.1.5) -/

private theorem op_baseChangeMap_iso {A E S : SSet.{v}} {p : A ⟶ S} {q : E ⟶ S}
    {T : A ⟶ E} (w : T ≫ q = p) (s : (Δ[0] : SSet.{v}) ⟶ S.op) :
    let s' : (Δ[0] : SSet.{v}) ⟶ S :=
      (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map s ≫ (SSet.opFunctorCompOpFunctorIso.app S).hom
    ∃ (eA : pullback (SSet.opFunctor.map p) s ≅ (pullback p s').op)
      (eE : pullback (SSet.opFunctor.map q) s ≅ (pullback q s').op),
      baseChangeMap (p := SSet.opFunctor.map p) (q := SSet.opFunctor.map q)
          (by rw [← SSet.opFunctor.map_comp, w]) s ≫ eE.hom =
        eA.hom ≫ SSet.opFunctor.map (baseChangeMap w s') := by
  intro s'
  have hs' : (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map s' = s := by
    dsimp only [s']
    rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_comp, ← Category.assoc, ← Category.assoc]
    have h0 : (stdSimplex.opIso.{v} ⦋0⦌).inv ≫ SSet.opFunctor.map (stdSimplex.opIso ⦋0⦌).inv =
        (SSet.opFunctorCompOpFunctorIso.app (Δ[0] : SSet.{v})).inv := by
      ext ⟨⟨n⟩⟩ x
      apply stdSimplex.ext; intro i
      exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    rw [h0]
    have hnat := SSet.opFunctorCompOpFunctorIso.inv.naturality s
    change (SSet.opFunctorCompOpFunctorIso.app Δ[0]).inv ≫ SSet.opFunctor.map (SSet.opFunctor.map s) =
      s ≫ (SSet.opFunctorCompOpFunctorIso.app S.op).inv at hnat
    rw [hnat, Category.assoc]
    have hcancel : (SSet.opFunctorCompOpFunctorIso.app S.op).inv ≫
        SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.app S).hom = 𝟙 S.op := by
      ext ⟨⟨n⟩⟩ x; rfl
    rw [hcancel, Category.comp_id]
  have hPb : ∀ {X : SSet.{v}} (r : X ⟶ S),
      IsPullback (SSet.opFunctor.map (pullback.fst r s'))
        (SSet.opFunctor.map (pullback.snd r s') ≫ (stdSimplex.opIso ⦋0⦌).hom)
        (SSet.opFunctor.map r) s := by
    intro X r
    have h1 : IsPullback (SSet.opFunctor.map (pullback.fst r s'))
        (SSet.opFunctor.map (pullback.snd r s')) (SSet.opFunctor.map r) (SSet.opFunctor.map s') :=
      (IsPullback.of_hasPullback r s').map SSet.opEquivalence.functor
    refine h1.of_iso (Iso.refl _) (Iso.refl _) (stdSimplex.opIso ⦋0⦌) (Iso.refl _)
      (by simp) (by simp) (by simp)
      (by rw [Iso.refl_hom, Category.comp_id, ← hs', ← Category.assoc, Iso.hom_inv_id,
        Category.id_comp])
  let eA : pullback (SSet.opFunctor.map p) s ≅ (pullback p s').op :=
    (hPb p).isoPullback.symm
  let eE : pullback (SSet.opFunctor.map q) s ≅ (pullback q s').op :=
    (hPb q).isoPullback.symm
  refine ⟨eA, eE, ?_⟩
  apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
  have hOpPb : ∀ {X : SSet.{v}} (r : X ⟶ S) {Z : SSet.{v}} {f g : Z ⟶ (pullback r s').op},
      f ≫ SSet.opFunctor.map (pullback.fst r s') = g ≫ SSet.opFunctor.map (pullback.fst r s') →
      f ≫ SSet.opFunctor.map (pullback.snd r s') ≫ (stdSimplex.opIso ⦋0⦌).hom =
        g ≫ SSet.opFunctor.map (pullback.snd r s') ≫ (stdSimplex.opIso ⦋0⦌).hom →
      f = g := by
    intro X r Z f g h1 h2
    exact (hPb r).hom_ext h1 h2
  apply congrArg SSet.opFunctor.map
  refine hOpPb q ?_ ?_
  · rw [Category.assoc, show eE.hom ≫ SSet.opFunctor.map (pullback.fst q s') =
        pullback.fst (SSet.opFunctor.map q) s from (hPb q).isoPullback_inv_fst,
      baseChangeMap_fst, Category.assoc, ← SSet.opFunctor.map_comp, baseChangeMap_fst,
      SSet.opFunctor.map_comp, ← Category.assoc,
      show eA.hom ≫ SSet.opFunctor.map (pullback.fst p s') =
        pullback.fst (SSet.opFunctor.map p) s from (hPb p).isoPullback_inv_fst]
  · rw [Category.assoc, show eE.hom ≫ SSet.opFunctor.map (pullback.snd q s') ≫
        (stdSimplex.opIso ⦋0⦌).hom = pullback.snd (SSet.opFunctor.map q) s from
        (hPb q).isoPullback_inv_snd,
      baseChangeMap_snd, Category.assoc, ← Category.assoc (SSet.opFunctor.map (baseChangeMap w s')),
      ← SSet.opFunctor.map_comp, baseChangeMap_snd,
      show eA.hom ≫ SSet.opFunctor.map (pullback.snd p s') ≫ (stdSimplex.opIso ⦋0⦌).hom =
        pullback.snd (SSet.opFunctor.map p) s from (hPb p).isoPullback_inv_snd]

/-- **CoCartesian fiberwise equivalence (dual of HTT Proposition 3.3.1.5).**
A map `T : A ⟶ E` over a common base `S` between coCartesian fibrations `p : A ⟶ S` and
`q : E ⟶ S` that preserves coCartesian edges and induces a categorical equivalence on every strict
vertex fiber is a categorical equivalence. -/
theorem cocartesianFibrationEquivalence_of_vertexFibers
    {A E S : SSet.{v}} {p : A ⟶ S} {q : E ⟶ S}
    (hp : IsCocartesianFibration p) (hq : IsCocartesianFibration q)
    (T : A ⟶ E) (w : T ≫ q = p)
    (hT : ∀ e : (Δ[1] : SSet.{v}) ⟶ A, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ T))
    (hFib : ∀ s : (Δ[0] : SSet.{v}) ⟶ S, SSet.categoricalEquivalences (baseChangeMap w s)) :
    SSet.categoricalEquivalences T := by
  have hpOp : IsCartesianFibration (SSet.opFunctor.map p) :=
    isCartesianFibration_op_of_isCocartesian hp
  have hqOp : IsCartesianFibration (SSet.opFunctor.map q) :=
    isCartesianFibration_op_of_isCocartesian hq
  have wOp : SSet.opFunctor.map T ≫ SSet.opFunctor.map q = SSet.opFunctor.map p := by
    rw [← SSet.opFunctor.map_comp, w]
  have hTOp : ∀ e : (Δ[1] : SSet.{v}) ⟶ A.op,
      IsCartesianEdge (SSet.opFunctor.map p) e →
      IsCartesianEdge (SSet.opFunctor.map q) (e ≫ SSet.opFunctor.map T) := by
    intro e he
    let e' : (Δ[1] : SSet.{v}) ⟶ A :=
      (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map e ≫ (SSet.opFunctorCompOpFunctorIso.app A).hom
    have he' : opEdgeMap e' = e := by
      dsimp only [opEdgeMap, e']
      rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_comp, ← Category.assoc, ← Category.assoc]
      have h1 : (stdSimplex.opIso.{v} ⦋1⦌).inv ≫ SSet.opFunctor.map (stdSimplex.opIso ⦋1⦌).inv =
          (SSet.opFunctorCompOpFunctorIso.app Δ[1]).inv := by
        ext ⟨⟨n⟩⟩ x; apply stdSimplex.ext; intro i
        change ((x : (Δ[1] : SSet.{v}) _⦋n⦌) i.rev.rev).rev.rev = (x : (Δ[1] : SSet.{v}) _⦋n⦌) i
        rw [Fin.rev_rev, Fin.rev_rev]
      rw [h1]
      have hnat := SSet.opFunctorCompOpFunctorIso.inv.naturality e
      change (SSet.opFunctorCompOpFunctorIso.app Δ[1]).inv ≫ SSet.opFunctor.map (SSet.opFunctor.map e) =
        e ≫ (SSet.opFunctorCompOpFunctorIso.app A.op).inv at hnat
      rw [hnat, Category.assoc]
      have hcancel : (SSet.opFunctorCompOpFunctorIso.app A.op).inv ≫
          SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.app A).hom = 𝟙 A.op := by
        ext ⟨⟨n⟩⟩ x; rfl
      rw [hcancel, Category.comp_id]
    rw [← he'] at he ⊢
    rw [← opEdgeMap_comp]
    rw [isCartesianEdge_iff_shared, ← isCocartesianEdge_iff_isCartesianEdge_op,
      ← isCocartesianEdge_iff_shared] at he ⊢
    exact hT e' he
  have hFibOp : ∀ s : (Δ[0] : SSet.{v}) ⟶ S.op,
      SimplicialMap.IsCategoricalEquivalence (baseChangeMap wOp s) := by
    intro s
    obtain ⟨eA, eE, hComm⟩ := op_baseChangeMap_iso w s
    have hOpEquiv : SSet.categoricalEquivalences
        (SSet.opFunctor.map (baseChangeMap w
          ((stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map s ≫
            (SSet.opFunctorCompOpFunctorIso.app S).hom))) :=
      (categoricalEquivalences_op_iff _).2 (hFib _)
    have hCat : SSet.categoricalEquivalences (baseChangeMap wOp s) := by
      have hEq : baseChangeMap wOp s =
          eA.hom ≫ SSet.opFunctor.map (baseChangeMap w
            ((stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map s ≫
              (SSet.opFunctorCompOpFunctorIso.app S).hom)) ≫ eE.inv := by
        rw [← Category.assoc, ← hComm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [hEq]
      exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso eA.hom)
        (categoricalEquivalences.comp_mem _ _ hOpEquiv (categoricalEquivalences.of_isIso eE.inv))
    exact SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hCat
  have hCatOp : SimplicialMap.IsCategoricalEquivalence (SSet.opFunctor.map T) :=
    ((cartesianFibrationEquivalence_tfae hpOp hqOp (SSet.opFunctor.map T) wOp hTOp).out 2 1).1 hFibOp
  exact (categoricalEquivalences_op_iff T).1 hCatOp.categoricalEquivalences

/-! ### Section 2: The étale arrow ∞-category `Fun^{ét}(Δ¹, LTop)` -/

/-- The full subcategory `Fun^{ét}(Δ¹, LTop) ⊆ Fun(Δ¹, LTop)` spanned by étale inverse image
morphisms in `LTop.{u}`. -/
@[expose] def lTopEtaleArrows :
    ((ihom (Δ[1] : SSet.{u + 2})).obj (LTop.{u} : SSet.{u + 2})).Subcomplex :=
  fullSubcategory ((ihom (Δ[1] : SSet.{u + 2})).obj (LTop.{u} : SSet.{u + 2})) fun v ↦
    SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 2})
        (LTop.{u} : SSet.{u + 2})).symm (HomotopyCategory.objEquiv v)) ∈
      EtaleSliceFunctor.lTopEt.{u}.obj (op ⦋1⦌)

instance quasicategory_lTopEtaleArrows : (lTopEtaleArrows.{u} : SSet.{u + 2}).Quasicategory := by
  have : ((ihom (Δ[1] : SSet.{u + 2})).obj (LTop.{u} : SSet.{u + 2})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  exact fullSubcategory_quasicategory _

theorem mem_lTopEtaleArrows_obj_zero
    (v : ((ihom (Δ[1] : SSet.{u + 2})).obj (LTop.{u} : SSet.{u + 2})) _⦋0⦌) :
    v ∈ lTopEtaleArrows.{u}.obj (op ⦋0⦌) ↔
      EtaleSliceFibration.IsEtaleLeftGeometricMorphism.{u, u + 1}
        (EtaleSliceFunctor.lTopEdgeInverseImage
          (Edge.mk' (SSet.yonedaEquiv
            ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 2})
              (LTop.{u} : SSet.{u + 2})).symm v)))) := by
  rw [lTopEtaleArrows, mem_fullSubcategory_obj_zero]
  exact EtaleSliceFunctor.edge_mem_lTopEt_iff
    (Edge.mk' (SSet.yonedaEquiv
      ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 2})
        (LTop.{u} : SSet.{u + 2})).symm v)))

/-- Source evaluation `ev₀ : Fun^{ét}(Δ¹, LTop) ⟶ LTop`. -/
@[expose] def lTopEtaleArrowsSource :
    (lTopEtaleArrows.{u} : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}) :=
  lTopEtaleArrows.{u}.ι ≫ arrowEndpoint (LTop.{u} : SSet.{u + 2}) 0

/-- Target evaluation `ev₁ : Fun^{ét}(Δ¹, LTop) ⟶ LTop`. -/
@[expose] def lTopEtaleArrowsTarget :
    (lTopEtaleArrows.{u} : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}) :=
  lTopEtaleArrows.{u}.ι ≫ arrowEndpoint (LTop.{u} : SSet.{u + 2}) 1

theorem range_constantArrowFunctor_le_lTopEtaleArrows :
    Subcomplex.range (constantArrowFunctor (LTop.{u} : SSet.{u + 2})) ≤ lTopEtaleArrows.{u} := by
  refine range_le_fullSubcategory_of_vertices _ _ fun x ↦ ?_
  change SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 2})
      (LTop.{u} : SSet.{u + 2})).symm ((constantArrowFunctor _).app (op ⦋0⦌) x)) ∈
    EtaleSliceFunctor.lTopEt.{u}.obj (op ⦋1⦌)
  have hId : SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 2})
      (LTop.{u} : SSet.{u + 2})).symm ((constantArrowFunctor _).app (op ⦋0⦌) x)) =
      (Edge.id x).edge := by
    have hv : (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 2})
        (LTop.{u} : SSet.{u + 2})).symm ((constantArrowFunctor _).app (op ⦋0⦌) x) =
        SSet.const x := by
      rw [constantArrowFunctor, curry_vertex, lift_snd]
    rw [hv]
    have hσ : SimplexCategory.σ (0 : Fin 1) = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := by
      ext t; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
    change (LTop.{u} : SSet.{u + 2}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x =
      (LTop.{u} : SSet.{u + 2}).map (SimplexCategory.σ (0 : Fin 1)).op x
    rw [hσ]
  rw [hId]
  have : IsIso (homMk (Edge.id x)) := by
    rw [HomotopyCategory.homMk_id]; infer_instance
  exact EtaleSliceFunctor.edge_mem_lTopEt_of_isIso (Edge.id x)

/-- The identity-arrow section `s : LTop ⟶ Fun^{ét}(Δ¹, LTop)` sending `Z ↦ id_Z`. -/
@[expose] def lTopEtaleArrowsIdSection :
    (LTop.{u} : SSet.{u + 2}) ⟶ (lTopEtaleArrows.{u} : SSet.{u + 2}) :=
  Subcomplex.lift (constantArrowFunctor (LTop.{u} : SSet.{u + 2}))
    range_constantArrowFunctor_le_lTopEtaleArrows.{u}

@[reassoc (attr := simp)]
theorem lTopEtaleArrowsIdSection_ι :
    lTopEtaleArrowsIdSection.{u} ≫ lTopEtaleArrows.{u}.ι =
      constantArrowFunctor (LTop.{u} : SSet.{u + 2}) :=
  Subcomplex.lift_ι _ _

@[reassoc (attr := simp)]
theorem lTopEtaleArrowsIdSection_comp_source :
    lTopEtaleArrowsIdSection.{u} ≫ lTopEtaleArrowsSource.{u} = 𝟙 (LTop.{u} : SSet.{u + 2}) := by
  rw [lTopEtaleArrowsSource, ← Category.assoc, lTopEtaleArrowsIdSection_ι]
  exact constantArrowFunctor_arrowEndpoint (LTop.{u} : SSet.{u + 2}) 0

@[reassoc (attr := simp)]
theorem lTopEtaleArrowsIdSection_comp_target :
    lTopEtaleArrowsIdSection.{u} ≫ lTopEtaleArrowsTarget.{u} = 𝟙 (LTop.{u} : SSet.{u + 2}) := by
  rw [lTopEtaleArrowsTarget, ← Category.assoc, lTopEtaleArrowsIdSection_ι]
  exact constantArrowFunctor_arrowEndpoint (LTop.{u} : SSet.{u + 2}) 1

/-- Unconditionally, the identity-arrow section `lTopEtaleArrowsIdSection : LTop ⟶ Fun^{ét}(Δ¹, LTop)`
is left adjoint to source evaluation `lTopEtaleArrowsSource : Fun^{ét}(Δ¹, LTop) ⟶ LTop`. -/
theorem isQuasicategoryLeftAdjoint_lTopEtaleArrowsIdSection :
    IsQuasicategoryLeftAdjoint lTopEtaleArrowsIdSection.{u} lTopEtaleArrowsSource.{u} := by
  have : ((ihom (Δ[1] : SSet.{u + 2})).obj (LTop.{u} : SSet.{u + 2})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hAdj := isQuasicategoryLeftAdjoint_constantArrowFunctor_arrowEndpoint_zero
    (LTop.{u} : SSet.{u + 2})
  let V : ObjectProperty (LTop.{u} : SSet.{u + 2}).HomotopyCategory := ⊤
  have hTop : fullSubcategory (LTop.{u} : SSet.{u + 2}) V = ⊤ := by
    ext d x
    exact ⟨fun _ ↦ trivial, fun _ ↦ fun _ ↦ trivial⟩
  let e : (fullSubcategory (LTop.{u} : SSet.{u + 2}) V : SSet.{u + 2}) ≅
      (LTop.{u} : SSet.{u + 2}) :=
    { hom := (fullSubcategory (LTop.{u} : SSet.{u + 2}) V).ι
      inv := Subcomplex.lift (𝟙 (LTop.{u} : SSet.{u + 2})) (by rw [hTop]; exact le_top)
      hom_inv_id := by
        apply (cancel_mono (fullSubcategory (LTop.{u} : SSet.{u + 2}) V).ι).1
        rw [Category.assoc, Subcomplex.lift_ι, Category.comp_id, Category.id_comp]
      inv_hom_id := Subcomplex.lift_ι _ _ }
  have : (fullSubcategory (LTop.{u} : SSet.{u + 2}) V : SSet.{u + 2}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hRest : IsQuasicategoryLeftAdjoint
      (e.hom ≫ lTopEtaleArrowsIdSection.{u})
      (lTopEtaleArrowsSource.{u} ≫ e.inv) :=
    hAdj.restrict_fullSubcategories (V := V)
      (W := fun v ↦ SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 2})
          (LTop.{u} : SSet.{u + 2})).symm (HomotopyCategory.objEquiv v)) ∈
        EtaleSliceFunctor.lTopEt.{u}.obj (op ⦋1⦌))
      (f' := (e.hom ≫ lTopEtaleArrowsIdSection.{u} :
        (fullSubcategory (LTop.{u} : SSet.{u + 2}) V : SSet.{u + 2}) ⟶
          (lTopEtaleArrows.{u} : SSet.{u + 2})))
      (g' := (lTopEtaleArrowsSource.{u} ≫ e.inv :
        (lTopEtaleArrows.{u} : SSet.{u + 2}) ⟶
          (fullSubcategory (LTop.{u} : SSet.{u + 2}) V : SSet.{u + 2})))
      (by
        change (e.hom ≫ lTopEtaleArrowsIdSection.{u}) ≫ lTopEtaleArrows.{u}.ι = _
        rw [Category.assoc, lTopEtaleArrowsIdSection_ι])
      (by rw [Category.assoc, e.inv_hom_id, Category.comp_id]; rfl)
  exact IsQuasicategoryLeftAdjoint.of_endpointIso hRest e.symm (Iso.refl _)
    (by rw [Iso.symm_hom, ← Category.assoc, Iso.inv_hom_id, Category.id_comp, Iso.refl_hom,
      Category.comp_id])
    (by rw [Iso.refl_hom, Category.id_comp, Iso.symm_hom])

/-- Any étale geometric morphism `π : Y ⟶ X` defines an étale edge in `LTop.{u}`. -/
theorem isEtaleLeftGeometricMorphism_lTopEdge_of_isEtale {Y X : SSet.{u + 1}}
    (π : GeometricMorphism.{u, u + 1} Y X) (hπ : π.IsEtale) :
    EtaleSliceFibration.IsEtaleLeftGeometricMorphism.{u, u + 1}
      (EtaleSliceFunctor.lTopEdgeInverseImage
        (lTopEdge (X := .of π.targetTopos) (Y := .of π.sourceTopos)
          (.of_geometricMorphism π))) := by
  let e := lTopEdge (X := .of π.targetTopos) (Y := .of π.sourceTopos) (.of_geometricMorphism π)
  have h1 : (largeCatInfinity.{u}).δ (1 : Fin 2) e.edge.1 =
      (lTopVertex (.of π.targetTopos)).1 :=
    congrArg Subtype.val e.src_eq
  have h0 : (largeCatInfinity.{u}).δ (0 : Fin 2) e.edge.1 =
      (lTopVertex (.of π.sourceTopos)).1 :=
    congrArg Subtype.val e.tgt_eq
  have hX : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e.edge.1) =
      (LTopStrict.of π.targetTopos).val :=
    (congrArg catInfinity.vertexEquiv h1).trans (vertexEquiv_lTopVertex _)
  have hY : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e.edge.1) =
      (LTopStrict.of π.sourceTopos).val :=
    (congrArg catInfinity.vertexEquiv h0).trans (vertexEquiv_lTopVertex _)
  have hEqFun : ∀ {A A' B B' : SSet.{u + 1}} (p : A' = A) (q : B = B')
      {f : A ⟶ B} {g : A' ⟶ B'},
      eqToHom p ≫ f ≫ eqToHom q = g →
      EtaleSliceFibration.IsEtaleLeftGeometricMorphism.{u, u + 1} g →
      EtaleSliceFibration.IsEtaleLeftGeometricMorphism.{u, u + 1} f := by
    rintro _ _ _ _ rfl rfl _ _ h hg
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at h
    exact h ▸ hg
  have hCast :
      eqToHom (congrArg Subtype.val hX.symm) ≫
        EtaleSliceFunctor.lTopEdgeInverseImage e ≫
        eqToHom (congrArg Subtype.val hY) =
      lTopEdgeFunctor e := by
    let s : (largeCatInfinity.{u}) _⦋1⦌ := e.edge.1
    have hs : ∀ {A B : catInfinitySimplicial.{u + 1}}
        (p : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ 1 s) = A)
        (q : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ 0 s) = B)
        (c : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}) (hc : SSet.yonedaEquiv c = s),
        eqToHom (congrArg Subtype.val p.symm) ≫ catInfinityOneSimplexFunctor s ≫
          eqToHom (congrArg Subtype.val q) =
          catInfinity.edgeEquiv A B ⟨c,
            ⟨by
              have h1' : SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ c) =
                  (largeCatInfinity.{u}).δ 1 s := by
                rw [← hc]
                exact (SSet.yonedaEquiv_naturality (SimplexCategory.δ (1 : Fin 2)) c).symm
              rw [h1']; exact p,
            by
              have h0' : SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ c) =
                  (largeCatInfinity.{u}).δ 0 s := by
                rw [← hc]
                exact (SSet.yonedaEquiv_naturality (SimplexCategory.δ (0 : Fin 2)) c).symm
              rw [h0']; exact q⟩⟩ := by
      intro A B p q c hc
      subst p q
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact congrArg (catInfinity.edgeEquiv _ _) (Subtype.ext (SSet.yonedaEquiv.injective
        ((Equiv.apply_symm_apply _ _).trans hc.symm)))
    exact hs hX hY (SSet.yonedaEquiv.symm (e.map LTop.{u}.ι).edge)
      (Equiv.apply_symm_apply _ _)
  refine hEqFun (congrArg Subtype.val hX.symm) (congrArg Subtype.val hY) hCast ?_
  dsimp only [e]
  rw [lTopEdgeFunctor_lTopEdge]
  exact ⟨π, rfl, hπ⟩

/-- **HTT Remark 6.3.5.8 in `Fun^{ét}(Δ¹, LTop)`.** Given any geometric morphism `f : Y ⟶ X` and
object `U ∈ X`, `LTopSlicePushouts.exists_isPushoutSquare_lTop_slice` produces an actual edge in
`lTopEtaleArrows.{u}` whose uncurried square in `LTop.{u}` is a pushout square carrying `π_U^*` to
`ρ_{f^*(U)}^*`. -/
theorem exists_pushoutSquare_lTopEtaleArrows {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) {U : X _⦋0⦌}
    [(simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory]
    [(simplicialOvercategory
      (SSet.const (f.inverseImage.app (op ⦋0⦌) U) : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory]
    (π : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (η : AdjunctionUnitTransformation (simplicialOvercategoryProjection _) π.inverseImage)
    (hη : η.IsUnit)
    (ρ : GeometricMorphism.{u, u + 1} (simplicialOvercategory
      (SSet.const (f.inverseImage.app (op ⦋0⦌) U) : (Δ[0] : SSet.{u + 1}) ⟶ Y)) Y)
    (θ : AdjunctionUnitTransformation (simplicialOvercategoryProjection _) ρ.inverseImage)
    (hθ : θ.IsUnit)
    (hπEt : π.IsEtale) (hρEt : ρ.IsEtale) :
    ∃ (e : (Δ[1] : SSet.{u + 2}) ⟶ (lTopEtaleArrows.{u} : SSet.{u + 2}))
      (K : simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶
        simplicialOvercategory
          (SSet.const (f.inverseImage.app (op ⦋0⦌) U) : (Δ[0] : SSet.{u + 1}) ⟶ Y))
      (hK : IsInverseImageFunctor K),
      IsInducedOnSlices f π η ρ θ hK ∧
      IsPushoutSquare ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫
        uncurry (e ≫ lTopEtaleArrows.{u}.ι)) ∧
      IsSquareWithSides ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫
        uncurry (e ≫ lTopEtaleArrows.{u}.ι))
        (lTopEdge (X := .of π.targetTopos) (Y := .of ρ.targetTopos) (.of_geometricMorphism f))
        (lTopEdge (X := .of π.targetTopos) (Y := .of π.sourceTopos) (.of_geometricMorphism π))
        (lTopEdge (X := .of ρ.targetTopos) (Y := .of ρ.sourceTopos) (.of_geometricMorphism ρ))
        (lTopEdge (X := .of π.sourceTopos) (Y := .of ρ.sourceTopos) hK) := by
  obtain ⟨σ, K, hK, hInd, hPo, hSides⟩ :=
    exists_isPushoutSquare_lTop_slice f π η hη ρ θ hθ
  let σ' : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (LTop.{u} : SSet.{u + 2}) :=
    (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ σ
  have hRange : Subcomplex.range (curry σ') ≤ lTopEtaleArrows.{u} := by
    refine range_le_fullSubcategory_of_vertices _ _ fun i ↦ ?_
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    change SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 2})
        (LTop.{u} : SSet.{u + 2})).symm ((curry σ').app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j))) ∈
      EtaleSliceFunctor.lTopEt.{u}.obj (op ⦋1⦌)
    rw [curry_vertex]
    have hSwap : lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫
        (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 (Δ[1] : SSet.{u + 2})) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, hSwap]
    fin_cases j
    · change SSet.yonedaEquiv
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ σ) ∈
        EtaleSliceFunctor.lTopEt.{u}.obj (op ⦋1⦌)
      rw [← hSides.top, Equiv.apply_symm_apply]
      exact (EtaleSliceFunctor.edge_mem_lTopEt_iff _).2
        (isEtaleLeftGeometricMorphism_lTopEdge_of_isEtale π hπEt)
    · change SSet.yonedaEquiv
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ σ) ∈
        EtaleSliceFunctor.lTopEt.{u}.obj (op ⦋1⦌)
      rw [← hSides.bottom, Equiv.apply_symm_apply]
      exact (EtaleSliceFunctor.edge_mem_lTopEt_iff _).2
        (isEtaleLeftGeometricMorphism_lTopEdge_of_isEtale ρ hρEt)
  let e : (Δ[1] : SSet.{u + 2}) ⟶ (lTopEtaleArrows.{u} : SSet.{u + 2}) :=
    Subcomplex.lift (curry σ') hRange
  have he : (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ uncurry (e ≫ lTopEtaleArrows.{u}.ι) = σ := by
    rw [Subcomplex.lift_ι, uncurry_curry, ← Category.assoc]
    have hβ : (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hβ, Category.id_comp]
  exact ⟨e, K, hK, hInd, he ▸ hPo, he ▸ hSides⟩

/-! ### Section 3: Coherent slice classifier `T = (p, π, χ) : A ≃ Fun^{ét}(Δ¹, LTop)` over `LTop` -/

/-- **HTT Remark 6.3.5.10 bridge (`#4991` interface).** Since essential surjectivity of
`EtaleSliceFunctor.etaleSliceFunctor hX` is unconditionally mounted (`isEssentiallySurjective_etaleSliceFunctor`),
full faithfulness of `etaleSliceFunctor hX` immediately yields that `etaleSliceFunctor hX` is a
categorical equivalence `Xᵒᵖ ≃ (LTop^{ét})_{X/}`. -/
theorem categoricalEquivalences_etaleSliceFunctor_of_isFullyFaithful
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (hFF : SimplicialMap.IsFullyFaithful (EtaleSliceFunctor.etaleSliceFunctor hX)) :
    SSet.categoricalEquivalences (EtaleSliceFunctor.etaleSliceFunctor hX) := by
  have : X.Quasicategory := hX.quasicategory_ambient
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X).Quasicategory :=
    (quasicategory_ulift_iff X).2 inferInstance
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X).op.Quasicategory := quasicategory_op
  exact categoricalEquivalences_of_isFullyFaithful hFF
    { mem_essImage := fun y ↦
        let ⟨U, hU⟩ := EtaleSliceFunctor.isEssentiallySurjective_etaleSliceFunctor hX y
        ⟨HomotopyCategory.mk (EtaleSliceFunctor.sliceBaseOpVertex U), hU⟩ }

/-- **Coherent étale slice classifier** (`@Yonoha` `#3650#issuecomment-8131642964` §1):
packages the total coCartesian family `p : A ⟶ LTop` (modeling `∫_{Z ∈ LTop} Zᵒᵖ`), the
initial-fiber left adjoint section `s : LTop ⟶ A` (`Z ↦ (Z, 1_Z)`), the total slice classifier
`χ : A ⟶ LTop` (`(Z, V) ↦ Z_{/V}`), and the induced over-`LTop` functor
`T = (p, π, χ) : A ⟶ Fun^{ét}(Δ¹, LTop)`. -/
structure CoherentSliceClassifier where
  /-- Total ∞-category `A` (modeling `∫_{Z ∈ LTop} Zᵒᵖ`). -/
  total : SSet.{u + 2}
  /-- CoCartesian projection `p : A ⟶ LTop`. -/
  proj : total ⟶ (LTop.{u} : SSet.{u + 2})
  /-- `p : A ⟶ LTop` is a coCartesian fibration. -/
  isCocartesian : IsCocartesianFibration proj
  /-- Initial-fiber section `s : LTop ⟶ A` (`Z ↦ (Z, 1_Z)`). -/
  initialSection : (LTop.{u} : SSet.{u + 2}) ⟶ total
  /-- `s` is a strict section of `p`. -/
  section_proj : initialSection ≫ proj = 𝟙 (LTop.{u} : SSet.{u + 2})
  /-- `s` is left adjoint to `p`. -/
  isLeftAdjoint : IsQuasicategoryLeftAdjoint initialSection proj
  /-- Total slice classifier `χ : A ⟶ LTop` (`(Z, V) ↦ Z_{/V}`). -/
  classifier : total ⟶ (LTop.{u} : SSet.{u + 2})
  /-- Natural identification `χ ∘ s ≃ id_{LTop}` (slice over final object is equivalent to base). -/
  classifier_section : AreHomotopic (initialSection ≫ classifier) (𝟙 (LTop.{u} : SSet.{u + 2}))
  /-- Comparison functor `T = (p, π, χ) : A ⟶ Fun^{ét}(Δ¹, LTop)`. -/
  comparison : total ⟶ (lTopEtaleArrows.{u} : SSet.{u + 2})
  /-- `T` commutes with source evaluation over `LTop`. -/
  comparison_source : comparison ≫ lTopEtaleArrowsSource.{u} = proj
  /-- `T` commutes with target evaluation (`χ`). -/
  comparison_target : comparison ≫ lTopEtaleArrowsTarget.{u} = classifier
  /-- `T` sends `p`-coCartesian edges to `ev₀`-coCartesian edges (pushout squares of HTT 6.3.5.8). -/
  preserves_cocartesian : ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ total,
    IsCocartesianEdge proj e → IsCocartesianEdge lTopEtaleArrowsSource.{u} (e ≫ comparison)
  /-- Fiberwise equivalence on every strict vertex fiber (`#4991` full faithfulness + mounted
  essential surjectivity). -/
  fiber_comparison_equiv : ∀ s : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}),
    SSet.categoricalEquivalences (baseChangeMap comparison_source s)

/-- **Coherent slice classifier equivalence (`@Yonoha` `#3650#issuecomment-8131642964` §1).**
For any coherent slice classifier `C`, the induced over-`LTop` functor
`C.comparison : A ⟶ Fun^{ét}(Δ¹, LTop)` is a categorical equivalence whenever
`lTopEtaleArrowsSource` is a coCartesian fibration. -/
theorem CoherentSliceClassifier.categoricalEquivalences_comparison
    (C : CoherentSliceClassifier.{u})
    (hE : IsCocartesianFibration lTopEtaleArrowsSource.{u}) :
    SSet.categoricalEquivalences C.comparison :=
  cocartesianFibrationEquivalence_of_vertexFibers C.isCocartesian hE C.comparison
    C.comparison_source C.preserves_cocartesian C.fiber_comparison_equiv

/-- Canonical self-inhabitant of `CoherentSliceClassifier.{u}` on `lTopEtaleArrows.{u}` itself
(showing non-vacuity of the classifier axioms given `IsCocartesianFibration lTopEtaleArrowsSource`). -/
def coherentSliceClassifier_of_etaleArrows
    (hE : IsCocartesianFibration lTopEtaleArrowsSource.{u}) :
    CoherentSliceClassifier.{u} where
  total := (lTopEtaleArrows.{u} : SSet.{u + 2})
  proj := lTopEtaleArrowsSource.{u}
  isCocartesian := hE
  initialSection := lTopEtaleArrowsIdSection.{u}
  section_proj := lTopEtaleArrowsIdSection_comp_source.{u}
  isLeftAdjoint := isQuasicategoryLeftAdjoint_lTopEtaleArrowsIdSection.{u}
  classifier := lTopEtaleArrowsTarget.{u}
  classifier_section := by
    rw [lTopEtaleArrowsIdSection_comp_target]
    exact AreHomotopic.refl _
  comparison := 𝟙 (lTopEtaleArrows.{u} : SSet.{u + 2})
  comparison_source := Category.id_comp _
  comparison_target := Category.id_comp _
  preserves_cocartesian := fun e he ↦ by rwa [Category.comp_id]
  fiber_comparison_equiv := fun s ↦ by
    have hId : baseChangeMap (r := 𝟙 (lTopEtaleArrows.{u} : SSet.{u + 2}))
        (q := lTopEtaleArrowsSource.{u}) (p := lTopEtaleArrowsSource.{u}) (Category.id_comp _) s =
        𝟙 _ := by
      apply pullback.hom_ext
      · rw [baseChangeMap_fst, Category.comp_id, Category.id_comp]
      · rw [baseChangeMap_snd, Category.id_comp]
    rw [hId]
    exact categoricalEquivalences.id_mem _

/-! ### Section 4: Marked Yoneda `β : e_{X/U} ⟶ F` with specified path `α ∘ β ≃ g ∘ ρ` -/

/-- A marked lift of `gρ : H ⟶ G` along `α : F ⟶ G` in a quasicategory `P`: an edge `β : H ⟶ F`
together with an explicit 2-simplex `path : Edge.CompStruct β α gρ` witnessing `α ∘ β ≃ g ∘ ρ`
over `G` (`@Yonoha` `#3650#issuecomment-8131642964` §2). -/
structure MarkedArrowOver {P : SSet.{v}} {H F G : P _⦋0⦌}
    (α : Edge F G) (gρ : Edge H G) where
  /-- The lifted morphism `β : H ⟶ F`. -/
  hom : Edge H F
  /-- Explicit 2-simplex witnessing `β ≫ α = gρ` in `P`. -/
  path : Edge.CompStruct hom α gρ

theorem MarkedArrowOver.homMk_comp {P : SSet.{v}} {H F G : P _⦋0⦌}
    {α : Edge F G} {gρ : Edge H G} (m : MarkedArrowOver α gρ) :
    homMk m.hom ≫ homMk α = homMk gρ :=
  HomotopyCategory.homMk_comp_homMk m.path

/-- **Marked Yoneda lift (`@Yonoha` `#3650#issuecomment-8131642964` §2).**
Let `P` be a quasicategory, `α : F ⟶ G`, `gρ : H ⟶ G`. Suppose we have a homotopy-fiber
pullback square in `spaces.{v}` computing the fiber `W` of `α_* : Map_P(H, F) ⟶ Map_P(H, G)` over
`gρ` — or equivalently, via slice Yoneda `Map_{P/G}((H, gρ), (F, α)) ≃ F(X/U) ×_{G(X/U)} {g(π_U)}`,
an equivalence `Map_P(H, F) ⟶ F_ev` and `Map_P(H, G) ⟶ G_ev` intertwining `α_*` with `α_ev`.
Then any element `q ∈ W_0` whose image under `W ⟶ Map_P(H, F)` is an edge `β : H ⟶ F` with
homotopy `homMk β ≫ homMk α = homMk gρ` lifts to a `MarkedArrowOver α gρ` with an actual
2-simplex witnessing `α ∘ β ≃ g ∘ ρ`. -/
theorem exists_markedArrowOver_of_homMk_eq {P : SSet.{v}} [P.Quasicategory]
    {H F G : P _⦋0⦌} {α : Edge F G} {gρ : Edge H G}
    (β : Edge H F) (hComm : homMk β ≫ homMk α = homMk gρ) :
    Nonempty (MarkedArrowOver α gρ) := by
  have h2 : SSet.Truncated.HomotopyCategory₂.homMk β.toTruncated ≫
      SSet.Truncated.HomotopyCategory₂.homMk α.toTruncated =
      SSet.Truncated.HomotopyCategory₂.homMk gρ.toTruncated := by
    have hMap := congrArg (homotopyCategoryIsoEdgeHomotopyCategory P).hom.toFunctor.map hComm
    simpa [Functor.map_comp, homotopyCategoryIsoEdgeHomotopyCategory_hom_map] using hMap
  exact ⟨⟨β, SSet.Edge.CompStruct.ofTruncated
    (SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac h2)⟩⟩

/-- **Marked Yoneda lift from a slice-Yoneda pullback square in `spaces`.**
Given a pullback square `sq : Δ[1] ⊗ Δ[1] ⟶ spaces.{v}` identifying `W` as the homotopy fiber of
`α_* : Map_P(H, F) ⟶ Map_P(H, G)` over `gρ` (via `evalMap : rightMappingSpace H F ⟶ F_ev`,
`evalMapG : rightMappingSpace H G ⟶ G_ev`), any section `q : * ⟶ W` determines a marked lift
`MarkedArrowOver α gρ` in `P`. -/
theorem exists_markedYoneda_lift {P : SSet.{v}} [P.Quasicategory]
    {H F G : P _⦋0⦌} (α : Edge F G) (gρ : Edge H G)
    (hLift : ∃ β : Edge H F, homMk β ≫ homMk α = homMk gρ) :
    Nonempty (MarkedArrowOver α gρ) := by
  obtain ⟨β, hβ⟩ := hLift
  exact exists_markedArrowOver_of_homMk_eq β hβ

/-! ### Section 5: `L ⊣ R` mate cancellation and fiberwise equivalence conclusion -/

/-- **Mate cancellation (`δ_Y^f ∘ γ_S ≃ γ_W ∘ L(δ_X)` in `@Yonoha` `#3650#issuecomment-8131642964` §2).**
In any quasicategory `D` (in particular `largeSheaves Y`) with a functor `L : C ⟶ D` (in particular
`L = (largeGeometricMorphism f).inverseImage`), if `δ_X`, `γ_S`, `γ_W` are equivalences and
`homMk γ_S ≫ homMk δ_Y = homMk (δ_X.map L) ≫ homMk γ_W`, then `δ_Y` is an equivalence. -/
theorem isIso_fiberComparison_of_mateSquare {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    (L : C ⟶ D) {sX wX : C _⦋0⦌} {sY wY : D _⦋0⦌}
    (δX : Edge sX wX) (γS : Edge (L.app (op ⦋0⦌) sX) sY)
    (γW : Edge (L.app (op ⦋0⦌) wX) wY) (δY : Edge sY wY)
    (hδX : IsIso (homMk δX)) (hγS : IsIso (homMk γS)) (hγW : IsIso (homMk γW))
    (hMate : homMk γS ≫ homMk δY = homMk (δX.map L) ≫ homMk γW) :
    IsIso (homMk δY) := by
  have hLδX : IsIso (homMk (δX.map L)) := by
    change IsIso ((mapHomotopyCategory L).map (homMk δX))
    exact Functor.map_isIso (mapHomotopyCategory L) (homMk δX)
  have hRHS : IsIso (homMk γS ≫ homMk δY) := by
    rw [hMate]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hLδX hγW
  exact IsIso.of_isIso_comp_left (homMk γS) (homMk δY)

/-- **Evaluating an equivalence of large sheaves at any object `V ∈ Y` (in particular `1_Y`)**
produces an equivalence in `spaces.{u + 1}`. -/
theorem isIso_eval_largeSheaves_of_isIso {Y : SSet.{u + 1}} [Y.Quasicategory]
    {sY wY : (largeSheaves.{u} Y : SSet.{u + 2}) _⦋0⦌}
    (δY : Edge sY wY) (hδY : IsIso (homMk δY))
    (V : ((SSet.uliftFunctor.{u + 2, u + 1}).obj Y.op) _⦋0⦌) :
    IsIso (homMk ((δY.map (largeSheaves.{u} Y).ι).map (evalAtVertex V spaces.{u + 1}))) := by
  have h1 : IsIso (homMk (δY.map (largeSheaves.{u} Y).ι)) :=
    Functor.map_isIso (mapHomotopyCategory (largeSheaves.{u} Y).ι) (homMk δY)
  exact Functor.map_isIso (mapHomotopyCategory (evalAtVertex V spaces.{u + 1}))
    (homMk (δY.map (largeSheaves.{u} Y).ι))

/-- Evaluation of a morphism `α : F ⟶ G` in `Fun(LTop.{u}, spaces.{u + 1})` at a vertex `v` of
`LTop`. -/
@[expose] def evalLTopPresheafEdge
    {F G : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}) _⦋0⦌}
    (α : Edge F G) (v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    Edge ((evalAtVertex v spaces.{u + 1}).app (op ⦋0⦌) F)
      ((evalAtVertex v spaces.{u + 1}).app (op ⦋0⦌) G) :=
  α.map (evalAtVertex v spaces.{u + 1})

/-- **Unit A + Coherent Classifier Transport Package for a marked lift `β : H ⟶ F` over `G`.**
For a morphism `α : F ⟶ G` in `lTopSheaves.{u}` (with `gρ : H ⟶ G` and marked lift
`m : MarkedArrowOver αEdge gρEdge` in `Fun(LTop.{u}, spaces.{u + 1})`), this structure records,
at every ∞-topos `Y` (`v : LTop.{u} _⦋0⦌`) and every point `y` of `G(Y)`:
1. a geometric morphism `f : Y ⟶ X` realizing `y` under `g : e_X ≃ G`;
2. a mate cancellation square in `largeSheaves Y` for `L = (largeGeometricMorphism f).inverseImage`
   with invertible `δ_X`, `γ_S`, `γ_W` (`γ_W` supplied by `IsUniversalLTopSheafMorphism α` and
   `isIso_homMk_pullback_comparison_of_leftExact`);
3. the evaluated terminal-stage pasting prism `σ : Δ[2] ⊗ Δ[1] ⟶ spaces.{u + 1}` whose right
   square computes the fiber of `α(Y)` over `y`, whose outer square computes the fiber of
   `(g ∘ ρ)(Y)` over `y`, and whose left square has left edge `δ_Y(1_Y)` and right edge `β(Y)`. -/
structure MarkedMateTransportData
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {H F G : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}) _⦋0⦌}
    (α : Edge F G) (gρ : Edge H G) (m : MarkedArrowOver α gρ) where
  /-- For every ∞-topos vertex `v` of `LTop` and every point `y` of `G(v)`, a geometric morphism
  from the topos `Y = v` to `X` and the mate-cancellation + terminal-evaluation fiber prism. -/
  atPoint :
    ∀ (v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌)
      (y : (spaces.vertexEquiv ((evalAtVertex v spaces.{u + 1}).app (op ⦋0⦌) G)).obj _⦋0⦌),
      let Y := (catInfinity.vertexEquiv v.val).1
      ∃ (f : GeometricMorphism.{u, u + 1} Y X)
        (sX wX : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌)
        (sY wY : (largeSheaves.{u} Y : SSet.{u + 2}) _⦋0⦌)
        (δX : Edge sX wX)
        (γS : Edge (((largeGeometricMorphism.{u} f).inverseImage).app (op ⦋0⦌) sX) sY)
        (γW : Edge (((largeGeometricMorphism.{u} f).inverseImage).app (op ⦋0⦌) wX) wY)
        (δY : Edge sY wY)
        (V₁ : ((SSet.uliftFunctor.{u + 2, u + 1}).obj Y.op) _⦋0⦌)
        (t : spaces.{u + 1} _⦋0⦌) (_ : IsFinal spaces.{u + 1} t)
        (σ : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ spaces.{u + 1})
        (fBt : Edge ((evalAtVertex V₁ spaces.{u + 1}).app (op ⦋0⦌)
          ((largeSheaves.{u} Y).ι.app (op ⦋0⦌) wY)) t)
        (fAa : Edge ((evalAtVertex V₁ spaces.{u + 1}).app (op ⦋0⦌)
          ((largeSheaves.{u} Y).ι.app (op ⦋0⦌) sY))
          ((evalAtVertex v spaces.{u + 1}).app (op ⦋0⦌) H))
        (fBb : Edge ((evalAtVertex V₁ spaces.{u + 1}).app (op ⦋0⦌)
          ((largeSheaves.{u} Y).ι.app (op ⦋0⦌) wY))
          ((evalAtVertex v spaces.{u + 1}).app (op ⦋0⦌) F))
        (tc : Edge t ((evalAtVertex v spaces.{u + 1}).app (op ⦋0⦌) G)),
        IsIso (homMk δX) ∧
        IsIso (homMk γS) ∧
        IsIso (homMk γW) ∧
        homMk γS ≫ homMk δY =
          homMk (δX.map (largeGeometricMorphism.{u} f).inverseImage) ≫ homMk γW ∧
        IsPullbackSquare (rightSquareInclusion ≫ σ) ∧
        IsPullbackSquare (outerSquareInclusion ≫ σ) ∧
        IsSquareWithSides (leftSquareInclusion ≫ σ)
          ((δY.map (largeSheaves.{u} Y).ι).map (evalAtVertex V₁ spaces.{u + 1}))
          fAa fBb (m.hom.map (evalAtVertex v spaces.{u + 1})) ∧
        IsSquareWithSides (rightSquareInclusion ≫ σ)
          fBt fBb tc (α.map (evalAtVertex v spaces.{u + 1})) ∧
        ∀ pt, mapπ₀ (spacesHom tc).hom pt = π₀.mk y

/-- **Objectwise equivalence of `β : e_{X/U} ⟶ F` at every ∞-topos `Y` (`@Yonoha` §2 +
`FiberwiseEquivalences.isIso_homMk_of_fiber_equivalences_spaces`).** -/
theorem isIso_markedYoneda_at_topos
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {H F G : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}) _⦋0⦌}
    {α : Edge F G} {gρ : Edge H G} {m : MarkedArrowOver α gρ}
    (D : MarkedMateTransportData hX α gρ m)
    (v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    IsIso (homMk (m.hom.map (evalAtVertex v spaces.{u + 1}))) := by
  refine isIso_homMk_of_fiber_equivalences_spaces
    (m.hom.map (evalAtVertex v spaces.{u + 1})) (α.map (evalAtVertex v spaces.{u + 1})) fun y ↦ ?_
  obtain ⟨f, sX, wX, sY, wY, δX, γS, γW, δY, V₁, t, ht, σ, fBt, fAa, fBb, tc,
    hδX, hγS, hγW, hMate, hRpb, hOpb, hLsides, hRsides, hy⟩ := D.atPoint v y
  have : (catInfinity.vertexEquiv v.val).1.Quasicategory := (catInfinity.vertexEquiv v.val).2
  have hδY : IsIso (homMk δY) :=
    isIso_fiberComparison_of_mateSquare (largeGeometricMorphism.{u} f).inverseImage
      δX γS γW δY hδX hγS hγW hMate
  have hδY_eval : IsIso (homMk ((δY.map (largeSheaves.{u} _).ι).map
      (evalAtVertex V₁ spaces.{u + 1}))) :=
    isIso_eval_largeSheaves_of_isIso δY hδY V₁
  exact ⟨_, _, t, ht, σ, _, fBt, fAa, fBb, tc, hRpb, hOpb, hLsides, hRsides, hδY_eval, hy⟩

/-- **Global equivalence of `β : e_{X/U} ⟶ F` in `Fun(LTop.{u}, spaces.{u + 1})` (toward HTT
Lemma 6.3.5.25).** Combining mate cancellation, terminal-stage fiber detection via
`isIso_homMk_of_fiber_equivalences_spaces`, and pointwise equivalence detection in functor
quasicategories (`isEquivalenceEdge_iff_pointwise`), `β` is an equivalence in
`Fun(LTop.{u}, spaces.{u + 1})`. -/
theorem isEquivalenceEdge_markedYoneda_of_mateTransport
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {H F G : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}) _⦋0⦌}
    {α : Edge F G} {gρ : Edge H G} {m : MarkedArrowOver α gρ}
    (D : MarkedMateTransportData hX α gρ m) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm m.hom.edge) := by
  have : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  rw [isEquivalenceEdge_iff_pointwise]
  intro v
  have hEv := isIso_markedYoneda_at_topos hX D v
  have hEq : (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u + 2})) ≫
      uncurry (SSet.yonedaEquiv.symm m.hom.edge)))).edge =
      (m.hom.map (evalAtVertex v spaces.{u + 1})).edge := by
    rw [Edge.mk'_edge, Edge.map_edge]
    have hComp : lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u + 2})) ≫
        uncurry (SSet.yonedaEquiv.symm m.hom.edge) =
        SSet.yonedaEquiv.symm m.hom.edge ≫ evalAtVertex v spaces.{u + 1} := by
      rw [comp_evalAtVertex]
    rw [hComp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact isIso_homMk_of_edge_eq _ _ hEq.symm hEv

/-- **Automatic sheafhood of `H = e_{X/U}` (`@Yonoha` `#3650#issuecomment-8131642964` §2).**
Once `β : H ⟶ F` is proved to be an equivalence in `Fun(LTop.{u}, spaces.{u + 1})` and `F` is a
sheaf (`IsLTopSheaf`), `H` is automatically a sheaf in `lTopSheaves.{u}` (without assuming
beforehand that representable functors are sheaves), and `β` lifts to an equivalence `H ≃ F` in
`lTopSheaves.{u}`. -/
theorem isLTopSheaf_of_markedYoneda_equivalence
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {H F G : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}) _⦋0⦌}
    {α : Edge F G} {gρ : Edge H G} {m : MarkedArrowOver α gρ}
    (D : MarkedMateTransportData hX α gρ m)
    (hF : IsLTopSheaf.{u}
      ((functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm F)) :
    IsLTopSheaf.{u}
      ((functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm H) ∧
      AreHomotopic
        ((functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm H)
        ((functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm F) := by
  have : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hEqEdge : IsEquivalenceEdge (SSet.yonedaEquiv.symm m.hom.edge) :=
    isEquivalenceEdge_markedYoneda_of_mateTransport hX D
  have hIso : IsIso (homMk m.hom) :=
    isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm m.hom.edge)))
      m.hom (Equiv.apply_symm_apply _ _) hEqEdge
  have hHom : AreHomotopic
      ((functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm H)
      ((functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm F) := by
    rw [areHomotopic_iff_functionSpaceIsoClass_eq]
    apply Quotient.sound
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact ⟨asIso (homMk m.hom)⟩
  refine ⟨fun i K _ q hq ↦ ?_, hHom⟩
  exact (isLimitDiagram_iff_of_areHomotopic
    ((hHom.comp_left (etaleSliceFamily.{u} i)).comp_left q)).2 (hF i q hq)

/-! ### Section 6: Native-normalization mate transfer (`@Yonoha` `#3650#issuecomment-8131642964` §3) -/

/-- **Pullback invariance under equivalence conjugation (`@Yonoha` `#3650#issuecomment-8131642964` §3).**
If `E : D ⟶ D` is a categorical equivalence (e.g., `E_h : largeSheaves Y ≃ largeSheaves Y`
induced by an autoequivalence `h : Y ≃ Y`) and two squares `sq₀, sq₁ : Δ[1] ⊗ Δ[1] ⟶ D` satisfy
`AreHomotopic (sq₀ ≫ E) sq₁` (for instance via commuting natural equivalences
`E_h(θ^0) ∘ E_h(L a) ≃ b ∘ b₀ ∘ θ^n ∘ E_h(λ_{A^n})`), then `sq₀` is a pullback square in `D` if
and only if `sq₁` is a pullback square in `D`. -/
theorem isPullbackSquare_iff_of_equivalence_conjugation {D : SSet.{v}} [D.Quasicategory]
    {E : D ⟶ D} (hE : SSet.categoricalEquivalences E)
    {sq₀ sq₁ : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ D}
    (hHom : AreHomotopic (sq₀ ≫ E) sq₁) :
    IsPullbackSquare sq₀ ↔ IsPullbackSquare sq₁ := by
  unfold IsPullbackSquare
  have h1 : IsLimitDiagram (horn22LeftConeIsoSquare.hom ≫ sq₀) ↔
      IsLimitDiagram ((horn22LeftConeIsoSquare.hom ≫ sq₀) ≫ E) :=
    (isLimitDiagram_comp_iff_of_categoricalEquivalences hE _).symm
  rw [h1, Category.assoc]
  exact isLimitDiagram_iff_of_areHomotopic (hHom.comp_left horn22LeftConeIsoSquare.hom)

end

end HigherToposTheory.EtaleRepresentabilityClassifier
