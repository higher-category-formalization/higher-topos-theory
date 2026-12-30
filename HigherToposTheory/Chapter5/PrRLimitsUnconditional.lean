module

public import HigherToposTheory.Chapter5.AmbientAccessibleSections
public import HigherToposTheory.Chapter5.PresentableAdjointFunctor
public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers
import all HigherToposTheory.Chapter5.PresentableSubcategories
import all HigherToposTheory.Chapter5.PresentableRightLimitSections
import all HigherToposTheory.Chapter5.PresentableSectionLocalization
import all HigherToposTheory.Chapter5.PresentableFibrationClassifiers
import HigherToposTheory.Chapter3.CartesianEquivalenceCharacterization
import HigherToposTheory.Chapter3.CartesianEquivalenceClosure
import HigherToposTheory.Chapter6.CartesianConeTransport

/-!
# HTT Proposition 5.5.3.3(1) at the universe of `Pr^R`, and HTT Theorem 5.5.3.18

[HTT Proposition 5.5.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=485) (April 9,
2017, printed p. 467), part (1):

> Let `p : X → S` be a Cartesian fibration of simplicial sets classified by a map
> `χ : S → (Ĉat∞)ᵒᵖ`. Then `p` is a presentable fibration if and only if `χ` factors through
> `(Pr^R)ᵒᵖ`.

[HTT Theorem 5.5.3.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=490) (printed
p. 472):

> The ∞-category `Pr^R` admits small limits, and the inclusion functor `Pr^R ⊆ Ĉat∞` preserves
> small limits.

`PresentableRightLimits` proves Theorem 5.5.3.18 from two hypotheses, Proposition 5.5.3.3(1)
(`PresentableFibrationClassification`, for simplicial sets in `SSet.{u + 2}` and classifying maps
to `largeCatInfinity.{u}ᵒᵖ`) and Proposition 5.5.3.17, and `AmbientAccessibleSections` proves
the second. This module proves the first, `presentableFibrationClassification`, so Theorem
5.5.3.18 holds outright.

The proof is the printed one. A Cartesian fibration `p` is presentable exactly when its fibers
are presentable and every functor associated to an edge of `S` has a left adjoint. By HTT
Corollary 5.5.2.9(2) (`exists_leftAdjoint_iff_accessible_and_preservesSmallLimits_inAmbient`, in
the universe `SSet.{u + 2}`) the latter says that these functors are accessible and preserve small
limits. The functor associated to an edge `a` of `S` is equivalent to the functor `χ(a)`: both are
compared with the evaluation of Cartesian sections of `p` over `a`, and `χ(a)` with the functor
associated to the universal Cartesian fibration. Finally `Pr^R` is determined by its edges.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open scoped Simplicial

universe u

namespace HigherToposTheory

open CartesianSections

noncomputable section

namespace PrRClassification

/-! ### Edges of the classifying map -/

/-- The opposite of an edge. -/
abbrev opEdge {T : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ T) : (Δ[1] : SSet.{u}) ⟶ T.op :=
  (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map e

/-- The map `Sᵒᵖ ⟶ C` obtained from `χ : S ⟶ Cᵒᵖ`. -/
abbrev transpose {S C : SSet.{u}} (χ : S ⟶ C.op) : S.op ⟶ C :=
  opFunctor.map χ ≫ opFunctorCompOpFunctorIso.hom.app C

theorem opEdge_opEdge {T : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ T) :
    opEdge (opEdge e) = e ≫ opFunctorCompOpFunctorIso.inv.app T :=
  oppositeEdge_oppositeEdge e

private theorem inv_app_op_comp_map_hom_app (C : SSet.{u}) :
    opFunctorCompOpFunctorIso.inv.app C.op ≫ opFunctor.map (opFunctorCompOpFunctorIso.hom.app C) =
      𝟙 _ := by
  ext n x
  rfl

/-- The value of `χ : S ⟶ Cᵒᵖ` on an edge `a` of `S` is the opposite of the value of its transpose
on the opposite edge. -/
theorem comp_eq_opEdge {S C : SSet.{u}} (χ : S ⟶ C.op) (a : (Δ[1] : SSet.{u}) ⟶ S) :
    a ≫ χ = (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (opEdge a ≫ transpose χ) := by
  have h : opEdge a ≫ transpose χ = opEdge (a ≫ χ) ≫ opFunctorCompOpFunctorIso.hom.app C := by
    simp only [opEdge, transpose, Functor.map_comp, Category.assoc]
  rw [h, Functor.map_comp, ← Category.assoc]
  change a ≫ χ = opEdge (opEdge (a ≫ χ)) ≫ _
  rw [opEdge_opEdge, Category.assoc, inv_app_op_comp_map_hom_app]
  rfl

theorem opEdge_surjective {T : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ T.op) :
    ∃ a : (Δ[1] : SSet.{u}) ⟶ T, opEdge a = e := by
  refine ⟨opEdge e ≫ opFunctorCompOpFunctorIso.hom.app T, ?_⟩
  rw [opEdge, Functor.map_comp, ← Category.assoc]
  change opEdge (opEdge e) ≫ _ = _
  rw [opEdge_opEdge, Category.assoc, inv_app_op_comp_map_hom_app]
  rfl

private theorem exists_lift_iff_range_le {X Y : SSet.{u}} (A : Y.Subcomplex) (χ : X ⟶ Y) :
    (∃ χ₀ : X ⟶ (A : SSet.{u}), χ₀ ≫ A.ι = χ) ↔ Subcomplex.range χ ≤ A := by
  constructor
  · rintro ⟨χ₀, rfl⟩ n _ ⟨x, rfl⟩
    exact (χ₀.app n x).2
  · intro h
    exact ⟨Subcomplex.lift χ h, Subcomplex.lift_ι _ _⟩

private theorem range_transpose_le_iff {S C : SSet.{u}} (A : C.Subcomplex) (χ : S ⟶ C.op) :
    Subcomplex.range (transpose χ) ≤ A ↔ Subcomplex.range χ ≤ A.op := by
  constructor
  · intro h n y hy
    obtain ⟨x, rfl⟩ := hy
    exact h n ⟨x, rfl⟩
  · intro h n y hy
    obtain ⟨x, rfl⟩ := hy
    exact h n ⟨x, rfl⟩

private theorem range_comp_le' {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Subcomplex.range (f ≫ g) ≤ Subcomplex.range g := by
  rintro _ _ ⟨x, rfl⟩
  exact ⟨f.app _ x, rfl⟩

/-- A map `χ : S ⟶ (Ĉat∞)ᵒᵖ` factors through `(Pr^R)ᵒᵖ` if and only if the transpose of `χ` sends
the opposite of every edge of `S` into `Pr^R`. -/
theorem factorsThrough_prR_op_iff {S : SSet.{u + 2}} (χ : S ⟶ largeCatInfinity.{u}.op) :
    (∃ χ₀ : S ⟶ ((prR.{u}).op : SSet.{u + 2}), χ₀ ≫ (prR.{u}).op.ι = χ) ↔
      ∀ a : (Δ[1] : SSet.{u + 2}) ⟶ S,
        SSet.yonedaEquiv (opEdge a ≫ transpose χ) ∈ prR.{u}.obj (op ⦋1⦌) := by
  rw [exists_lift_iff_range_le, ← range_transpose_le_iff]
  simp only [← Subcomplex.ofSimplex_le_iff, ← Subcomplex.range_eq_ofSimplex]
  constructor
  · intro h a
    exact (range_comp_le' _ _).trans h
  · intro h
    refine isEdgeDeterminedSubcomplex_prR (transpose χ) (fun e ↦ ?_)
    obtain ⟨a, rfl⟩ := opEdge_surjective e
    exact h a

/-! ### Functors associated to edges -/

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- **The edge comparison in the proof of HTT Proposition 5.5.3.3(1).** Let `χ : S ⟶ (Ĉat∞)ᵒᵖ`,
let `p` be its classifier pullback, and let `q` be a Cartesian fibration over `S` with a map
`π₀` from `p` over `S` which preserves Cartesian edges and is a categorical equivalence on each
fiber. Let `a` be an edge of `S`, with `χ(a)` the opposite of the edge `f : C ⟶ D` of `Ĉat∞`,
and let `g` be a functor associated to the pullback of `q` along `a`. Then `f` is accessible and
preserves small limits exactly when `g` is, and `C`, `D` are presentable exactly when the fibers
of `q` over the endpoints of `a` are. -/
theorem edge_iff {S : SSet.{u + 2}} (χ : S ⟶ largeCatInfinity.{u}.op)
    {Y : SSet.{u + 2}} {q : Y ⟶ S} (hq : IsCartesianFibration q)
    (π₀ : (cartesianClassifierPullback χ).left.obj ⟶ Y)
    (w : π₀ ≫ q = (cartesianClassifierPullback χ).hom.hom)
    (hπ₀ : ∀ e, IsCartesianEdge (cartesianClassifierPullback χ).hom.hom e →
      IsCartesianEdge q (e ≫ π₀))
    (hfib : ∀ s : (Δ[0] : SSet.{u + 2}) ⟶ S,
      SimplicialMap.IsCategoricalEquivalence (baseChangeMap w s))
    (a : (Δ[1] : SSet.{u + 2}) ⟶ S) (f : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
    (ha : a ≫ χ = (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map f)
    {g} (hg : (IntervalCorrespondence.ofEdge q a).IsAssociatedRight g) :
    ((IsAccessibleFunctor.{u, u + 1} (catInfinityEdgeFunctor f) ∧
        PreservesSmallLimits.{u, u + 1} (catInfinityEdgeFunctor f)) ↔
      (IsAccessibleFunctor.{u, u + 2} g ∧ PreservesSmallLimits.{u, u + 2} g)) ∧
    (IsPresentableQuasicategory.{u, u + 1} (catInfinityEdgeSource f).1 ↔
      IsPresentableQuasicategory.{u, u + 2} (pullback q (edgeEndpointPoint a 1))) ∧
    (IsPresentableQuasicategory.{u, u + 1} (catInfinityEdgeTarget f).1 ↔
      IsPresentableQuasicategory.{u, u + 2} (pullback q (edgeEndpointPoint a 0))) := by
  obtain ⟨a, rfl⟩ : ∃ a', 𝟙 _ ≫ a' = a := ⟨a, Category.id_comp a⟩
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  let Z := cartesianClassifierPullback χ
  let p := Z.hom.hom
  let χ' := χ ≫ catInfinity.oppositeIso.hom
  let qAmb := ambientUniversalProjection.{u + 1}.hom
  have hqAmb : IsCartesianFibration qAmb := isCartesianFibration_ambientUniversalProjection
  have hpb : IsPullback (MarkedSSet.forget.map
      (pullback.fst ambientMarkedUniversalProjection.hom (MarkedSSet.sharp.map χ'))) p qAmb χ' :=
    (IsPullback.of_hasPullback ambientMarkedUniversalProjection.hom
      (MarkedSSet.sharp.map χ')).map MarkedSSet.forget
  let π := MarkedSSet.forget.map
      (pullback.fst ambientMarkedUniversalProjection.hom (MarkedSSet.sharp.map χ'))
  have hp : IsCartesianFibration p := isCartesianFibration_of_isPullback hpb hqAmb
  -- The pullback `pa` of `p` along `a`, over `Δ[1]`.
  let pa := pullback.snd p a
  have hpa1 : IsPullback (pullback.fst p a) pa p a := IsPullback.of_hasPullback p a
  have hpa : IsCartesianFibration pa := isCartesianFibration_of_isPullback hpa1 hp
  have hpa2 : IsPullback (pullback.fst p a ≫ π) pa qAmb (a ≫ χ') := hpa1.paste_horiz hpb
  have hsq3 : (pullback.fst p a ≫ π₀) ≫ q = pa ≫ a := by
    rw [Category.assoc, w]; exact pullback.condition
  have hπ2 (e : (Δ[1] : SSet.{u + 2}) ⟶ _) (he : IsCartesianEdge pa e) :
      IsCartesianEdge qAmb (e ≫ pullback.fst p a ≫ π) :=
    (hqAmb.isCartesianEdge_iff_of_isPullback hpa2 e).1 he
  have hπ3 (e : (Δ[1] : SSet.{u + 2}) ⟶ _) (he : IsCartesianEdge pa e) :
      IsCartesianEdge q (e ≫ pullback.fst p a ≫ π₀) := by
    rw [← Category.assoc]
    exact hπ₀ _ ((hp.isCartesianEdge_iff_of_isPullback hpa1 e).1 he)
  let : InnerFibration pa := hpa.innerFibration
  let : InnerFibration q := hq.innerFibration
  let : InnerFibration qAmb := hqAmb.innerFibration
  let : (cartesianSections pa : SSet.{u + 2}).Quasicategory :=
    PresentableSectionLocalization.quasicategory_cartesianSections_of_isCartesianFibration hpa
  let s₀ : (Δ[1] : SSet.{u + 2}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let s₁ : (Δ[1] : SSet.{u + 2}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  have qc {E B : SSet.{u + 2}} (r : E ⟶ B) [InnerFibration r] (t : (Δ[0] : SSet.{u + 2}) ⟶ B) :
      (pullback r t).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd r t)
  let := qc pa (SSet.const s₀)
  let := qc pa (SSet.const s₁)
  let := qc q (edgeEndpointPoint (𝟙 _ ≫ a) 0)
  let := qc q (edgeEndpointPoint (𝟙 _ ≫ a) 1)
  let := qc qAmb (edgeEndpointPoint (𝟙 _ ≫ a ≫ χ') 0)
  let := qc qAmb (edgeEndpointPoint (𝟙 _ ≫ a ≫ χ') 1)
  -- Evaluation at the final vertex is an equivalence.
  have hev₁ : SSet.categoricalEquivalences (cartesianSectionsEvaluation pa s₁) := by
    refine categoricalEquivalences_of_trivialKanFibrations'
      (trivialKanFibrations_cartesianSectionsEvaluation_of_rightAnodyne pa hpa s₁ ?_)
    exact PresentableSectionLocalization.rightAnodyneExtensions_const_last.{u + 2} 1
  -- Fiber maps.
  have hφ (i : Fin 2) : SSet.categoricalEquivalences
      (fiberMap pa hpa2.w ((stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u + 2}) _⦋0⦌))) :=
    have := isIso_fiberMap pa hpa2 ((stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u + 2}) _⦋0⦌))
    SSet.categoricalEquivalences.of_isIso _
  have hψ (i : Fin 2) : SSet.categoricalEquivalences
      (fiberMap pa hsq3 ((stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u + 2}) _⦋0⦌))) := by
    let t := (stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u + 2}) _⦋0⦌)
    have hdec : fiberMap pa hsq3 t =
        fiberMap pa hpa1.w t ≫ baseChangeMap w (SSet.const (a.app _ t)) := by
      apply pullback.hom_ext
      · rw [fiberMap_fst, Category.assoc, baseChangeMap_fst, fiberMap_fst_assoc]
      · simp only [fiberMap, baseChangeMap, Category.assoc, pullback.lift_snd]
        exact (pullback.lift_snd _ _ _).symm
    have := isIso_fiberMap pa hpa1 t
    rw [hdec]
    exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (hfib _).categoricalEquivalences
  -- The functor associated to the universal Cartesian fibration.
  have hqb : IsCartesianFibration (pullback.snd qAmb (𝟙 _ ≫ a ≫ χ')) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback qAmb _) hqAmb
  obtain ⟨gU, hgU⟩ := (IntervalCorrespondence.ofEdge qAmb (𝟙 _ ≫ a ≫ χ')).exists_isAssociatedRight hqb
  have hT2 := areHomotopic_cartesianSectionsEvaluation_of_isAssociatedRight pa hqAmb hpa2.w hπ2
    (𝟙 _) gU hgU
  have hT3 := areHomotopic_cartesianSectionsEvaluation_of_isAssociatedRight pa hq hsq3 hπ3
    (𝟙 _) g hg
  obtain ⟨u₁, u₀, hu₁, hu₀, hHom⟩ := ambientUniversalEdgePullback_areHomotopic _ gU hgU
  let C := ambientOppositeEdgeSource (𝟙 _ ≫ a ≫ χ')
  let D := ambientOppositeEdgeTarget (𝟙 _ ≫ a ≫ χ')
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  let : (ambientMarkedValue (op C)).obj.Quasicategory := (quasicategory_ulift_iff C.1).2 C.2
  let : (ambientMarkedValue (op D)).obj.Quasicategory := (quasicategory_ulift_iff D.1).2 D.2
  have hbe : 𝟙 _ ≫ a ≫ χ' = (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map f ≫
      catInfinity.oppositeIso.{u + 1}.hom := by
    have := congrArg (· ≫ catInfinity.oppositeIso.{u + 1}.hom) ha
    simpa only [χ', Category.assoc] using this
  -- Accessibility and preservation of limits.
  have hB2 := accessible_and_preservesSmallLimits_iff_of_homotopic_equivalences.{u}
    (SSet.categoricalEquivalences.comp_mem _ _ hev₁ (hφ 1)) (hφ 0)
    (F := cartesianSectionsEvaluation pa s₀) (g := gU) (by rw [Category.assoc]; exact hT2)
  have hB3 := accessible_and_preservesSmallLimits_iff_of_homotopic_equivalences.{u}
    (SSet.categoricalEquivalences.comp_mem _ _ hev₁ (hψ 1)) (hψ 0)
    (F := cartesianSectionsEvaluation pa s₀) (g := g) (by rw [Category.assoc]; exact hT3)
  have hC := accessible_and_preservesSmallLimits_iff_of_homotopic_equivalences.{u} hu₁ hu₀ hHom
  have hD : (IsAccessibleFunctor.{u, u + 2}
          (L.map (ambientOppositeEdgeFunctor (𝟙 _ ≫ a ≫ χ'))) ∧
        PreservesSmallLimits.{u, u + 2} (L.map (ambientOppositeEdgeFunctor (𝟙 _ ≫ a ≫ χ')))) ↔
      (IsAccessibleFunctor.{u, u + 1} (ambientOppositeEdgeFunctor (𝟙 _ ≫ a ≫ χ')) ∧
        PreservesSmallLimits.{u, u + 1} (ambientOppositeEdgeFunctor (𝟙 _ ≫ a ≫ χ'))) :=
    and_congr (isAccessibleFunctor_ulift_iff.{u, u + 1} _)
      (preservesSmallLimits_ulift_iff.{u, u + 1} _)
  have hE := accessible_and_preservesSmallLimits_ambientOppositeEdgeFunctor_iff.{u} f _ hbe
  refine ⟨hE.symm.trans (hD.symm.trans (hC.trans (hB2.symm.trans hB3))), ?_, ?_⟩
  -- Presentability of the fibers.
  · obtain ⟨hSrc, -, -⟩ := oppositeIso_edge_eq f
    have hDf : D = catInfinityEdgeSource f := by
      dsimp only [D]; rw [hbe]; exact hSrc
    let : (catInfinityEdgeSource f).1.Quasicategory := (catInfinityEdgeSource f).2
    have h1 := isPresentableQuasicategory_iff_of_categoricalEquivalences.{u} (hφ 1)
    have h1' := isPresentableQuasicategory_iff_of_categoricalEquivalences.{u} (hψ 1)
    have h2 := isPresentableQuasicategory_iff_of_categoricalEquivalences.{u} hu₁
    have h3 : IsPresentableQuasicategory.{u, u + 2} (L.obj D.1) ↔
        IsPresentableQuasicategory.{u, u + 1} D.1 :=
      IsPresentableQuasicategory.ulift_iff.{u, u + 1} D.1
    have h4 : IsPresentableQuasicategory.{u, u + 1} D.1 ↔
        IsPresentableQuasicategory.{u, u + 1} (catInfinityEdgeSource f).1 := by
      rw [hDf]
    exact h4.symm.trans (h3.symm.trans (h2.trans (h1.symm.trans h1')))
  · obtain ⟨-, hTgt, -⟩ := oppositeIso_edge_eq f
    have hCf : C = catInfinityEdgeTarget f := by
      dsimp only [C]; rw [hbe]; exact hTgt
    let : (catInfinityEdgeTarget f).1.Quasicategory := (catInfinityEdgeTarget f).2
    have h1 := isPresentableQuasicategory_iff_of_categoricalEquivalences.{u} (hφ 0)
    have h1' := isPresentableQuasicategory_iff_of_categoricalEquivalences.{u} (hψ 0)
    have h2 := isPresentableQuasicategory_iff_of_categoricalEquivalences.{u} hu₀
    have h3 : IsPresentableQuasicategory.{u, u + 2} (L.obj C.1) ↔
        IsPresentableQuasicategory.{u, u + 1} C.1 :=
      IsPresentableQuasicategory.ulift_iff.{u, u + 1} C.1
    have h4 : IsPresentableQuasicategory.{u, u + 1} C.1 ↔
        IsPresentableQuasicategory.{u, u + 1} (catInfinityEdgeTarget f).1 := by
      rw [hCf]
    exact h4.symm.trans (h3.symm.trans (h2.trans (h1.symm.trans h1')))

end PrRClassification

open PrRClassification in
/-- **HTT Proposition 5.5.3.3(1)** for Cartesian fibrations in `SSet.{u + 2}`, classified by maps
to `(Ĉat∞)ᵒᵖ = largeCatInfinity.{u}ᵒᵖ`: a Cartesian fibration `p : X → S` (a marked object over
`S♯` with the right lifting property against marked anodyne maps) classified by
`χ : S → (Ĉat∞)ᵒᵖ` is a presentable fibration if and only if `χ` factors through
`(Pr^R)ᵒᵖ ⊆ (Ĉat∞)ᵒᵖ`. -/
theorem presentableFibrationClassification : PresentableFibrationClassification.{u} := by
  intro S Z χ hZ hcl
  let P := cartesianClassifierPullback χ
  have hP : MarkedSSet.markedAnodyne.rlp P.hom := cartesianClassifierPullback_rlp χ
  have hp : IsCartesianFibration P.hom.hom :=
    ((MarkedSSet.rlp_markedAnodyne_toSharp_iff P.left P.hom.hom).1 hP).1
  have hq : IsCartesianFibration Z.hom.hom :=
    ((MarkedSSet.rlp_markedAnodyne_toSharp_iff Z.left Z.hom.hom).1 hZ).1
  let F := (naturalOverIso P hP hp).hom ≫ cartesianClassifierTransport χ Z hZ hcl ≫
    (naturalOverIso Z hZ hq).inv
  have hF : MarkedSSet.IsCartesianEquivalence F :=
    (MarkedSSet.cartesianEquivalences S).comp_mem _ _
      (MarkedSSet.isCartesianEquivalence_of_isIso _)
      ((MarkedSSet.cartesianEquivalences S).comp_mem _ _
        (isCartesianEquivalence_cartesianClassifierTransport χ Z hZ hcl)
        (MarkedSSet.isCartesianEquivalence_of_isIso _))
  have hfib := ((MarkedSSet.cartesianEquivalence_tfae hp hq F).out 1 3).1 hF
  have hπ₀ (e : (Δ[1] : SSet.{u + 2}) ⟶ P.left.obj) (he : IsCartesianEdge P.hom.hom e) :
      IsCartesianEdge Z.hom.hom (e ≫ F.left.hom) :=
    F.left.map_mem he
  have E := edge_iff χ hq F.left.hom (congrArg MarkedSSet.Hom.hom (Over.w F)) hπ₀ hfib
  have : InnerFibration Z.hom.hom := hq.innerFibration
  have qc (t : (Δ[0] : SSet.{u + 2}) ⟶ S) : (pullback Z.hom.hom t).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd Z.hom.hom t)
  have hassoc (a : (Δ[1] : SSet.{u + 2}) ⟶ S) :=
    (IntervalCorrespondence.ofEdge Z.hom.hom a).exists_isAssociatedRight
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ a) hq)
  rw [show PresentableSectionLocalization.IsPresentableFibration.{u, u + 2} Z.hom.hom ↔
      PresentableFibrations.IsPresentableFibration.{u, u + 2} Z.hom.hom from
    ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun h ↦ ⟨h.1, h.2, h.3⟩⟩,
    PresentableFibrations.isPresentableFibration_iff_of_cartesian_associatedRight_hasLeftAdjoint hq,
    factorsThrough_prR_op_iff]
  constructor
  · rintro ⟨hfibers, hadj⟩ a
    obtain ⟨g, hg⟩ := hassoc a
    obtain ⟨hacc, hsrc, htgt⟩ := E a _ (comp_eq_opEdge χ a) hg
    have h1 := hfibers (a.app _ (stdSimplex.obj₀Equiv.symm 1))
    have h0 := hfibers (a.app _ (stdSimplex.obj₀Equiv.symm 0))
    let := qc (edgeEndpointPoint a 0)
    let := qc (edgeEndpointPoint a 1)
    rw [mem_prR_obj_one_iff]
    refine ⟨hsrc.2 h1, htgt.2 h0, hacc.2 ?_⟩
    exact (PresentableAdjointFunctor.exists_leftAdjoint_iff_accessible_and_preservesSmallLimits_inAmbient.{u, u + 2}
      g h1 h0).1 (hadj a g hg)
  · intro h
    refine ⟨fun s ↦ ?_, fun a g hg ↦ ?_⟩
    · obtain ⟨g, hg⟩ := hassoc (SSet.const s)
      obtain ⟨-, hsrc, -⟩ := E _ _ (comp_eq_opEdge χ (SSet.const s)) hg
      have hs := hsrc.1 ((mem_prR_obj_one_iff _).1 (h _)).1
      rw [edgeEndpointPoint_one, SSet.comp_const] at hs
      exact hs
    · obtain ⟨hacc, hsrc, htgt⟩ := E a _ (comp_eq_opEdge χ a) hg
      have hm := (mem_prR_obj_one_iff _).1 (h a)
      let := qc (edgeEndpointPoint a 0)
      let := qc (edgeEndpointPoint a 1)
      exact (PresentableAdjointFunctor.exists_leftAdjoint_iff_accessible_and_preservesSmallLimits_inAmbient.{u, u + 2}
        g (hsrc.1 hm.1) (htgt.1 hm.2.1)).2 (hacc.1 hm.2.2)

private theorem quasicategory_of_isPresentable {C : SSet.{u + 1}}
    (h : IsPresentableQuasicategory.{u, u + 1} C) : C.Quasicategory := by
  obtain ⟨⟨-, κ, hκ⟩, -⟩ := h
  exact hκ.1.quasicategory

/-- **HTT Proposition 5.5.3.3(1)** in the form of `PresentableFibrationClassifiers`, for simplicial
sets in `SSet.{u + 1}`: a Cartesian fibration `p : X ⟶ S` classified by `χ : Sᵒᵖ ⟶ Ĉat∞` is a
presentable fibration if and only if `χ` factors through `Pr^R`. This discharges the hypothesis of
`ClassifiesCartesianFibration.isPresentableFibration_iff_of_adjointFunctorTheorem` by HTT
Corollary 5.5.2.9(2). -/
theorem ClassifiesCartesianFibration.isPresentableFibration_iff_factorsThrough_prR
    {X S : SSet.{u + 1}} {p : X ⟶ S}
    {χ : ((SSet.uliftFunctor.{u + 2, u + 1}).obj S).op ⟶ largeCatInfinity.{u}}
    (hχ : ClassifiesCartesianFibration p (cartesianClassifier χ)) :
    PresentableFibrations.IsPresentableFibration.{u, u + 1} p ↔
      FactorsThroughSubcategory χ prR.{u} :=
  hχ.isPresentableFibration_iff_of_adjointFunctorTheorem fun D C G hD hC ↦ by
    have := quasicategory_of_isPresentable hD
    have := quasicategory_of_isPresentable hC
    exact PresentableAdjointFunctor.exists_leftAdjoint_iff_accessible_and_preservesSmallLimits_inAmbient.{u, u + 1}
      G hD hC

/-- **HTT Theorem 5.5.3.18, closure form**: a small limit cone in `Ĉat∞` over a diagram in
`Pr^R` lies in `Pr^R`, together with the factorization property of
`prR_isClosedUnderSmallLimitDiagrams`. -/
theorem isClosedUnderSmallLimitDiagrams_prR : IsClosedUnderSmallLimitDiagrams prR.{u} :=
  prR_isClosedUnderSmallLimitDiagrams_of_presentableFibrationClassification
    presentableFibrationClassification

/-- **HTT Theorem 5.5.3.18.** The ∞-category `Pr^R` admits small limits, and the inclusion
`Pr^R ⊆ Ĉat∞` preserves small limits. -/
theorem admitsSmallLimits_prR_and_preservesSmallLimits_ι :
    PresentableSectionLocalization.AdmitsSmallLimits.{u, u + 2} (prR.{u} : SSet.{u + 2}) ∧
      HigherToposTheory.PreservesSmallLimits.{u, u + 2} prR.{u}.ι :=
  prR_admitsSmallLimits_and_preservesSmallLimits_of_presentableFibrationClassification
    presentableFibrationClassification


end

end HigherToposTheory
