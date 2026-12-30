module

public import HigherToposTheory.Chapter5.PrRKappaLimitAccessibility
public import HigherToposTheory.Chapter5.PresentableRightLimits
public import HigherToposTheory.Chapter5.PresentableRightLimitSections
import HigherToposTheory.Chapter5.AccKappaSubcategory
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import HigherToposTheory.Chapter5.PresentableSectionLocalization
import HigherToposTheory.Chapter6.UniversalCartesianTransport
import HigherToposTheory.Chapter5.AssociatedIntervalFunctors
import all HigherToposTheory.Chapter5.PresentableSubcategories
import all HigherToposTheory.Chapter5.PresentableRightLimits
import all HigherToposTheory.Chapter6.SlicePresentability

/-!
# The Cartesian-section model of limits in `Pr^R_κ` (HTT Proposition 5.5.7.6)

[HTT §5.5.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=521) (April 9, 2017, printed
p. 503). The printed proof of Proposition 5.5.7.6 identifies the limit `C` of a small diagram in
`Pr^R_κ` with the ∞-category of Cartesian sections of the Cartesian fibration classified by the
diagram (HTT Corollary 3.3.3.2), and the projections of the limit with the evaluation functors
of Cartesian sections. This file supplies that identification for the accessibility step
(`limitOfPrRKappaIsKappaAccessible`), so that HTT Proposition 5.5.7.6 depends only on Theorem
5.5.3.18 and Remark 5.4.7.13 in closure form.

The Cartesian fibration is the one classified by the opposite of the limit cone, restricted to
the indexing simplicial set. It lives in the universe of `\widehat{Cat}_∞` (`SSet.{u + 2}`), one
universe above the vertices of `\widehat{Cat}_∞`; the accessibility step is universe polymorphic
in the ambient universe, given a small set of representatives of the `κ`-compact objects
(`HasKappaCompactRepresentatives`), which is transported from the limit.

## Main declarations

* `HasKappaCompactRepresentatives.of_categoricalEquivalences`,
  `HasKappaCompactRepresentatives.ulift`: transport of small sets of representatives of
  `κ`-compact objects.
* `catInfinityEdgeFunctor_kappa_iff_cartesianSectionsEvaluation`: for the Cartesian fibration
  classified by `χ : S ⟶ Cat∞ᵒᵖ` and an edge `a` of `S` over an edge `f : C ⟶ D` of `Cat∞`, the
  strict fiber over `a(0)` is equivalent to `D`, and `f` is `κ`-continuous and preserves small
  limits exactly when evaluation of Cartesian sections at `a(0)` is, provided evaluation at
  `a(1)` is an equivalence.
* `limitOfPrRKappaIsKappaAccessible_of_closure`: the accessibility step, from Theorem 5.5.3.18
  and Remark 5.4.7.13 in closure form.
* `largePrRKappa_hasSmallLimits_and_preserves_of_closure`: **HTT Proposition 5.5.7.6**, from
  Theorem 5.5.3.18 and Remark 5.4.7.13 in closure form.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

open CartesianSections

/-! ### Invariance lemmas -/

/-- Being `κ`-continuous and preserving small limits is invariant under homotopy across
categorical equivalences. -/
theorem kappaContinuous_and_preservesSmallLimits_iff_of_homotopic_equivalences
    {A A' B B' : SSet.{v}}
    [A.Quasicategory] [A'.Quasicategory] [B.Quasicategory] [B'.Quasicategory]
    {u₁ : A ⟶ A'} {u₀ : B ⟶ B'} (hu₁ : SSet.categoricalEquivalences u₁)
    (hu₀ : SSet.categoricalEquivalences u₀)
    {F : A ⟶ B} {g : A' ⟶ B'} (h : AreHomotopic (u₁ ≫ g) (F ≫ u₀)) (κ : Cardinal.{u}) :
    (IsSmallKappaContinuous.{v, u, u} F κ ∧ PreservesSmallLimits.{u, v} F) ↔
      (IsSmallKappaContinuous.{v, u, u} g κ ∧ PreservesSmallLimits.{u, v} g) :=
  and_congr (isSmallKappaContinuous_iff_of_homotopic_equivalences hu₁ hu₀ h κ)
    (preservesSmallLimits_iff_of_homotopic_equivalences hu₁ hu₀ h)

/-- Precomposition with a categorical equivalence does not change being `κ`-continuous and
preserving small limits. -/
theorem kappaContinuous_and_preservesSmallLimits_comp_left_iff {A A' B : SSet.{v}}
    [A.Quasicategory] [A'.Quasicategory] [B.Quasicategory] {e : A ⟶ A'}
    (he : SSet.categoricalEquivalences e) (F : A' ⟶ B) (κ : Cardinal.{u}) :
    (IsSmallKappaContinuous.{v, u, u} (e ≫ F) κ ∧ PreservesSmallLimits.{u, v} (e ≫ F)) ↔
      (IsSmallKappaContinuous.{v, u, u} F κ ∧ PreservesSmallLimits.{u, v} F) :=
  kappaContinuous_and_preservesSmallLimits_iff_of_homotopic_equivalences he
    (SSet.categoricalEquivalences.id_mem B) (F := e ≫ F) (g := F)
    (by rw [Category.comp_id]; exact AreHomotopic.refl _) κ

/-- Postcomposition with a categorical equivalence does not change being `κ`-continuous and
preserving small limits. -/
theorem kappaContinuous_and_preservesSmallLimits_comp_right_iff {A B B' : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] [B'.Quasicategory] {e : B ⟶ B'}
    (he : SSet.categoricalEquivalences e) (F : A ⟶ B) (κ : Cardinal.{u}) :
    (IsSmallKappaContinuous.{v, u, u} (F ≫ e) κ ∧ PreservesSmallLimits.{u, v} (F ≫ e)) ↔
      (IsSmallKappaContinuous.{v, u, u} F κ ∧ PreservesSmallLimits.{u, v} F) :=
  (kappaContinuous_and_preservesSmallLimits_iff_of_homotopic_equivalences
    (SSet.categoricalEquivalences.id_mem A) he (F := F) (g := F ≫ e)
    (by rw [Category.id_comp]; exact AreHomotopic.refl _) κ).symm

/-- A small set of representatives of the `κ`-compact objects is carried along a categorical
equivalence. -/
theorem HasKappaCompactRepresentatives.of_categoricalEquivalences {A B : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] {κ : Cardinal.{u}} {e : A ⟶ B}
    (he : SSet.categoricalEquivalences e) (hA : HasSmallKappaFilteredColimits.{v, u, u} A κ)
    (h : HasKappaCompactRepresentatives.{u, v} A κ) :
    HasKappaCompactRepresentatives.{u, v} B κ := by
  obtain ⟨P, r, hr, hall⟩ := h
  have hEss := ((SimplicialMap.isGeometricEquivalence_iff e).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ he)).2
  refine ⟨P, fun p ↦ e.app (op ⦋0⦌) (r p),
    fun p ↦ (AccessibleLocalization.isKappaCompactObject_map_iff_of_categoricalEquivalences he hA
      (r p)).2 (hr p),
    fun x hx ↦ ?_⟩
  obtain ⟨z, ⟨i⟩⟩ := hEss.mem_essImage (HomotopyCategory.mk x)
  obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
  have hy : IsKappaCompactObject.{v, u, u} κ y :=
    (AccessibleLocalization.isKappaCompactObject_map_iff_of_categoricalEquivalences he hA y).1
      (hx.of_iso i.symm)
  obtain ⟨p, ⟨j⟩⟩ := hall y hy
  exact ⟨p, ⟨(mapHomotopyCategory e).mapIso j ≪≫ i⟩⟩

/-- A small set of representatives of the `κ`-compact objects is carried along the one-step
universe lift. -/
theorem HasKappaCompactRepresentatives.ulift {C : SSet.{max u v}} [C.Quasicategory]
    {κ : Cardinal.{u}} (h : HasKappaCompactRepresentatives.{u, max u v} C κ) :
    HasKappaCompactRepresentatives.{u, max u v + 1}
      ((SSet.uliftFunctor.{max u v + 1, max u v}).obj C) κ := by
  let : ((SSet.uliftFunctor.{max u v + 1, max u v}).obj C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C).2 inferInstance
  obtain ⟨P, r, hr, hall⟩ := h
  refine ⟨P, fun p ↦ ULift.up (r p), fun p ↦ (isKappaCompactObject_ulift_iff C κ (r p)).2 (hr p),
    fun x hx ↦ ?_⟩
  obtain ⟨x⟩ := x
  obtain ⟨p, hp⟩ := hall x ((isKappaCompactObject_ulift_iff C κ x).1 hx)
  exact ⟨p, (homotopyCategory_ulift_iso_iff (r p) x).2 hp⟩

/-! ### Edge functors of a classified Cartesian fibration -/

section EdgeFunctors

open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap

private theorem kappa_ambientOppositeEdgeFunctor_iff
    (f : (Δ[1] : SSet.{v + 1}) ⟶ catInfinity.{v})
    (e : (Δ[1] : SSet.{v + 1}) ⟶ ambientOppositeCatInfinity.{v})
    (he : e = (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map f ≫ catInfinity.oppositeIso.{v}.hom)
    (κ : Cardinal.{u}) :
    (IsSmallKappaContinuous.{v, u, u} (ambientOppositeEdgeFunctor e) κ ∧
        PreservesSmallLimits.{u, v} (ambientOppositeEdgeFunctor e)) ↔
      (IsSmallKappaContinuous.{v, u, u} (catInfinityEdgeFunctor f) κ ∧
        PreservesSmallLimits.{u, v} (catInfinityEdgeFunctor f)) := by
  subst he
  obtain ⟨hSrc, hTgt, hF⟩ := oppositeIso_edge_eq f
  rw [hF]
  generalize congrArg Subtype.val hSrc = hA
  generalize congrArg Subtype.val hTgt.symm = hB
  revert hA hB
  generalize (ambientOppositeEdgeTarget _).1 = A
  generalize (ambientOppositeEdgeSource _).1 = B
  rintro rfl rfl
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Edge functors as evaluations of Cartesian sections, `κ`-continuous form.** Let
`χ : S ⟶ Cat∞ᵒᵖ` classify the Cartesian fibration `p` of `cartesianClassifierPullback χ`, and let
`a` be an edge of `S` whose image under `χ` is the edge `f : C ⟶ D` of `Cat∞`. Then the strict
fiber of `p` over `a(0)` is equivalent to the lift of `D`. If moreover evaluation of Cartesian
sections of `p` at `a(1)` is a categorical equivalence, then `f` is `κ`-continuous and preserves
small limits exactly when evaluation of Cartesian sections at `a(0)` is. (HTT, proof of
Proposition 5.5.7.6, where the projections of a limit are identified with evaluation functors.)
-/
theorem catInfinityEdgeFunctor_kappa_iff_cartesianSectionsEvaluation
    {S : SSet.{max u v + 1}} (χ : S ⟶ catInfinity.{max u v}.op)
    (a : (Δ[1] : SSet.{max u v + 1}) ⟶ S) (f : (Δ[1] : SSet.{max u v + 1}) ⟶ catInfinity.{max u v})
    (ha : a ≫ χ = (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map f) (κ : Cardinal.{u}) :
    (∃ φ : catInfinity.lift (catInfinityEdgeTarget f) ⟶
        pullback (cartesianClassifierPullback χ).hom.hom
          (SSet.const (X := (Δ[0] : SSet.{max u v + 1})) (a.app _ (stdSimplex.obj₀Equiv.symm 0))),
      SSet.categoricalEquivalences φ) ∧
    (SSet.categoricalEquivalences (cartesianSectionsEvaluation
        (cartesianClassifierPullback χ).hom.hom (a.app _ (stdSimplex.obj₀Equiv.symm 1))) →
      ((IsSmallKappaContinuous.{max u v, u, u} (catInfinityEdgeFunctor f) κ ∧
          PreservesSmallLimits.{u, max u v} (catInfinityEdgeFunctor f)) ↔
        (IsSmallKappaContinuous.{max u v + 1, u, u} (cartesianSectionsEvaluation
            (cartesianClassifierPullback χ).hom.hom (a.app _ (stdSimplex.obj₀Equiv.symm 0))) κ ∧
          PreservesSmallLimits.{u, max u v + 1} (cartesianSectionsEvaluation
            (cartesianClassifierPullback χ).hom.hom
              (a.app _ (stdSimplex.obj₀Equiv.symm 0)))))) := by
  let L := SSet.uliftFunctor.{max u v + 1, max u v}
  let Z := cartesianClassifierPullback χ
  let p := Z.hom.hom
  let χ' := χ ≫ catInfinity.oppositeIso.hom
  let qAmb := ambientUniversalProjection.{max u v}.hom
  have hqAmb : IsCartesianFibration qAmb := isCartesianFibration_ambientUniversalProjection
  have hpb : IsPullback (MarkedSSet.forget.map
      (pullback.fst ambientMarkedUniversalProjection.hom (MarkedSSet.sharp.map χ'))) p qAmb χ' :=
    (IsPullback.of_hasPullback ambientMarkedUniversalProjection.hom
      (MarkedSSet.sharp.map χ')).map MarkedSSet.forget
  have hp : IsCartesianFibration p := isCartesianFibration_of_isPullback hpb hqAmb
  have hπ (e : (Δ[1] : SSet.{max u v + 1}) ⟶ _) (he : IsCartesianEdge p e) :
      IsCartesianEdge qAmb (e ≫ MarkedSSet.forget.map
        (pullback.fst ambientMarkedUniversalProjection.hom (MarkedSSet.sharp.map χ'))) :=
    (hqAmb.isCartesianEdge_iff_of_isPullback hpb e).1 he
  let b := a ≫ χ'
  have hqb : IsCartesianFibration (pullback.snd qAmb b) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback qAmb b) hqAmb
  let : InnerFibration p := hp.innerFibration
  let : InnerFibration qAmb := hqAmb.innerFibration
  let : (cartesianSections p : SSet.{max u v + 1}).Quasicategory :=
    PresentableSectionLocalization.quasicategory_cartesianSections_of_isCartesianFibration hp
  let : (pullback qAmb (edgeEndpointPoint b 0)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd qAmb _)
  obtain ⟨gU, hgU⟩ := (IntervalCorrespondence.ofEdge qAmb b).exists_isAssociatedRight hqb
  have hT := areHomotopic_cartesianSectionsEvaluation_of_isAssociatedRight p hqAmb hpb.w hπ a gU hgU
  obtain ⟨u₁, u₀, hu₁, hu₀, hHom⟩ := ambientUniversalEdgePullback_areHomotopic b gU hgU
  let C := ambientOppositeEdgeSource b
  let D := ambientOppositeEdgeTarget b
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  let : (ambientMarkedValue (op C)).obj.Quasicategory := (quasicategory_ulift_iff C.1).2 C.2
  let : (ambientMarkedValue (op D)).obj.Quasicategory := (quasicategory_ulift_iff D.1).2 D.2
  let s₀ := a.app _ (stdSimplex.obj₀Equiv.symm 0)
  let s₁ := a.app _ (stdSimplex.obj₀Equiv.symm 1)
  let : (pullback qAmb (SSet.const (χ'.app _ s₀) : Δ[0] ⟶ _)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd qAmb _)
  let : (pullback qAmb (SSet.const (χ'.app _ s₁) : Δ[0] ⟶ _)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd qAmb _)
  have : IsIso (fiberMap p hpb.w s₀) := isIso_fiberMap p hpb s₀
  have hφ₀ : SSet.categoricalEquivalences (fiberMap p hpb.w s₀) :=
    SSet.categoricalEquivalences.of_isIso _
  have hφ₁ : SSet.categoricalEquivalences (fiberMap p hpb.w s₁) :=
    have := isIso_fiberMap p hpb s₁
    SSet.categoricalEquivalences.of_isIso _
  have hbe : b = (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map f ≫
      catInfinity.oppositeIso.{max u v}.hom := by
    dsimp only [b, χ']; rw [← Category.assoc, ha, Category.assoc]
  obtain ⟨-, hTgt, -⟩ := oppositeIso_edge_eq f
  have hCf : C = catInfinityEdgeTarget f := by
    dsimp only [C]; rw [hbe]; exact hTgt
  refine ⟨⟨eqToHom (congrArg (fun E : SmallQuasicategory.{max u v} ↦ L.obj E.1) hCf.symm) ≫ u₀ ≫
      inv (fiberMap p hpb.w s₀), ?_⟩, fun h₁ ↦ ?_⟩
  · exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _ hu₀ (SSet.categoricalEquivalences.of_isIso _))
  -- `ev₀` and `ev₀` followed by the fiber isomorphism.
  have hA := kappaContinuous_and_preservesSmallLimits_iff_of_homotopic_equivalences.{u}
    (SSet.categoricalEquivalences.id_mem (cartesianSections p : SSet.{max u v + 1})) hφ₀
    (F := cartesianSectionsEvaluation p s₀)
    (g := cartesianSectionsEvaluation p s₀ ≫ fiberMap p hpb.w s₀)
    (by rw [Category.id_comp]; exact AreHomotopic.refl _) κ
  -- Comparison with the universal pullback functor along `b`.
  have hB := kappaContinuous_and_preservesSmallLimits_iff_of_homotopic_equivalences.{u}
    (SSet.categoricalEquivalences.comp_mem _ _ h₁ hφ₁)
    (SSet.categoricalEquivalences.id_mem _)
    (F := cartesianSectionsEvaluation p s₀ ≫ fiberMap p hpb.w s₀) (g := gU)
    (by rw [Category.comp_id, Category.assoc]; exact hT) κ
  have hC := kappaContinuous_and_preservesSmallLimits_iff_of_homotopic_equivalences.{u}
    hu₁ hu₀ hHom κ
  have hD : (IsSmallKappaContinuous.{max u v + 1, u, u} (L.map (ambientOppositeEdgeFunctor b)) κ ∧
        PreservesSmallLimits.{u, max u v + 1} (L.map (ambientOppositeEdgeFunctor b))) ↔
      (IsSmallKappaContinuous.{max u v, u, u} (ambientOppositeEdgeFunctor b) κ ∧
        PreservesSmallLimits.{u, max u v} (ambientOppositeEdgeFunctor b)) :=
    and_congr (isSmallKappaContinuous_ulift_map_iff.{u, v} _ κ)
      (preservesSmallLimits_ulift_iff.{u, v} _)
  have hE := kappa_ambientOppositeEdgeFunctor_iff.{u} f b hbe κ
  exact hE.symm.trans (hD.symm.trans (hC.trans (hB.symm.trans hA.symm)))

end EdgeFunctors

/-! ### The accessibility step -/

private theorem isKappaCompactlyGenerated_of_mem_largePrRKappa {κ : Cardinal.{u}}
    {x : largeCatInfinity.{u} _⦋0⦌} (hx : x ∈ (largePrRKappa.{u} κ).obj (op ⦋0⦌)) :
    IsKappaCompactlyGeneratedQuasicategory.{u, u + 1} (catInfinity.vertexEquiv x).1 κ := by
  have h := hx.1 (𝟙 _)
  rw [op_id, CategoryTheory.Functor.map_id] at h
  exact h

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- **The accessibility step of HTT Proposition 5.5.7.6, from Theorem 5.5.3.18 and Remark
5.4.7.13.** Given Theorem 5.5.3.18 and Remark 5.4.7.13 in closure form, the limit in
`\widehat{Cat}_∞` of a small diagram in `Pr^R_κ` is `κ`-accessible. The limit `C` is equivalent to
the ∞-category of Cartesian sections of the Cartesian fibration `Y` over the (opposite of the)
indexing simplicial set classified by the diagram (HTT Corollary 3.3.3.2), and each evaluation
`ev_k` of Cartesian sections is identified with the projection `C ⟶ C_k` of the limit, which is
`κ`-continuous and preserves small limits, while the strict fiber of `Y` over `k` is equivalent
to the `κ`-compactly generated ∞-category `C_k`. Then
`isKappaCompactlyGeneratedQuasicategory_cartesianSections` (HTT Lemma 6.3.3.7, Proposition
5.5.7.2 and Corollary 5.5.2.9) applies to the Cartesian sections of `Y`. -/
theorem limitOfPrRKappaIsKappaAccessible_of_closure {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hPrR : IsClosedUnderSmallLimitDiagrams prR.{u})
    (hFilt : IsClosedUnderSmallLimitDiagrams (largeCatKappaFiltered.{u} κ)) :
    LimitOfPrRKappaIsKappaAccessible.{u} κ := by
  intro K hK c hcp hc x
  obtain ⟨hcR, -⟩ := hPrR c (hcp.trans (prRKappa_le_prR.{u, u + 1} κ)) hc
  obtain ⟨hcK, -⟩ := hFilt c (hcp.trans (prRKappa_le_catKappaFiltered.{u, u + 1} κ)) hc
  rw [largeCatKappaFiltered, catKappaFiltered, range_le_catInfinitySubcategory_iff] at hcK
  let q : simplicialLeftCone K ⟶ largeCatInfinity.{u} := c
  have hx : (simplicialJoinInl _ K ≫ c).app _ x = q.app _ (simplicialLeftConeVertex K) := by
    have : x = SSet.yonedaEquiv (𝟙 _) :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    rw [this, ← SSet.yonedaEquiv_comp, Category.id_comp, simplicialLeftConeVertex,
      ← SSet.yonedaEquiv_comp]
    rfl
  let C := catInfinity.vertexEquiv (q.app _ (simplicialLeftConeVertex K))
  rw [hx]
  have hCpres : IsPresentableQuasicategory.{u, u + 1} C.1 := by
    have h := (mem_prRAt_obj_zero_iff.{u, u + 1} _).1
      (hcR _ ⟨(simplicialJoinInl _ K).app _ x, rfl⟩)
    change IsPresentableQuasicategory.{u, u + 1}
      (catInfinity.vertexEquiv ((simplicialJoinInl _ K ≫ c).app _ x)).1 at h
    rwa [hx] at h
  have : FunctorToTypes.Small.{u} K.op := fun n ↦ hK _
  have : FunctorToTypes.Small.{u} ((𝟭 SSet.{u + 2}).obj K.op) := fun n ↦ hK _
  -- The Cartesian fibration classified by the opposite of the limit cone.
  let ι := simplicialRightConeDiagram.app K.op
  let pbar := oppositeLimitConeDiagram q
  let Z := cartesianClassifierPullback pbar
  have hZ : MarkedSSet.markedAnodyne.rlp Z.hom := cartesianClassifierPullback_rlp pbar
  have hp : IsCartesianFibration Z.hom.hom :=
    ((MarkedSSet.rlp_markedAnodyne_toSharp_iff Z.left Z.hom.hom).1 hZ).1
  have hlim : IsLimitDiagram (oppositeCoconeDiagram pbar) :=
    (isColimitDiagram_iff_isLimitDiagram_opposite _).1
      ((isLimitDiagram_iff_isColimitDiagram_opposite q).1 hc)
  let N := naturalOver Z.hom.hom hp
  have hN := rlp_naturalOver Z.hom.hom hp
  have hcl : CartesianFibrationClassifiedBy N pbar :=
    cartesianFibrationClassifiedBy_of_iso (naturalOverIso Z hZ hp)
  -- Restriction to the diagram, and evaluation at the cone point, are equivalences.
  have hres : SSet.categoricalEquivalences (cartesianSectionsRestriction Z.hom.hom hp ι) :=
    categoricalEquivalences_cartesianSectionsRestriction_of_markedSectionRestriction N hN hp ι
      ((isLimitDiagram_opposite_iff_cartesianSectionPullbackRestriction pbar N hN hcl).1 hlim)
  have hev : SSet.categoricalEquivalences
      (cartesianSectionsEvaluation Z.hom.hom (simplicialRightConeVertex K.op)) := by
    have hb : SSet.const (simplicialRightConeVertex K.op) = simplicialRightConePoint.app K.op :=
      SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)
    have hv : LeanFormalizations.Quasicategories.rightAnodyneExtensions
        (SSet.const (X := (Δ[0] : SSet.{u + 2})) (simplicialRightConeVertex K.op)) := by
      rw [hb]
      exact (isRightAnodyne_iff_rightAnodyneExtensions _).1
        (isRightAnodyne_simplicialRightConePoint K.op)
    exact categoricalEquivalences_of_trivialKanFibrations'
      (trivialKanFibrations_cartesianSectionsEvaluation_of_rightAnodyne Z.hom.hom hp _ hv)
  -- The restriction `Y` to the diagram.
  let Y := pullback.snd Z.hom.hom ι
  have hY : IsCartesianFibration Y :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback Z.hom.hom ι) hp
  let : (cartesianSections Z.hom.hom : SSet.{u + 2}).Quasicategory :=
    PresentableSectionLocalization.quasicategory_cartesianSections_of_isCartesianFibration hp
  let : (cartesianSections Y : SSet.{u + 2}).Quasicategory :=
    PresentableSectionLocalization.quasicategory_cartesianSections_of_isCartesianFibration hY
  have hfibY (s : K.op _⦋0⦌) :
      (pullback Y (SSet.const (X := (Δ[0] : SSet.{u + 2})) s)).Quasicategory :=
    PresentableSectionLocalization.quasicategory_strictFiber_of_isCartesianFibration hY s
  -- HTT Corollary 3.3.3.2: the limit is equivalent to the Cartesian sections of `Y`.
  obtain ⟨eY⟩ := nonempty_naturalOver_pullback_iso Z hZ pbar ⟨Iso.refl _⟩ ι hY
  obtain ⟨f₀, hf₀⟩ := exists_categoricalEquivalence_limit_cartesianSections (ι ≫ pbar)
    (naturalOver Y hY) (rlp_naturalOver Y hY) (cartesianFibrationClassifiedBy_of_iso eY) pbar rfl
    hlim
  obtain ⟨-, ⟨eS⟩⟩ := nonempty_cartesianSections_iso_flatMapOver (naturalOver Y hY)
    (rlp_naturalOver Y hY)
  have hCv : catInfinity.lift C = catInfinity.lift (catInfinity.vertexEquiv
      (opObjEquiv (pbar.app (op ⦋0⦌) (simplicialRightConeVertex K.op)))) := by
    rw [oppositeLimitConeDiagram_app_vertex, Equiv.apply_symm_apply]
  let e₀ : catInfinity.lift C ⟶ (cartesianSections Y : SSet.{u + 2}) :=
    eqToHom hCv ≫ f₀ ≫ eS.inv
  have he₀ : SSet.categoricalEquivalences e₀ :=
    SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _ hf₀ (SSet.categoricalEquivalences.of_isIso _))
  -- Presentability and representatives of `κ`-compact objects, from the limit.
  have : C.1.Quasicategory := C.2
  have hLpres : IsPresentableQuasicategory.{u, u + 2} (catInfinity.lift C) :=
    (IsPresentableQuasicategory.ulift_iff.{u, u + 1} C.1).2 hCpres
  have hSec : IsPresentableQuasicategory.{u, u + 2} (cartesianSections Y : SSet.{u + 2}) :=
    (isPresentableQuasicategory_iff_of_categoricalEquivalences he₀).1 hLpres
  have hLFilt : HasSmallKappaFilteredColimits.{u + 2, u, u} (catInfinity.lift C) κ :=
    ⟨inferInstance, hκ, fun {_} _ _ d ↦ hLpres.2 d⟩
  have hrep : HasKappaCompactRepresentatives.{u, u + 2} (cartesianSections Y : SSet.{u + 2}) κ :=
    (HasKappaCompactRepresentatives.ulift.{u, u + 1}
      (hasKappaCompactRepresentatives_of_isAccessible hCpres.1 κ)).of_categoricalEquivalences
      he₀ hLFilt
  -- The fibers and the evaluations, from the projections of the limit.
  have hdata (s : K.op _⦋0⦌) :
      IsKappaCompactlyGeneratedQuasicategory.{u, u + 2}
          (pullback Y (SSet.const (X := (Δ[0] : SSet.{u + 2})) s)) κ ∧
        IsSmallKappaContinuous.{u + 2, u, u} (cartesianSectionsEvaluation Y s) κ ∧
        PreservesSmallLimits.{u, u + 2} (cartesianSectionsEvaluation Y s) := by
    obtain ⟨k, rfl⟩ := opObjEquiv.symm.surjective s
    let a : (Δ[1] : SSet.{u + 2}) ⟶ simplicialRightCone K.op :=
      (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (simplicialLeftConeLeg k) ≫
        (simplicialLeftConeOpIso K).hom
    have ha : a ≫ pbar =
        (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (simplicialLeftConeLeg k ≫ q) := by
      dsimp only [a, pbar, oppositeLimitConeDiagram]
      rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp]
    have ha1 : a.app _ (stdSimplex.obj₀Equiv.symm 1) = simplicialRightConeVertex K.op := by
      rw [app_edge_eq_yonedaEquiv, edgeEndpointPoint_one]
      have h : stdSimplex.δ (0 : Fin 2) ≫ a = simplicialRightConePoint.app K.op := by
        dsimp only [a]
        rw [← Category.assoc, ← Category.assoc, Category.assoc (stdSimplex.δ 0),
          δ_zero_comp_opIso_inv, simplicialLeftConeLeg_source,
          ← simplicialRightConePoint_comp_simplicialLeftConeOpIso_inv, Category.assoc,
          Iso.inv_hom_id, Category.comp_id]
      rw [h]
      rfl
    have ha0 : a.app _ (stdSimplex.obj₀Equiv.symm 0) = ι.app _ (opObjEquiv.symm k) := by
      rw [app_edge_eq_yonedaEquiv, edgeEndpointPoint_zero]
      have h : stdSimplex.δ (1 : Fin 2) ≫ a = SSet.const (opObjEquiv.symm k) ≫ ι := by
        dsimp only [a]
        rw [← Category.assoc, ← Category.assoc, Category.assoc (stdSimplex.δ 1),
          δ_one_comp_opIso_inv, simplicialLeftConeLeg_target, Functor.map_comp,
          ← opIso_inv_comp_const, Category.assoc, Category.assoc,
          ← simplicialLeftConeOpIso_inv_diagram, Category.assoc, Iso.inv_hom_id,
          Category.comp_id, Category.assoc]
      rw [h, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      rfl
    obtain ⟨hφ, hiff⟩ := catInfinityEdgeFunctor_kappa_iff_cartesianSectionsEvaluation.{u, u + 1}
      pbar a (simplicialLeftConeLeg k ≫ q) ha κ
    have hiff := hiff (by rw [ha1]; exact hev)
    rw [ha0] at hiff hφ
    obtain ⟨φ, hφ⟩ := hφ
    -- The leg is `κ`-continuous and preserves small limits.
    let G := catInfinityEdgeFunctor (simplicialLeftConeLeg k ≫ q)
    have hGκ : IsSmallKappaContinuous.{u + 1, u, u} G κ :=
      hcK.2 (simplicialLeftConeLeg k) _ _ (catInfinityEdgeAsNerveEdge _) rfl
    have hGlim : PreservesSmallLimits.{u, u + 1} G := by
      have hmem : SSet.yonedaEquiv (simplicialLeftConeLeg k ≫ q) ∈ prR.{u}.obj (op ⦋1⦌) :=
        hcR _ ⟨SSet.yonedaEquiv (simplicialLeftConeLeg k),
          (SSet.yonedaEquiv_comp (simplicialLeftConeLeg k) c).symm⟩
      intro K' _ q' hq'
      exact ((mem_prR_obj_one_iff _).1 hmem).2.2.2 q' hq'
    have hevZ := hiff.1 ⟨hGκ, hGlim⟩
    rw [← cartesianSectionsRestriction_comp_evaluation Z.hom.hom hp ι] at hevZ
    let : (pullback Z.hom.hom (SSet.const (X := (Δ[0] : SSet.{u + 2}))
        (ι.app _ (opObjEquiv.symm k)))).Quasicategory :=
      PresentableSectionLocalization.quasicategory_strictFiber_of_isCartesianFibration hp _
    rw [kappaContinuous_and_preservesSmallLimits_comp_left_iff hres,
      kappaContinuous_and_preservesSmallLimits_comp_right_iff
        (SSet.categoricalEquivalences.of_isIso _)] at hevZ
    refine ⟨?_, hevZ⟩
    -- The strict fiber over `k` is equivalent to the vertex `C_k` of the diagram.
    have hmemk : SSet.yonedaEquiv (edgeEndpointPoint (simplicialLeftConeLeg k ≫ q) 1) ∈
        (largePrRKappa.{u} κ).obj (op ⦋0⦌) := by
      rw [edgeEndpointPoint_one, ← Category.assoc, simplicialLeftConeLeg_target, Category.assoc,
        SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      exact hcp _ ⟨k, rfl⟩
    have hD := isKappaCompactlyGenerated_of_mem_largePrRKappa hmemk
    let D := catInfinityEdgeTarget (simplicialLeftConeLeg k ≫ q)
    have : D.1.Quasicategory := D.2
    have hLD : IsKappaCompactlyGeneratedQuasicategory.{u, u + 2} (catInfinity.lift D) κ :=
      ⟨(IsPresentableQuasicategory.ulift_iff.{u, u + 1} D.1).2 hD.1,
        (isKappaAccessibleQuasicategory_ulift_iff.{u, u + 1} D.1 κ).2 hD.2⟩
    have hψ : SSet.categoricalEquivalences
        (φ ≫ (strictFiberPullbackIso Z.hom.hom ι (opObjEquiv.symm k)).inv) :=
      SSet.categoricalEquivalences.comp_mem _ _ hφ (SSet.categoricalEquivalences.of_isIso _)
    exact ⟨hLD.1.of_categoricalEquivalences hψ,
      isKappaAccessibleQuasicategory_of_categoricalEquivalences hψ hLD.2⟩
  have hacc := (isKappaCompactlyGeneratedQuasicategory_cartesianSections.{u, u + 2} Y hY hSec hκ
    (fun s ↦ (hdata s).1) (fun s ↦ (hdata s).2.1) (fun s ↦ (hdata s).2.2) hrep).2
  obtain ⟨g, hge, heg⟩ := (SSet.categoricalEquivalences_iff_exists_inverse e₀).1 he₀
  have hg : SSet.categoricalEquivalences g :=
    (SSet.categoricalEquivalences_iff_exists_inverse g).2 ⟨e₀, heg, hge⟩
  exact (isKappaAccessibleQuasicategory_ulift_iff.{u, u + 1} C.1 κ).1
    (isKappaAccessibleQuasicategory_of_categoricalEquivalences hg hacc)

/-- **HTT Proposition 5.5.7.6, from its closure-form inputs.** Let `κ` be a regular cardinal.
The ∞-category `Pr^R_κ` admits small limits, and the inclusion `Pr^R_κ ⊆ \widehat{Cat}_∞`
preserves small limits. The inputs are Theorem 5.5.3.18 and Remark 5.4.7.13 in closure form; the
accessibility of the limit is `limitOfPrRKappaIsKappaAccessible_of_closure`. -/
theorem largePrRKappa_hasSmallLimits_and_preserves_of_closure
    {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hPrR : IsClosedUnderSmallLimitDiagrams prR.{u})
    (hFilt : IsClosedUnderSmallLimitDiagrams (largeCatKappaFiltered.{u} κ)) :
    (∀ {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
      (p : K ⟶ (largePrRKappa.{u} κ : SSet.{u + 2})),
      ∃ c : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶ (largePrRKappa.{u} κ : SSet.{u + 2}),
        simplicialJoinInr _ K ≫ c = p ∧ IsLimitDiagram c) ∧
      PreservesSmallLimitDiagrams.{u} (largePrRKappa.{u} κ).ι :=
  largePrRKappa_hasSmallLimits_and_preserves hPrR hFilt
    (limitOfPrRKappaIsKappaAccessible_of_closure hκ hPrR hFilt)

end

end HigherToposTheory
