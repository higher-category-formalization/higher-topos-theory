module

public import HigherToposTheory.Chapter6.UniversalColimitsClassification
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter5.AdjointColimitPreservation
public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter2.HomotopySubcategories
import HigherToposTheory.Chapter3.CatInfinityTriangles
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import all HigherToposTheory.Chapter1.UniqueHornHomotopyCategory
import all HigherToposTheory.Chapter2.NCategories
import all HigherToposTheory.Chapter3.PointedSpacesClassifier
import all HigherToposTheory.Chapter6.UniversalCartesianTransport
import all HigherToposTheory.Chapter6.SlicePresentability
import all HigherToposTheory.Chapter1.CoherentRealizationOpposite

/-!
# Subcategories `Pr^L` and `Pr^R` of presentable ∞-categories (HTT 5.5.3.1)

Formalization of [HTT Definition 5.5.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=484)
(April 9, 2017, printed p. 466, PDF p. 484):

Let `largeCatInfinity.{u}` (`\widehat{\mathcal{C}\mathrm{at}}_\infty`) denote the ∞-category of
(not necessarily `u`-small) ∞-categories. We define replete subcategories
`prL.{u}, prR.{u} ⊆ largeCatInfinity.{u}` (specializing universe-parametric versions
`prLAt.{u, v}, prRAt.{u, v} ⊆ catInfinity.{max u v}` at `v = u + 1`) such that:

1. The objects (vertices) of both `prL.{u}` and `prR.{u}` are the presentable ∞-categories
   (`IsPresentableQuasicategory.{u, u + 1}`).
2. A functor `F : C ⟶ D` between presentable ∞-categories is a morphism in `prL.{u}` if and only
   if `F` preserves all `u`-small colimits (`PresheafAmbient.PreservesSmallColimits.{u, u + 1}`).
3. A functor `G : C ⟶ D` between presentable ∞-categories is a morphism in `prR.{u}` if and only
   if `G` is accessible (`IsAccessibleFunctor.{u, u + 1}`, HTT Definition 5.4.2.5: `κ`-continuous
   for some `u`-small regular cardinal `κ`) and preserves all `u`-small limits
   (`PreservesSmallLimits.{u, u + 1}`).

## Main results

- **Compatibility with `prLOp` / `largePrLOp` (`Chapter6/UniversalColimitsClassification.lean`)**:
  `prLAtOpIso : (prLAt.{u, v} : SSet.{max u v + 1}).op ≅ (prLOp.{u, v} : SSet.{max u v + 1})`
  and `prLOpIso : (prL.{u} : SSet.{u + 2}).op ≅ (largePrLOp.{u} : SSet.{u + 2})`, commuting
  strictly with the inclusions into `catInfinity.op ≅ ambientOppositeCatInfinity`.
- **HTT §1.2.11 subcategory pullback characterization**:
  `prLAtPullbackIso`, `prRAtPullbackIso`, `prLPullbackIso`, and `prRPullbackIso` identify `prL`
  and `prR` with pullbacks of nerves of ordinary subcategories of `largeCatInfinity.HomotopyCategory`
  along `nerveAdjunction.unit.app largeCatInfinity`.
- **Quasicategory structure & repleteness**:
  `quasicategory_prL`, `quasicategory_prR` (and `quasicategory_prLOp`, `quasicategory_largePrLOp`),
  closure under identities, 2-simplex composition, homotopy equality, and categorical equivalences
  (isomorphisms in `catInfinity.HomotopyCategory`, characterized by
  `isIso_homMk_catInfinity_iff_categoricalEquivalences`).
- **Adjoint functor membership**:
  by HTT Proposition 5.2.3.5 (`AdjointColimitPreservation`), every left adjoint between presentable
  ∞-categories belongs to `prL` (`mem_prL_of_isQuasicategoryLeftAdjoint`), and every accessible
  right adjoint between presentable ∞-categories belongs to `prR`
  (`mem_prR_of_isQuasicategoryLeftAdjoint`).
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory Limits MonoidalCategory
  MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Small limit preservation and accessible functors -/

/-- Preservation of `u`-small limits in ambient simplicial universe `v`. Dual to
`PresheafAmbient.PreservesSmallColimits.{u, v}`. -/
@[expose] def PreservesSmallLimits {B C : SSet.{v}} (f : B ⟶ C) : Prop :=
  ∀ {K : SSet.{v}} [FunctorToTypes.Small.{u} K] (q : simplicialLeftCone K ⟶ B),
    IsLimitDiagram q → IsLimitDiagram (q ≫ f)

theorem PreservesSmallLimits.id (C : SSet.{v}) : PreservesSmallLimits.{u, v} (𝟙 C) :=
  fun {K} _ q hq ↦ (congrArg (IsLimitDiagram (K := K)) (Category.comp_id q)).mpr hq

theorem PreservesSmallLimits.comp {A B C : SSet.{v}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : PreservesSmallLimits.{u, v} f) (hg : PreservesSmallLimits.{u, v} g) :
    PreservesSmallLimits.{u, v} (f ≫ g) :=
  fun {K} _ q hq ↦
    (congrArg (IsLimitDiagram (K := K)) (Category.assoc q f g)).mp (hg (q ≫ f) (hf q hq))

theorem preservesSmallLimits_iff_of_areHomotopic {B C : SSet.{v}} [C.Quasicategory]
    {f g : B ⟶ C} (h : AreHomotopic f g) :
    PreservesSmallLimits.{u, v} f ↔ PreservesSmallLimits.{u, v} g :=
  ⟨fun hf _ _ q hq ↦ (isLimitDiagram_iff_of_areHomotopic (h.comp_left q)).1 (hf q hq),
    fun hg _ _ q hq ↦ (isLimitDiagram_iff_of_areHomotopic (h.comp_left q)).2 (hg q hq)⟩

theorem PreservesSmallLimits.of_categoricalEquivalences {B C : SSet.{v}}
    [B.Quasicategory] [C.Quasicategory] {e : B ⟶ C} (he : SSet.categoricalEquivalences e) :
    PreservesSmallLimits.{u, v} e :=
  fun {_} _ q hq ↦ (isLimitDiagram_comp_iff_of_categoricalEquivalences he q).2 hq

/-- **HTT Proposition 5.2.3.5 (small-limit specialization).** Every right adjoint functor between
quasicategories preserves all `u`-small limits. -/
theorem PreservesSmallLimits.of_isQuasicategoryLeftAdjoint {B C : SSet.{v}}
    {f : B ⟶ C} {g : C ⟶ B} (hAdj : IsQuasicategoryLeftAdjoint f g) :
    PreservesSmallLimits.{u, v} g :=
  fun {_} _ q hq ↦ hAdj.isLimitDiagram_comp q hq

theorem preservesSmallColimits_id (C : SSet.{v}) :
    PresheafAmbient.PreservesSmallColimits.{u, v} (𝟙 C) :=
  fun {K} _ q hq ↦ (congrArg (IsColimitDiagram (K := K)) (Category.comp_id q)).mpr hq

theorem preservesSmallColimits_comp {A B C : SSet.{v}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : PresheafAmbient.PreservesSmallColimits.{u, v} f)
    (hg : PresheafAmbient.PreservesSmallColimits.{u, v} g) :
    PresheafAmbient.PreservesSmallColimits.{u, v} (f ≫ g) :=
  fun {K} _ q hq ↦
    (congrArg (IsColimitDiagram (K := K)) (Category.assoc q f g)).mp (hg (q ≫ f) (hf q hq))

theorem preservesSmallColimits_iff_of_areHomotopic {B C : SSet.{v}} [C.Quasicategory]
    {f g : B ⟶ C} (h : AreHomotopic f g) :
    PresheafAmbient.PreservesSmallColimits.{u, v} f ↔
      PresheafAmbient.PreservesSmallColimits.{u, v} g :=
  ⟨fun hf _ _ q hq ↦ (isColimitDiagram_iff_of_areHomotopic (h.comp_left q)).1 (hf q hq),
    fun hg _ _ q hq ↦ (isColimitDiagram_iff_of_areHomotopic (h.comp_left q)).2 (hg q hq)⟩

theorem preservesSmallColimits_of_categoricalEquivalences {B C : SSet.{v}}
    [B.Quasicategory] [C.Quasicategory] {e : B ⟶ C} (he : SSet.categoricalEquivalences e) :
    PresheafAmbient.PreservesSmallColimits.{u, v} e :=
  fun {_} _ q hq ↦ (isColimitDiagram_comp_iff_of_categoricalEquivalences he q).2 hq

/-- **HTT Proposition 5.2.3.5 (small-colimit specialization).** Every left adjoint functor between
quasicategories preserves all `u`-small colimits. -/
theorem preservesSmallColimits_of_isQuasicategoryLeftAdjoint {B C : SSet.{v}}
    {f : B ⟶ C} {g : C ⟶ B} (hAdj : IsQuasicategoryLeftAdjoint f g) :
    PresheafAmbient.PreservesSmallColimits.{u, v} f :=
  fun {_} _ q hq ↦ hAdj.isColimitDiagram_comp q hq

/-- **HTT Definition 5.4.2.5 (small-shape form).** A functor `G : C ⟶ D` between quasicategories
in `SSet.{v}` is accessible (at smallness universe `u`) if it is `κ`-continuous for some `u`-small
regular cardinal `κ` (`IsSmallKappaContinuous.{v, u, u} G κ`), meaning `C` admits all `u`-small
`κ`-filtered colimits and `G` preserves them. -/
@[expose] def IsAccessibleFunctor {C D : SSet.{v}} (G : C ⟶ D) : Prop :=
  ∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{v, u, u} G κ

/-- `IsSmallKappaContinuous.{v, u, u}` agrees identically with `IsKappaContinuousOfSize.{u, v}`. -/
theorem isSmallKappaContinuous_iff_isKappaContinuousOfSize {C D : SSet.{v}} (F : C ⟶ D)
    (κ : Cardinal.{u}) :
    IsSmallKappaContinuous.{v, u, u} F κ ↔ IsKappaContinuousOfSize.{u, v} F κ :=
  ⟨fun h ↦ ⟨h.domain.quasicategory, h.codomain, h.domain.isRegular,
      fun hK d ↦ h.domain.exists_colimit hK d, fun hK c hc ↦ h.preserves_colimit hK c hc⟩,
    fun h ↦ ⟨⟨h.sourceQuasicategory, h.isRegular, fun hK p ↦ h.exists_colimit hK p⟩,
      h.targetQuasicategory, fun hK c hc ↦ h.preserves_colimit hK c hc⟩⟩

private theorem hasSmallKappaFilteredColimits_of_le {C : SSet.{v}} {κ τ : Cardinal.{u}}
    (hC : HasSmallKappaFilteredColimits.{v, u, u} C κ) (hτ : τ.IsRegular) (h : κ ≤ τ) :
    HasSmallKappaFilteredColimits.{v, u, u} C τ where
  quasicategory := hC.quasicategory
  isRegular := hτ
  exists_colimit hK p := hC.exists_colimit (hK.of_le hC.isRegular h) p

theorem IsSmallKappaContinuous.of_le {C D : SSet.{v}} {F : C ⟶ D} {κ τ : Cardinal.{u}}
    (hF : IsSmallKappaContinuous.{v, u, u} F κ) (hτ : τ.IsRegular) (h : κ ≤ τ) :
    IsSmallKappaContinuous.{v, u, u} F τ where
  domain := hasSmallKappaFilteredColimits_of_le hF.domain hτ h
  codomain := hF.codomain
  preserves_colimit hK c hc := hF.preserves_colimit (hK.of_le hF.domain.isRegular h) c hc

theorem IsSmallKappaContinuous.comp {C D E : SSet.{v}} {κ : Cardinal.{u}}
    {F : C ⟶ D} {G : D ⟶ E}
    (hF : IsSmallKappaContinuous.{v, u, u} F κ)
    (hG : IsSmallKappaContinuous.{v, u, u} G κ) :
    IsSmallKappaContinuous.{v, u, u} (F ≫ G) κ where
  domain := hF.domain
  codomain := hG.codomain
  preserves_colimit {K} _ hK c hc :=
    (congrArg (IsColimitDiagram (K := K)) (Category.assoc c F G)).mp
      (hG.preserves_colimit hK (c ≫ F) (hF.preserves_colimit hK c hc))

theorem IsSmallKappaContinuous.comp_max {C D E : SSet.{v}} {κ τ : Cardinal.{u}}
    {F : C ⟶ D} {G : D ⟶ E}
    (hF : IsSmallKappaContinuous.{v, u, u} F κ)
    (hG : IsSmallKappaContinuous.{v, u, u} G τ) :
    IsSmallKappaContinuous.{v, u, u} (F ≫ G) (max κ τ) := by
  rcases le_total κ τ with h | h
  · rw [max_eq_right h]
    exact (hF.of_le hG.domain.isRegular h).comp hG
  · rw [max_eq_left h]
    exact hF.comp (hG.of_le hF.domain.isRegular h)

theorem IsSmallKappaContinuous.iff_of_areHomotopic {C D : SSet.{v}} [D.Quasicategory]
    {F G : C ⟶ D} {κ : Cardinal.{u}} (h : AreHomotopic F G) :
    IsSmallKappaContinuous.{v, u, u} F κ ↔ IsSmallKappaContinuous.{v, u, u} G κ :=
  ⟨fun hF ↦ ⟨hF.domain, hF.codomain, fun hK c hc ↦
      (isColimitDiagram_iff_of_areHomotopic (h.comp_left c)).1 (hF.preserves_colimit hK c hc)⟩,
    fun hG ↦ ⟨hG.domain, hG.codomain, fun hK c hc ↦
      (isColimitDiagram_iff_of_areHomotopic (h.comp_left c)).2 (hG.preserves_colimit hK c hc)⟩⟩

theorem IsAccessibleFunctor.id_of_hasSmallKappaFilteredColimits {C : SSet.{v}}
    {κ : Cardinal.{u}} (hC : HasSmallKappaFilteredColimits.{v, u, u} C κ) :
    IsAccessibleFunctor.{u, v} (𝟙 C) :=
  ⟨κ, ⟨hC, hC.quasicategory, fun {K} _ _ c hc ↦
    (congrArg (IsColimitDiagram (K := K)) (Category.comp_id c)).mpr hc⟩⟩

theorem IsAccessibleFunctor.id_of_isPresentable {C : SSet.{v}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, v} C) :
    IsAccessibleFunctor.{u, v} (𝟙 C) :=
  ⟨Cardinal.aleph0.{u}, ⟨⟨inferInstance, Cardinal.isRegular_aleph0, fun _ p ↦ hC.2 p⟩,
    inferInstance, fun {K} _ _ c hc ↦
      (congrArg (IsColimitDiagram (K := K)) (Category.comp_id c)).mpr hc⟩⟩

theorem IsAccessibleFunctor.comp {C D E : SSet.{v}} {F : C ⟶ D} {G : D ⟶ E}
    (hF : IsAccessibleFunctor.{u, v} F) (hG : IsAccessibleFunctor.{u, v} G) :
    IsAccessibleFunctor.{u, v} (F ≫ G) := by
  obtain ⟨κ, hκ⟩ := hF
  obtain ⟨τ, hτ⟩ := hG
  exact ⟨max κ τ, hκ.comp_max hτ⟩

theorem isAccessibleFunctor_iff_of_areHomotopic {C D : SSet.{v}} [D.Quasicategory]
    {F G : C ⟶ D} (h : AreHomotopic F G) :
    IsAccessibleFunctor.{u, v} F ↔ IsAccessibleFunctor.{u, v} G :=
  exists_congr fun _ ↦ IsSmallKappaContinuous.iff_of_areHomotopic h

theorem IsAccessibleFunctor.of_categoricalEquivalences {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] {e : C ⟶ D} (he : SSet.categoricalEquivalences e)
    (hC : IsPresentableQuasicategory.{u, v} C) :
    IsAccessibleFunctor.{u, v} e :=
  ⟨Cardinal.aleph0.{u}, ⟨⟨inferInstance, Cardinal.isRegular_aleph0, fun _ p ↦ hC.2 p⟩,
    inferInstance, fun _ c hc ↦ (isColimitDiagram_comp_iff_of_categoricalEquivalences he c).2 hc⟩⟩

theorem IsAccessibleFunctor.of_preservesSmallColimits {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D}
    (hC : IsPresentableQuasicategory.{u, v} C)
    (hF : PresheafAmbient.PreservesSmallColimits.{u, v} F) :
    IsAccessibleFunctor.{u, v} F :=
  ⟨Cardinal.aleph0.{u}, ⟨⟨inferInstance, Cardinal.isRegular_aleph0, fun _ p ↦ hC.2 p⟩,
    inferInstance, fun _ c hc ↦ hF c hc⟩⟩

private theorem preservesSmallColimits_eqToHom {A B : SSet.{w}} (h : A = B) :
    PresheafAmbient.PreservesSmallColimits.{u, w} (eqToHom h) := by
  subst h
  exact preservesSmallColimits_id A

private theorem preservesSmallLimits_eqToHom {A B : SSet.{w}} (h : A = B) :
    PreservesSmallLimits.{u, w} (eqToHom h) := by
  subst h
  exact PreservesSmallLimits.id A

private theorem isAccessibleFunctor_eqToHom {A B : SSet.{w}} [A.Quasicategory]
    (h : A = B) (hA : IsPresentableQuasicategory.{u, w} A) :
    IsAccessibleFunctor.{u, w} (eqToHom h) := by
  subst h
  exact IsAccessibleFunctor.id_of_isPresentable hA

private theorem preservesSmallColimits_conj_eqToHom {A A' B B' : SSet.{w}}
    (hA : A' = A) (hB : B = B') (F : A ⟶ B) :
    PresheafAmbient.PreservesSmallColimits.{u, w} (eqToHom hA ≫ F ≫ eqToHom hB) ↔
      PresheafAmbient.PreservesSmallColimits.{u, w} F := by
  subst hA hB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem preservesSmallLimits_conj_eqToHom {A A' B B' : SSet.{w}}
    (hA : A' = A) (hB : B = B') (F : A ⟶ B) :
    PreservesSmallLimits.{u, w} (eqToHom hA ≫ F ≫ eqToHom hB) ↔
      PreservesSmallLimits.{u, w} F := by
  subst hA hB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem isAccessibleFunctor_conj_eqToHom {A A' B B' : SSet.{w}}
    (hA : A' = A) (hB : B = B') (F : A ⟶ B) :
    IsAccessibleFunctor.{u, w} (eqToHom hA ≫ F ≫ eqToHom hB) ↔
      IsAccessibleFunctor.{u, w} F := by
  subst hA hB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-! ### Section 2: Vertices, edges, 2-simplices, and equivalences in `catInfinity` -/

/-- The quasicategory represented by a vertex `x : Δ[0] ⟶ catInfinity.{w}`. -/
abbrev catInfinityVertex (x : (Δ[0] : SSet.{w + 1}) ⟶ catInfinity.{w}) :
    SmallQuasicategory.{w} :=
  catInfinity.vertexEquiv (SSet.yonedaEquiv x)

/-- The source quasicategory of an edge `e : Δ[1] ⟶ catInfinity.{w}`. -/
abbrev catInfinityEdgeSource (e : (Δ[1] : SSet.{w + 1}) ⟶ catInfinity.{w}) :
    SmallQuasicategory.{w} :=
  catInfinityVertex (edgeEndpointPoint e 0)

/-- The target quasicategory of an edge `e : Δ[1] ⟶ catInfinity.{w}`. -/
abbrev catInfinityEdgeTarget (e : (Δ[1] : SSet.{w + 1}) ⟶ catInfinity.{w}) :
    SmallQuasicategory.{w} :=
  catInfinityVertex (edgeEndpointPoint e 1)

private def catInfinityEdgeAsNerveEdge (e : (Δ[1] : SSet.{w + 1}) ⟶ catInfinity.{w}) :
    CoherentNerveEdge (C := catInfinitySimplicial.{w})
      (catInfinityEdgeSource e) (catInfinityEdgeTarget e) :=
  ⟨e, by
    constructor
    · change catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)) = _
      rw [← edgeEndpointPoint_zero e]
    · change catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e)) = _
      rw [← edgeEndpointPoint_one e]⟩

/-- The functor `C ⟶ D` represented by an edge `e : Δ[1] ⟶ catInfinity.{w}`. -/
def catInfinityEdgeFunctor (e : (Δ[1] : SSet.{w + 1}) ⟶ catInfinity.{w}) :
    (catInfinityEdgeSource e).1 ⟶ (catInfinityEdgeTarget e).1 :=
  catInfinity.edgeEquiv (catInfinityEdgeSource e) (catInfinityEdgeTarget e)
    (catInfinityEdgeAsNerveEdge e)

private theorem yonedaEquiv_δ_comp {X : SSet.{w}} {n : ℕ} (i : Fin (n + 2))
    (f : (Δ[n + 1] : SSet.{w}) ⟶ X) :
    SSet.yonedaEquiv (stdSimplex.δ i ≫ f) = X.δ i (SSet.yonedaEquiv f) := by
  change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ i) ≫ f) = _
  rw [← SSet.yonedaEquiv_naturality]
  rfl

private theorem yonedaEquiv_const_one {X : SSet.{w}} (x : X _⦋0⦌) :
    SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{w}) ⟶ X) = (Edge.id x).edge := by
  have h1 : (SSet.const x : (Δ[1] : SSet.{w}) ⟶ X) =
      stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ SSet.yonedaEquiv.symm x := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  rw [h1, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
  rfl

private theorem catInfinityEdgeSource_yonedaSymm {x y : catInfinity.{w} _⦋0⦌}
    (e : catInfinity.{w}.Edge x y) :
    catInfinityEdgeSource (SSet.yonedaEquiv.symm e.edge) = catInfinity.vertexEquiv x := by
  change catInfinity.vertexEquiv (SSet.yonedaEquiv (edgeEndpointPoint _ 0)) = _
  rw [edgeEndpointPoint_zero, yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  exact congrArg catInfinity.vertexEquiv e.src_eq

private theorem catInfinityEdgeTarget_yonedaSymm {x y : catInfinity.{w} _⦋0⦌}
    (e : catInfinity.{w}.Edge x y) :
    catInfinityEdgeTarget (SSet.yonedaEquiv.symm e.edge) = catInfinity.vertexEquiv y := by
  change catInfinity.vertexEquiv (SSet.yonedaEquiv (edgeEndpointPoint _ 1)) = _
  rw [edgeEndpointPoint_one, yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  exact congrArg catInfinity.vertexEquiv e.tgt_eq

private theorem catInfinityEdgeFunctor_eq_of_edgeEquiv {C D : SmallQuasicategory.{w}}
    {e : (Δ[1] : SSet.{w + 1}) ⟶ catInfinity.{w}} {F : C.1 ⟶ D.1}
    (he : e = ((catInfinity.edgeEquiv C D).symm F).val) :
    ∃ (hC : catInfinityEdgeSource e = C) (hD : catInfinityEdgeTarget e = D),
      catInfinityEdgeFunctor e =
        eqToHom (congrArg Subtype.val hC) ≫ F ≫
          eqToHom (congrArg Subtype.val hD.symm) := by
  let e' := (catInfinity.edgeEquiv C D).symm F
  have hC : catInfinityEdgeSource e = C := by
    subst he
    exact (congrArg (fun m ↦ catInfinity.vertexEquiv (SSet.yonedaEquiv m))
      (edgeEndpointPoint_zero e'.val)).trans e'.property.1
  have hD : catInfinityEdgeTarget e = D := by
    subst he
    exact (congrArg (fun m ↦ catInfinity.vertexEquiv (SSet.yonedaEquiv m))
      (edgeEndpointPoint_one e'.val)).trans e'.property.2
  refine ⟨hC, hD, ?_⟩
  subst hC hD
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have hSub : catInfinityEdgeAsNerveEdge e = e' := Subtype.ext he
  unfold catInfinityEdgeFunctor
  rw [hSub]
  exact (catInfinity.edgeEquiv _ _).apply_symm_apply F

set_option backward.isDefEq.respectTransparency false in
/-- A degenerate edge in `catInfinity` represents the identity functor of its vertex. -/
theorem catInfinityEdgeFunctor_const (x : catInfinity.{w} _⦋0⦌) :
    ∃ (h0 : catInfinityEdgeSource (SSet.const x : (Δ[1] : SSet.{w + 1}) ⟶ catInfinity.{w}) =
        catInfinity.vertexEquiv x)
      (h1 : catInfinityEdgeTarget (SSet.const x : (Δ[1] : SSet.{w + 1}) ⟶ catInfinity.{w}) =
        catInfinity.vertexEquiv x),
      catInfinityEdgeFunctor (SSet.const x : (Δ[1] : SSet.{w + 1}) ⟶ catInfinity.{w}) =
        eqToHom (congrArg Subtype.val (h0.trans h1.symm)) := by
  let C := catInfinity.vertexEquiv x
  let e : (Δ[1] : SSet.{w + 1}) ⟶ catInfinity.{w} := SSet.const x
  have h0 : catInfinityEdgeSource e = C := by
    change catInfinity.vertexEquiv (SSet.yonedaEquiv (edgeEndpointPoint (SSet.const x) 0)) = C
    rw [edgeEndpointPoint_zero, SSet.comp_const, SSet.yonedaEquiv_const]
  have h1 : catInfinityEdgeTarget e = C := by
    change catInfinity.vertexEquiv (SSet.yonedaEquiv (edgeEndpointPoint (SSet.const x) 1)) = C
    rw [edgeEndpointPoint_one, SSet.comp_const, SSet.yonedaEquiv_const]
  refine ⟨h0, h1, ?_⟩
  have heEq : e = ((catInfinity.edgeEquiv C C).symm (𝟙 C.1)).val := by
    apply SSet.yonedaEquiv.injective
    have hNode0 : (SSet.yonedaEquiv e).obj coherentIntervalSource = C := by
      rw [← coherentNerveEdge_source]
      change catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ e)) = C
      rw [← edgeEndpointPoint_zero]; exact h0
    have hNode1 : (SSet.yonedaEquiv e).obj coherentIntervalTarget = C := by
      rw [← coherentNerveEdge_target]
      change catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ e)) = C
      rw [← edgeEndpointPoint_one]; exact h1
    let ne : CoherentNerveEdge (C := catInfinitySimplicial.{w}) C C :=
      ⟨e, by rw [coherentNerveEdge_source]; exact hNode0,
        by rw [coherentNerveEdge_target]; exact hNode1⟩
    suffices hne : catInfinity.edgeEquiv C C ne = 𝟙 C.1 by
      have hInv := (Equiv.eq_symm_apply (catInfinity.edgeEquiv C C)).2 hne
      exact congrArg (fun t ↦ SSet.yonedaEquiv t.val) hInv
    change (catInfinity.homVertexEquiv C C)
      (coherentNerveEdgeEquiv (C := catInfinitySimplicial.{w}) C C ne) = 𝟙 C.1
    apply (catInfinity.homVertexEquiv C C).symm.injective
    rw [Equiv.symm_apply_apply]
    have hIdVert : (catInfinity.homVertexEquiv C C).symm (𝟙 C.1) =
        SSet.unitHomEquiv _ (eId SSet.{w + 1} C) := by
      change SSet.unitHomEquiv _ (catInfinity.homPointEquiv C C (𝟙 C.1)) = _
      rw [catInfinity.homPointEquiv_id]
    rw [hIdVert, coherentNerveEdgeEquiv_apply]
    congr 1
    have hConst : SSet.yonedaEquiv e =
        cosimplicialThickening.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫
          SSet.yonedaEquiv (SSet.yonedaEquiv.symm x) := by
      have hConstMap : e = stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫
          SSet.yonedaEquiv.symm x := by
        rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
      rw [hConstMap, ← SSet.yonedaEquiv_naturality]
      rfl
    have hMapEq : RightMappingComparison.homMap (SSet.yonedaEquiv e)
        ((coherentNerveEdge_source ne.val).symm.trans ne.property.1)
        ((coherentNerveEdge_target ne.val).symm.trans ne.property.2) =
        coherentIntervalPathIso.inv ≫ eId SSet.{w + 1} C := by
      have hPt0 : (SSet.yonedaEquiv (SSet.yonedaEquiv.symm x)).obj
          (SimplicialThickening.mk (ULift.up (0 : Fin 1))) = C := by
        rw [Equiv.apply_symm_apply]
        exact (coherentNerveVertexEquiv_eval x).symm
      have hConst1 := RightMappingComparison.homMap_comp
        (F := cosimplicialThickening.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
        (G := SSet.yonedaEquiv (SSet.yonedaEquiv.symm x))
        (H := SSet.yonedaEquiv e) hConst.symm rfl rfl hPt0 hPt0
        ((coherentNerveEdge_source ne.val).symm.trans ne.property.1)
        ((coherentNerveEdge_target ne.val).symm.trans ne.property.2)
      rw [← hConst1]
      have hHom0 :
          RightMappingComparison.homMap
            (cosimplicialThickening.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
            (rfl : (cosimplicialThickening.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).obj
              coherentIntervalSource = SimplicialThickening.mk (ULift.up (0 : Fin 1)))
            (rfl : (cosimplicialThickening.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).obj
              coherentIntervalTarget = SimplicialThickening.mk (ULift.up (0 : Fin 1))) =
          coherentIntervalPathIso.inv ≫
            eId SSet.{w + 1} (SimplicialThickening.mk (ULift.up (0 : Fin 1))) := by
        let : Subsingleton (SimplicialThickening.Path
            ((cosimplicialThickening.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).obj
              coherentIntervalSource).as
            ((cosimplicialThickening.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).obj
              coherentIntervalTarget).as) :=
          SimplicialThickening.Path.subsingleton_of_forall_not_lt fun ⟨i⟩ h₀ _ ↦ by
            fin_cases i; exact lt_irrefl _ h₀
        apply SimplicialThickening.hom_ext_of_subsingleton
      rw [hHom0, Category.assoc]
      congr 1
      unfold RightMappingComparison.homMap
      have hMapId := (SSet.yonedaEquiv (SSet.yonedaEquiv.symm x)).map_id
        (SimplicialThickening.mk (ULift.up (0 : Fin 1)))
      have hCongr : ∀ {X Y : catInfinitySimplicial.{w}} (hXY : X = Y),
          eId SSet.{w + 1} X ≫ eqToHom (congrArg₂ (fun a b : catInfinitySimplicial.{w} ↦
            a ⟶[SSet.{w + 1}] b) hXY hXY) = eId SSet.{w + 1} Y := by
        rintro _ _ rfl; simp
      change (eId SSet.{w + 1} (SimplicialThickening.mk (ULift.up (0 : Fin 1))) ≫
          (SSet.yonedaEquiv (SSet.yonedaEquiv.symm x)).map
            (SimplicialThickening.mk (ULift.up (0 : Fin 1)))
            (SimplicialThickening.mk (ULift.up (0 : Fin 1)))) ≫ _ = _
      rw [hMapId]
      exact hCongr hPt0
    rw [hMapEq, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  obtain ⟨hC, hD, hF⟩ := catInfinityEdgeFunctor_eq_of_edgeEquiv heEq
  refine hF.trans ?_
  rw [Category.id_comp, eqToHom_trans]

private theorem catInfinity_edgeEquiv_symm_id_eq_const (x : catInfinity.{w} _⦋0⦌)
    (X : SmallQuasicategory.{w}) (hx : catInfinity.vertexEquiv x = X) :
    ((catInfinity.edgeEquiv X X).symm (𝟙 X.1)).val =
      (SSet.const x : (Δ[1] : SSet.{w + 1}) ⟶ catInfinity.{w}) := by
  obtain ⟨h0, h1, hF⟩ := catInfinityEdgeFunctor_const x
  have h0X : catInfinityEdgeSource (SSet.const x : (Δ[1] : SSet.{w + 1}) ⟶ catInfinity.{w}) = X :=
    h0.trans hx
  have h1X : catInfinityEdgeTarget (SSet.const x : (Δ[1] : SSet.{w + 1}) ⟶ catInfinity.{w}) = X :=
    h1.trans hx
  let ne : CoherentNerveEdge (C := catInfinitySimplicial.{w}) X X :=
    ⟨SSet.const x, by
      change catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ SSet.const x)) = X
      rw [← edgeEndpointPoint_zero]; exact h0X,
     by
      change catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ SSet.const x)) = X
      rw [← edgeEndpointPoint_one]; exact h1X⟩
  have hEqNe : catInfinity.edgeEquiv X X ne = 𝟙 X.1 := by
    have hF' : catInfinityEdgeFunctor (SSet.const x) =
        eqToHom (congrArg Subtype.val (h0X.trans h1X.symm)) := hF
    have hSub : ∀ {A B : SmallQuasicategory.{w}} (hA : A = X) (hB : B = X)
        (m : CoherentNerveEdge (C := catInfinitySimplicial.{w}) A B) (hm : m.val = ne.val),
        catInfinity.edgeEquiv A B m = eqToHom (congrArg Subtype.val (hA.trans hB.symm)) →
          catInfinity.edgeEquiv X X ne = 𝟙 X.1 := by
      rintro _ _ rfl rfl m hm hEq
      have : m = ne := Subtype.ext hm
      rw [← this, hEq]
      simp
    exact hSub h0X h1X (catInfinityEdgeAsNerveEdge (SSet.const x)) rfl hF'
  exact congrArg Subtype.val ((Equiv.eq_symm_apply (catInfinity.edgeEquiv X X)).2 hEqNe).symm

private theorem areHomotopic_uliftFunctor_map_iff {A B : SSet.{w}} [B.Quasicategory]
    {f g : A ⟶ B} :
    AreHomotopic ((SSet.uliftFunctor.{w + 1, w}).map f) ((SSet.uliftFunctor.{w + 1, w}).map g) ↔
      AreHomotopic f g := by
  let L := SSet.uliftFunctor.{w + 1, w}
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{w, w + 1}
  let J := SSet.coherentIso.{w}
  let : (L.obj B).Quasicategory := (quasicategory_ulift_iff B).2 inferInstance
  let : J.KanComplex := coherentIso_kanComplex
  let : (L.obj J).KanComplex := (kanComplex_ulift_iff J).2 inferInstance
  constructor
  · intro h
    obtain ⟨H, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
      ((isWeaklyContractible_ulift_iff J).2 coherentIso_isWeaklyContractible)
      (x := ULift.up SSet.coherentIso.x₀) (y := ULift.up SSet.coherentIso.x₁)
      (fun hxy ↦ coherentIso_x₀_ne_x₁ (congrArg ULift.down hxy))
      (L.map f) (L.map g)).1 h
    let μ : L.obj A ⊗ L.obj J ≅ L.obj (A ⊗ J) := Functor.Monoidal.μIso L A J
    let H₀ : A ⊗ J ⟶ B := ff.preimage (μ.inv ≫ H)
    have hEnd (x : J _⦋0⦌) :
        L.map (CartesianMonoidalCategory.lift (𝟙 A) (SSet.const x) ≫ H₀) =
          CartesianMonoidalCategory.lift (𝟙 (L.obj A))
            (SSet.const (ULift.up x : (L.obj J) _⦋0⦌)) ≫ H := by
      rw [Functor.map_comp, ff.map_preimage, ← Category.assoc]
      congr 1
    refine (areHomotopic_iff_exists_contractibleKanCylinder_hom
      coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ f g).2 ⟨H₀, ?_, ?_⟩
    · exact ff.map_injective ((hEnd SSet.coherentIso.x₀).trans h₀)
    · exact ff.map_injective ((hEnd SSet.coherentIso.x₁).trans h₁)
  · exact areHomotopic_uliftFunctor_map.{w, w + 1}

/-- Every 2-simplex `σ : Δ[2] ⟶ catInfinity.{w}` witnesses a homotopy `h ~ f ≫ g` between its
long edge functor `h` (`d₁`) and the composite of its two short edge functors `f` (`d₂`) and
`g` (`d₀`). -/
theorem catInfinity_twoSimplex_areHomotopic
    {C₀ C₁ C₂ : SmallQuasicategory.{w}}
    {f : C₀.1 ⟶ C₁.1} {g : C₁.1 ⟶ C₂.1} {h : C₀.1 ⟶ C₂.1}
    (σ : (Δ[2] : SSet.{w + 1}) ⟶ catInfinity.{w})
    (hf : stdSimplex.δ (2 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv C₀ C₁).symm f).val)
    (hg : stdSimplex.δ (0 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv C₁ C₂).symm g).val)
    (hh : stdSimplex.δ (1 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv C₀ C₂).symm h).val) :
    AreHomotopic h (f ≫ g) := by
  let b : (∂Δ[2] : SSet.{w + 1}) ⟶ catInfinity.{w} := (boundary 2).ι ≫ σ
  have hFace (i : Fin 3) : boundary.ι i ≫ b = stdSimplex.δ i ≫ σ := by
    dsimp only [b]
    rw [← Category.assoc, boundary.ι_ι]
  obtain ⟨e, he⟩ := (catInfinity.exists_twoSimplex_iff b
    ((hFace 2).trans hf) ((hFace 0).trans hg) ((hFace 1).trans hh)).1 ⟨σ, rfl⟩
  let : C₀.1.Quasicategory := C₀.2
  let : C₂.1.Quasicategory := C₂.2
  let : (catInfinity.lift C₂).Quasicategory := (quasicategory_ulift_iff C₂.1).2 C₂.2
  have hIsoClass : SSet.functionSpaceIsoClass ((SSet.uliftFunctor.{w + 1, w}).map h) =
      SSet.functionSpaceIsoClass ((SSet.uliftFunctor.{w + 1, w}).map (f ≫ g)) :=
    Quot.sound ⟨@asIso _ _ _ _ (HomotopyCategory.homMk e) he⟩
  exact (areHomotopic_uliftFunctor_map_iff.{w}).1
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hIsoClass)

/-- Factor any simplex `β : k ⟶ ⦋m + 1⦌` missing a vertex `j : Fin (m + 2)` through `δ j`. -/
private def simplexFactorMissing {k : SimplexCategory} {m : ℕ} (β : k ⟶ ⦋m + 1⦌)
    (j : Fin (m + 2)) (hj : ∀ a : Fin (k.len + 1), β.toOrderHom a ≠ j) :
    k ⟶ ⦋m⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun a ↦ (Fin.exists_succAbove_eq (hj a)).choose,
     fun a₁ a₂ h ↦ by
       rw [← Fin.succAbove_le_succAbove_iff (p := j)]
       rw [(Fin.exists_succAbove_eq (hj a₁)).choose_spec,
         (Fin.exists_succAbove_eq (hj a₂)).choose_spec]
       exact β.toOrderHom.monotone h⟩

private theorem simplexFactorMissing_comp_δ {k : SimplexCategory} {m : ℕ} (β : k ⟶ ⦋m + 1⦌)
    (j : Fin (m + 2)) (hj : ∀ a : Fin (k.len + 1), β.toOrderHom a ≠ j) :
    simplexFactorMissing β j hj ≫ SimplexCategory.δ j = β := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a
  exact (Fin.exists_succAbove_eq (hj a)).choose_spec

private theorem boundary2FaceExists {n : SimplexCategory} (s : (∂Δ[2] : SSet.{w}).obj (op n)) :
    ∃ (i : Fin 3) (α : n ⟶ ⦋1⦌), α ≫ SimplexCategory.δ i = stdSimplex.objEquiv s.1 := by
  obtain ⟨i, hi⟩ := (SSet.mem_boundary_iff_notMem_range s.1).1 s.2
  have hj : ∀ a : Fin (n.len + 1), (stdSimplex.objEquiv s.1).toOrderHom a ≠ i :=
    fun a h ↦ hi ⟨a, h⟩
  exact ⟨i, simplexFactorMissing (stdSimplex.objEquiv s.1) i hj,
    simplexFactorMissing_comp_δ _ i hj⟩

private def boundary2FaceIdx {n : SimplexCategory} (s : (∂Δ[2] : SSet.{w}).obj (op n)) : Fin 3 :=
  (boundary2FaceExists s).choose

private def boundary2FaceLift {n : SimplexCategory} (s : (∂Δ[2] : SSet.{w}).obj (op n)) :
    n ⟶ ⦋1⦌ :=
  (boundary2FaceExists s).choose_spec.choose

private theorem boundary2FaceLift_spec {n : SimplexCategory} (s : (∂Δ[2] : SSet.{w}).obj (op n)) :
    boundary2FaceLift s ≫ SimplexCategory.δ (boundary2FaceIdx s) = stdSimplex.objEquiv s.1 :=
  (boundary2FaceExists s).choose_spec.choose_spec

/-- Helper: construct a map `∂Δ[2] ⟶ X` from three edges `e₀, e₁, e₂ : Δ[1] ⟶ X` whose vertices
agree on the three corners of `∂Δ[2]`. -/
private def boundary2Desc {X : SSet.{w}} (e0 e1 e2 : (Δ[1] : SSet.{w}) ⟶ X)
    (h01 : stdSimplex.δ (0 : Fin 2) ≫ e2 = stdSimplex.δ (1 : Fin 2) ≫ e0)
    (h02 : stdSimplex.δ (1 : Fin 2) ≫ e2 = stdSimplex.δ (1 : Fin 2) ≫ e1)
    (h12 : stdSimplex.δ (0 : Fin 2) ≫ e0 = stdSimplex.δ (0 : Fin 2) ≫ e1) :
    (∂Δ[2] : SSet.{w}) ⟶ X := by
  let face : Fin 3 → ((Δ[1] : SSet.{w}) ⟶ X) := ![e0, e1, e2]
  have hEval0 {n : SimplexCategory} (k : Fin 3) (γ : n ⟶ ⦋1⦌) (hγ : ∀ a, γ.toOrderHom a = 0) :
      (face k).app (op n) (stdSimplex.objEquiv.symm γ) =
        (stdSimplex.map (SimplexCategory.const n ⦋0⦌ 0) ≫ stdSimplex.δ (1 : Fin 2) ≫ face k).app
          (op n) (stdSimplex.objEquiv.symm (𝟙 n)) := by
    have hEq : γ = SimplexCategory.const n ⦋0⦌ 0 ≫ SimplexCategory.δ (1 : Fin 2) := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a; rw [hγ a]; rfl
    rw [hEq]; rfl
  have hEval1 {n : SimplexCategory} (k : Fin 3) (γ : n ⟶ ⦋1⦌) (hγ : ∀ a, γ.toOrderHom a = 1) :
      (face k).app (op n) (stdSimplex.objEquiv.symm γ) =
        (stdSimplex.map (SimplexCategory.const n ⦋0⦌ 0) ≫ stdSimplex.δ (0 : Fin 2) ≫ face k).app
          (op n) (stdSimplex.objEquiv.symm (𝟙 n)) := by
    have hEq : γ = SimplexCategory.const n ⦋0⦌ 0 ≫ SimplexCategory.δ (0 : Fin 2) := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a; rw [hγ a]; rfl
    rw [hEq]; rfl
  have hFaceMatch : ∀ {n : SimplexCategory} (i j : Fin 3) (α β : n ⟶ ⦋1⦌),
      α ≫ SimplexCategory.δ i = β ≫ SimplexCategory.δ j →
      (face i).app (op n) (stdSimplex.objEquiv.symm α) =
        (face j).app (op n) (stdSimplex.objEquiv.symm β) := by
    intro n i j α β hEq
    by_cases hij : i = j
    · subst hij
      have hαβ : α = β := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a
        exact Fin.succAbove_right_injective
          (congrArg (fun f : n ⟶ ⦋2⦌ ↦ f.toOrderHom a) hEq)
      rw [hαβ]
    · have hPt (a : Fin (n.len + 1)) :
          i.succAbove (α.toOrderHom a) = j.succAbove (β.toOrderHom a) :=
        congrArg (fun f : n ⟶ ⦋2⦌ ↦ f.toOrderHom a) hEq
      have hCheck (v w : Fin 2)
          (h : ∀ x y : Fin 2, i.succAbove x = j.succAbove y → x = v ∧ y = w) :
          (∀ a, α.toOrderHom a = v) ∧ (∀ a, β.toOrderHom a = w) :=
        ⟨fun a ↦ (h _ _ (hPt a)).1, fun a ↦ (h _ _ (hPt a)).2⟩
      fin_cases i <;> fin_cases j <;> simp at hij
      · obtain ⟨hα, hβ⟩ := hCheck 1 1 (by decide)
        change (face 0).app (op n) (stdSimplex.objEquiv.symm α) =
          (face 1).app (op n) (stdSimplex.objEquiv.symm β)
        rw [hEval1 0 α hα, hEval1 1 β hβ]; change (stdSimplex.map _ ≫ stdSimplex.δ 0 ≫ e0).app _ _ =
          (stdSimplex.map _ ≫ stdSimplex.δ 0 ≫ e1).app _ _; rw [h12]
      · obtain ⟨hα, hβ⟩ := hCheck 0 1 (by decide)
        change (face 0).app (op n) (stdSimplex.objEquiv.symm α) =
          (face 2).app (op n) (stdSimplex.objEquiv.symm β)
        rw [hEval0 0 α hα, hEval1 2 β hβ]; change (stdSimplex.map _ ≫ stdSimplex.δ 1 ≫ e0).app _ _ =
          (stdSimplex.map _ ≫ stdSimplex.δ 0 ≫ e2).app _ _; rw [h01]
      · obtain ⟨hα, hβ⟩ := hCheck 1 1 (by decide)
        change (face 1).app (op n) (stdSimplex.objEquiv.symm α) =
          (face 0).app (op n) (stdSimplex.objEquiv.symm β)
        rw [hEval1 1 α hα, hEval1 0 β hβ]; change (stdSimplex.map _ ≫ stdSimplex.δ 0 ≫ e1).app _ _ =
          (stdSimplex.map _ ≫ stdSimplex.δ 0 ≫ e0).app _ _; rw [h12]
      · obtain ⟨hα, hβ⟩ := hCheck 0 0 (by decide)
        change (face 1).app (op n) (stdSimplex.objEquiv.symm α) =
          (face 2).app (op n) (stdSimplex.objEquiv.symm β)
        rw [hEval0 1 α hα, hEval0 2 β hβ]; change (stdSimplex.map _ ≫ stdSimplex.δ 1 ≫ e1).app _ _ =
          (stdSimplex.map _ ≫ stdSimplex.δ 1 ≫ e2).app _ _; rw [h02]
      · obtain ⟨hα, hβ⟩ := hCheck 1 0 (by decide)
        change (face 2).app (op n) (stdSimplex.objEquiv.symm α) =
          (face 0).app (op n) (stdSimplex.objEquiv.symm β)
        rw [hEval1 2 α hα, hEval0 0 β hβ]; change (stdSimplex.map _ ≫ stdSimplex.δ 0 ≫ e2).app _ _ =
          (stdSimplex.map _ ≫ stdSimplex.δ 1 ≫ e0).app _ _; rw [h01]
      · obtain ⟨hα, hβ⟩ := hCheck 0 0 (by decide)
        change (face 2).app (op n) (stdSimplex.objEquiv.symm α) =
          (face 1).app (op n) (stdSimplex.objEquiv.symm β)
        rw [hEval0 2 α hα, hEval0 1 β hβ]; change (stdSimplex.map _ ≫ stdSimplex.δ 1 ≫ e2).app _ _ =
          (stdSimplex.map _ ≫ stdSimplex.δ 1 ≫ e1).app _ _; rw [h02]
  refine
    { app := fun d ↦ TypeCat.ofHom fun s ↦
        (face (boundary2FaceIdx s)).app d (stdSimplex.objEquiv.symm (boundary2FaceLift s))
      naturality := fun {d e} f ↦ by
        apply ConcreteCategory.hom_ext; intro s
        let s' := (∂Δ[2] : SSet.{w}).map f s
        change (face (boundary2FaceIdx s')).app e (stdSimplex.objEquiv.symm (boundary2FaceLift s')) =
          X.map f ((face (boundary2FaceIdx s)).app d (stdSimplex.objEquiv.symm (boundary2FaceLift s)))
        rw [← NatTrans.naturality_apply (face (boundary2FaceIdx s)) f
          (stdSimplex.objEquiv.symm (boundary2FaceLift s))]
        have hMapStd : (Δ[1] : SSet.{w}).map f (stdSimplex.objEquiv.symm (boundary2FaceLift s)) =
            stdSimplex.objEquiv.symm (f.unop ≫ boundary2FaceLift s) := rfl
        rw [hMapStd]
        apply hFaceMatch (boundary2FaceIdx s') (boundary2FaceIdx s)
          (boundary2FaceLift s') (f.unop ≫ boundary2FaceLift s)
        rw [Category.assoc, boundary2FaceLift_spec s, boundary2FaceLift_spec s']
        rfl }

private theorem boundary2Desc_ι {X : SSet.{w}} (e0 e1 e2 : (Δ[1] : SSet.{w}) ⟶ X)
    (h01 : stdSimplex.δ (0 : Fin 2) ≫ e2 = stdSimplex.δ (1 : Fin 2) ≫ e0)
    (h02 : stdSimplex.δ (1 : Fin 2) ≫ e2 = stdSimplex.δ (1 : Fin 2) ≫ e1)
    (h12 : stdSimplex.δ (0 : Fin 2) ≫ e0 = stdSimplex.δ (0 : Fin 2) ≫ e1) (k : Fin 3) :
    boundary.ι k ≫ boundary2Desc e0 e1 e2 h01 h02 h12 = ![e0, e1, e2] k := by
  apply SSet.yonedaEquiv.injective
  let id1 : (Δ[1] : SSet.{w}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  let s : (∂Δ[2] : SSet.{w}) _⦋1⦌ := (boundary.ι k).app (op ⦋1⦌) id1
  have hs : stdSimplex.objEquiv s.1 = SimplexCategory.δ k := by
    change stdSimplex.objEquiv (((boundary.ι k ≫ (boundary 2).ι).app (op ⦋1⦌)) id1) = _
    rw [boundary.ι_ι]; rfl
  have hEq : boundary2FaceLift s ≫ SimplexCategory.δ (boundary2FaceIdx s) =
      𝟙 ⦋1⦌ ≫ SimplexCategory.δ k := by
    rw [boundary2FaceLift_spec s, hs, Category.id_comp]
  have hik : boundary2FaceIdx s = k := by
    by_contra hne
    have h0 : k.succAbove 0 ≠ boundary2FaceIdx s := by
      have h' : k.succAbove 0 = (boundary2FaceIdx s).succAbove ((boundary2FaceLift s).toOrderHom 0) :=
        congrArg (fun f : ⦋1⦌ ⟶ ⦋2⦌ ↦ f.toOrderHom 0) hEq.symm
      rw [h']; exact Fin.succAbove_ne _ _
    have h1 : k.succAbove 1 ≠ boundary2FaceIdx s := by
      have h' : k.succAbove 1 = (boundary2FaceIdx s).succAbove ((boundary2FaceLift s).toOrderHom 1) :=
        congrArg (fun f : ⦋1⦌ ⟶ ⦋2⦌ ↦ f.toOrderHom 1) hEq.symm
      rw [h']; exact Fin.succAbove_ne _ _
    generalize boundary2FaceIdx s = i at h0 h1 hne
    revert h0 h1 hne
    fin_cases i <;> fin_cases k <;> decide
  have hα : boundary2FaceLift s = 𝟙 ⦋1⦌ := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a
    rw [hik] at hEq
    exact Fin.succAbove_right_injective (congrArg (fun f : ⦋1⦌ ⟶ ⦋2⦌ ↦ f.toOrderHom a) hEq)
  change (![e0, e1, e2] (boundary2FaceIdx s)).app (op ⦋1⦌)
      (stdSimplex.objEquiv.symm (boundary2FaceLift s)) =
    (![e0, e1, e2] k).app (op ⦋1⦌) id1
  rw [hik, hα]

/-- Two edges in `catInfinity.{w}` with the same endpoints that represent the same morphism in
`catInfinity.{w}.HomotopyCategory` represent homotopic functors. -/
theorem catInfinity_areHomotopic_of_homMk_eq {x y : catInfinity.{w} _⦋0⦌}
    (e₁ e₂ : catInfinity.{w}.Edge x y)
    (h : HomotopyCategory.homMk e₁ = HomotopyCategory.homMk e₂) :
    let C := catInfinity.vertexEquiv x
    let D := catInfinity.vertexEquiv y
    let f₁ : C.1 ⟶ D.1 := catInfinity.edgeEquiv C D
      ⟨SSet.yonedaEquiv.symm e₁.edge,
        by rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; exact congrArg _ e₁.src_eq,
        by rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; exact congrArg _ e₁.tgt_eq⟩
    let f₂ : C.1 ⟶ D.1 := catInfinity.edgeEquiv C D
      ⟨SSet.yonedaEquiv.symm e₂.edge,
        by rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; exact congrArg _ e₂.src_eq,
        by rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; exact congrArg _ e₂.tgt_eq⟩
    AreHomotopic f₁ f₂ := by
  intro C D f₁ f₂
  let ne₁ : CoherentNerveEdge (C := catInfinitySimplicial.{w}) C D :=
    ⟨SSet.yonedaEquiv.symm e₁.edge,
      by rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; exact congrArg _ e₁.src_eq,
      by rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; exact congrArg _ e₁.tgt_eq⟩
  let ne₂ : CoherentNerveEdge (C := catInfinitySimplicial.{w}) C D :=
    ⟨SSet.yonedaEquiv.symm e₂.edge,
      by rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; exact congrArg _ e₂.src_eq,
      by rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; exact congrArg _ e₂.tgt_eq⟩
  have maps (p : catInfinity.{w}.Edge x y) :
      (edgeClassComparison catInfinity.{w}).map (SSet.HomotopyCategory.homMk p) =
        Truncated.HomotopyCategory₂.homMk p.toTruncated :=
    Truncated.HomotopyCategory.lift_map_homMk _ _ _ (fun h ↦ h.homotopyCategory₂_fac)
      p.toTruncated
  obtain ⟨t⟩ := Truncated.HomotopyCategory₂.homMk_eq_iff_homotopicL.mp
    ((maps e₁).symm.trans ((congrArg (edgeClassComparison catInfinity.{w}).map h).trans (maps e₂)))
  let cs : Edge.CompStruct e₁ (.id y) e₂ := Edge.CompStruct.ofTruncated t
  let σ : (Δ[2] : SSet.{w + 1}) ⟶ catInfinity.{w} := SSet.yonedaEquiv.symm cs.simplex
  have hδ (i : Fin 3) : stdSimplex.δ i ≫ σ =
      SSet.yonedaEquiv.symm (catInfinity.{w}.δ i cs.simplex) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  have hf2 : stdSimplex.δ (2 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv C D).symm f₁).val := by
    rw [hδ 2, cs.d₂]
    exact (congrArg Subtype.val ((catInfinity.edgeEquiv C D).symm_apply_apply ne₁)).symm
  have hg1 : stdSimplex.δ (1 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv C D).symm f₂).val := by
    rw [hδ 1, cs.d₁]
    exact (congrArg Subtype.val ((catInfinity.edgeEquiv C D).symm_apply_apply ne₂)).symm
  have hId0 : stdSimplex.δ (0 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv D D).symm (𝟙 D.1)).val := by
    rw [hδ 0, cs.d₀, catInfinity_edgeEquiv_symm_id_eq_const y D rfl]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_const_one]
  have hHom := catInfinity_twoSimplex_areHomotopic σ hf2 hId0 hg1
  rw [Category.comp_id] at hHom
  exact hHom.symm

/-- An edge in `catInfinity.{w}` is an isomorphism in the homotopy category `catInfinity.HomotopyCategory`
if and only if the functor it represents is a categorical equivalence of quasicategories. -/
theorem isIso_homMk_catInfinity_iff_categoricalEquivalences {C D : SmallQuasicategory.{w}}
    (F : C.1 ⟶ D.1) :
    IsIso (HomotopyCategory.homMk
        (Edge.mk' (SSet.yonedaEquiv ((catInfinity.edgeEquiv C D).symm F).val))) ↔
      SSet.categoricalEquivalences F := by
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  let sF := SSet.yonedaEquiv ((catInfinity.edgeEquiv C D).symm F).val
  let xF : catInfinity.{w} _⦋0⦌ := catInfinity.{w}.δ 1 sF
  let yF : catInfinity.{w} _⦋0⦌ := catInfinity.{w}.δ 0 sF
  have hSrcF : catInfinity.vertexEquiv xF = C := by
    have h1 := ((catInfinity.edgeEquiv C D).symm F).property.1
    rwa [← SSet.yonedaEquiv_naturality] at h1
  have hTgtF : catInfinity.vertexEquiv yF = D := by
    have h1 := ((catInfinity.edgeEquiv C D).symm F).property.2
    rwa [← SSet.yonedaEquiv_naturality] at h1
  rw [isIso_homMk_iff_nonempty_invStruct, SSet.categoricalEquivalences_iff_exists_inverse]
  constructor
  · rintro ⟨I⟩
    let gEdge : (Δ[1] : SSet.{w + 1}) ⟶ catInfinity.{w} := SSet.yonedaEquiv.symm I.inv.edge
    let ng : CoherentNerveEdge (C := catInfinitySimplicial.{w}) D C :=
      ⟨gEdge, by
        rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
        exact (congrArg catInfinity.vertexEquiv I.inv.src_eq).trans hTgtF,
       by
        rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
        exact (congrArg catInfinity.vertexEquiv I.inv.tgt_eq).trans hSrcF⟩
    let G : D.1 ⟶ C.1 := catInfinity.edgeEquiv D C ng
    have hgEq : gEdge = ((catInfinity.edgeEquiv D C).symm G).val :=
      congrArg Subtype.val ((catInfinity.edgeEquiv D C).symm_apply_apply ng).symm
    have hConst (x : catInfinity.{w} _⦋0⦌) (X : SmallQuasicategory.{w})
        (hx : catInfinity.vertexEquiv x = X) :
        SSet.yonedaEquiv.symm (Edge.id x).edge = ((catInfinity.edgeEquiv X X).symm (𝟙 X.1)).val := by
      rw [catInfinity_edgeEquiv_symm_id_eq_const x X hx]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, yonedaEquiv_const_one]
    have hδ (s : catInfinity.{w} _⦋2⦌) (i : Fin 3) :
        stdSimplex.δ i ≫ SSet.yonedaEquiv.symm s =
          SSet.yonedaEquiv.symm (catInfinity.{w}.δ i s) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    have hFG : AreHomotopic (𝟙 C.1) (F ≫ G) :=
      catInfinity_twoSimplex_areHomotopic (SSet.yonedaEquiv.symm I.homInvId.simplex)
        (by rw [hδ, I.homInvId.d₂]; exact SSet.yonedaEquiv.symm_apply_apply _)
        (by rw [hδ, I.homInvId.d₀]; exact hgEq)
        (by rw [hδ, I.homInvId.d₁]; exact hConst xF C hSrcF)
    have hGF : AreHomotopic (𝟙 D.1) (G ≫ F) :=
      catInfinity_twoSimplex_areHomotopic (SSet.yonedaEquiv.symm I.invHomId.simplex)
        (by rw [hδ, I.invHomId.d₂]; exact hgEq)
        (by rw [hδ, I.invHomId.d₀]; exact SSet.yonedaEquiv.symm_apply_apply _)
        (by rw [hδ, I.invHomId.d₁]; exact hConst yF D hTgtF)
    exact ⟨G, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hFG.symm,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hGF.symm⟩
  · rintro ⟨G, hFG, hGF⟩
    have hFG' : AreHomotopic (𝟙 C.1) (F ≫ G) :=
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hFG).symm
    have hGF' : AreHomotopic (𝟙 D.1) (G ≫ F) :=
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hGF).symm
    let sG := SSet.yonedaEquiv ((catInfinity.edgeEquiv D C).symm G).val
    have hSrcG : catInfinity.{w}.δ 1 sG = yF := by
      apply catInfinity.vertexEquiv.injective
      have h1 := ((catInfinity.edgeEquiv D C).symm G).property.1
      rw [← SSet.yonedaEquiv_naturality] at h1
      exact h1.trans hTgtF.symm
    have hTgtG : catInfinity.{w}.δ 0 sG = xF := by
      apply catInfinity.vertexEquiv.injective
      have h1 := ((catInfinity.edgeEquiv D C).symm G).property.2
      rw [← SSet.yonedaEquiv_naturality] at h1
      exact h1.trans hSrcF.symm
    let eG' : catInfinity.{w}.Edge yF xF := Edge.mk sG hSrcG hTgtG
    have mkTwoSimplex {A B X : SmallQuasicategory.{w}}
        {u : A.1 ⟶ B.1} {v : B.1 ⟶ X.1} {w' : A.1 ⟶ X.1}
        (huw : AreHomotopic w' (u ≫ v)) :
        ∃ σ : (Δ[2] : SSet.{w + 1}) ⟶ catInfinity.{w},
          stdSimplex.δ (2 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv A B).symm u).val ∧
          stdSimplex.δ (0 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv B X).symm v).val ∧
          stdSimplex.δ (1 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv A X).symm w').val := by
      let eu := ((catInfinity.edgeEquiv A B).symm u).val
      let ev := ((catInfinity.edgeEquiv B X).symm v).val
      let ew := ((catInfinity.edgeEquiv A X).symm w').val
      have h01 : stdSimplex.δ (0 : Fin 2) ≫ eu = stdSimplex.δ (1 : Fin 2) ≫ ev := by
        apply SSet.yonedaEquiv.injective
        apply catInfinity.vertexEquiv.injective
        exact ((catInfinity.edgeEquiv A B).symm u).property.2.trans
          ((catInfinity.edgeEquiv B X).symm v).property.1.symm
      have h02 : stdSimplex.δ (1 : Fin 2) ≫ eu = stdSimplex.δ (1 : Fin 2) ≫ ew := by
        apply SSet.yonedaEquiv.injective
        apply catInfinity.vertexEquiv.injective
        exact ((catInfinity.edgeEquiv A B).symm u).property.1.trans
          ((catInfinity.edgeEquiv A X).symm w').property.1.symm
      have h12 : stdSimplex.δ (0 : Fin 2) ≫ ev = stdSimplex.δ (0 : Fin 2) ≫ ew := by
        apply SSet.yonedaEquiv.injective
        apply catInfinity.vertexEquiv.injective
        exact ((catInfinity.edgeEquiv B X).symm v).property.2.trans
          ((catInfinity.edgeEquiv A X).symm w').property.2.symm
      let b : (∂Δ[2] : SSet.{w + 1}) ⟶ catInfinity.{w} := boundary2Desc ev ew eu h01 h02 h12
      have hb2 : boundary.ι 2 ≫ b = eu := boundary2Desc_ι ev ew eu h01 h02 h12 2
      have hb0 : boundary.ι 0 ≫ b = ev := boundary2Desc_ι ev ew eu h01 h02 h12 0
      have hb1 : boundary.ι 1 ≫ b = ew := boundary2Desc_ι ev ew eu h01 h02 h12 1
      let : A.1.Quasicategory := A.2
      let : X.1.Quasicategory := X.2
      let : (catInfinity.lift X).Quasicategory := (quasicategory_ulift_iff X.1).2 X.2
      have hLiftHom : AreHomotopic ((SSet.uliftFunctor.{w + 1, w}).map w')
          ((SSet.uliftFunctor.{w + 1, w}).map (u ≫ v)) :=
        (areHomotopic_uliftFunctor_map_iff.{w}).2 huw
      have hIsoFun : Nonempty (HomotopyCategory.mk
          (SSet.unitHomEquiv (catInfinity.funSpace A X)
            (curry' ((SSet.uliftFunctor.{w + 1, w}).map w'))) ≅
          HomotopyCategory.mk
          (SSet.unitHomEquiv (catInfinity.funSpace A X)
            (curry' ((SSet.uliftFunctor.{w + 1, w}).map (u ≫ v))))) :=
        Quotient.exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hLiftHom)
      obtain ⟨isoFun⟩ := hIsoFun
      obtain ⟨eFun, heFun⟩ := homMk_surjective isoFun.hom
      have heFunIso : IsIso (HomotopyCategory.homMk eFun) := heFun.symm ▸ inferInstance
      obtain ⟨σ, hσ⟩ := (catInfinity.exists_twoSimplex_iff b hb2 hb0 hb1).2 ⟨eFun, heFunIso⟩
      refine ⟨σ, ?_, ?_, ?_⟩
      · rw [← boundary.ι_ι 2, Category.assoc, hσ, hb2]
      · rw [← boundary.ι_ι 0, Category.assoc, hσ, hb0]
      · rw [← boundary.ι_ι 1, Category.assoc, hσ, hb1]
    have hIdEdge (x : catInfinity.{w} _⦋0⦌) (X : SmallQuasicategory.{w})
        (hx : catInfinity.vertexEquiv x = X) :
        ((catInfinity.edgeEquiv X X).symm (𝟙 X.1)).val = SSet.yonedaEquiv.symm (Edge.id x).edge := by
      rw [catInfinity_edgeEquiv_symm_id_eq_const x X hx]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, yonedaEquiv_const_one]
    obtain ⟨σ₁, hσ₁2, hσ₁0, hσ₁1⟩ := mkTwoSimplex hFG'
    obtain ⟨σ₂, hσ₂2, hσ₂0, hσ₂1⟩ := mkTwoSimplex hGF'
    exact ⟨⟨eG',
      Edge.CompStruct.mk (SSet.yonedaEquiv σ₁)
        (by rw [← yonedaEquiv_δ_comp, hσ₁2]; rfl)
        (by rw [← yonedaEquiv_δ_comp, hσ₁0]; rfl)
        (by rw [← yonedaEquiv_δ_comp, hσ₁1, hIdEdge xF C hSrcF, Equiv.apply_symm_apply]),
      Edge.CompStruct.mk (SSet.yonedaEquiv σ₂)
        (by rw [← yonedaEquiv_δ_comp, hσ₂2]; rfl)
        (by rw [← yonedaEquiv_δ_comp, hσ₂0]; rfl)
        (by rw [← yonedaEquiv_δ_comp, hσ₂1, hIdEdge yF D hTgtF, Equiv.apply_symm_apply])⟩⟩

/-! ### Section 3: HTT Definition 5.5.3.1 — Subcategories `prL` and `prR` -/

set_option linter.checkUnivs false in
/-- **HTT Definition 5.5.3.1 (`Pr^L` in arbitrary ambient universe `max u v`).**
The subcategory of `catInfinity.{max u v}` spanned by `u`-presentable quasicategories and
`u`-small-colimit-preserving functors. Specializing to `v = u + 1` gives `prL.{u} ⊆ largeCatInfinity.{u}`. -/
@[expose] def prLAt : (catInfinity.{max u v}).Subcomplex where
  obj n := { σ |
    (∀ i : ⦋0⦌ ⟶ n.unop,
      IsPresentableQuasicategory.{u, max u v}
        (catInfinityVertex (stdSimplex.map i ≫ SSet.yonedaEquiv.symm σ)).1) ∧
    (∀ θ : ⦋1⦌ ⟶ n.unop,
      PresheafAmbient.PreservesSmallColimits.{u, max u v}
        (catInfinityEdgeFunctor (stdSimplex.map θ ≫ SSet.yonedaEquiv.symm σ))) }
  map {n m} α σ hσ := by
    have hMap (k : SimplexCategory) (β : k ⟶ m.unop) :
        stdSimplex.map β ≫ SSet.yonedaEquiv.symm (catInfinity.{max u v}.map α σ) =
          stdSimplex.map (β ≫ α.unop) ≫ SSet.yonedaEquiv.symm σ := by
      have hα : SSet.yonedaEquiv.symm (catInfinity.{max u v}.map α σ) =
          stdSimplex.map α.unop ≫ SSet.yonedaEquiv.symm σ := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
        rfl
      rw [hα, ← Category.assoc, ← stdSimplex.map_comp]
    exact ⟨fun i ↦ hMap ⦋0⦌ i ▸ hσ.1 (i ≫ α.unop),
      fun θ ↦ hMap ⦋1⦌ θ ▸ hσ.2 (θ ≫ α.unop)⟩

set_option linter.checkUnivs false in
/-- **HTT Definition 5.5.3.1 (`Pr^R` in arbitrary ambient universe `max u v`).**
The subcategory of `catInfinity.{max u v}` spanned by `u`-presentable quasicategories and
accessible (`IsAccessibleFunctor.{u, max u v}`), `u`-small-limit-preserving functors.
Specializing to `v = u + 1` gives `prR.{u} ⊆ largeCatInfinity.{u}`. -/
@[expose] def prRAt : (catInfinity.{max u v}).Subcomplex where
  obj n := { σ |
    (∀ i : ⦋0⦌ ⟶ n.unop,
      IsPresentableQuasicategory.{u, max u v}
        (catInfinityVertex (stdSimplex.map i ≫ SSet.yonedaEquiv.symm σ)).1) ∧
    (∀ θ : ⦋1⦌ ⟶ n.unop,
      IsAccessibleFunctor.{u, max u v}
        (catInfinityEdgeFunctor (stdSimplex.map θ ≫ SSet.yonedaEquiv.symm σ)) ∧
      PreservesSmallLimits.{u, max u v}
        (catInfinityEdgeFunctor (stdSimplex.map θ ≫ SSet.yonedaEquiv.symm σ))) }
  map {n m} α σ hσ := by
    have hMap (k : SimplexCategory) (β : k ⟶ m.unop) :
        stdSimplex.map β ≫ SSet.yonedaEquiv.symm (catInfinity.{max u v}.map α σ) =
          stdSimplex.map (β ≫ α.unop) ≫ SSet.yonedaEquiv.symm σ := by
      have hα : SSet.yonedaEquiv.symm (catInfinity.{max u v}.map α σ) =
          stdSimplex.map α.unop ≫ SSet.yonedaEquiv.symm σ := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
        rfl
      rw [hα, ← Category.assoc, ← stdSimplex.map_comp]
    exact ⟨fun i ↦ hMap ⦋0⦌ i ▸ hσ.1 (i ≫ α.unop),
      fun θ ↦ hMap ⦋1⦌ θ ▸ hσ.2 (θ ≫ α.unop)⟩

/-- **HTT Definition 5.5.3.1 (`Pr^L ⊆ \widehat{Cat}_∞`).**
The subcategory of `largeCatInfinity.{u}` whose objects are `u`-presentable ∞-categories and whose
morphisms are `u`-small-colimit-preserving functors. -/
abbrev prL : (largeCatInfinity.{u}).Subcomplex := prLAt.{u, u + 1}

/-- **HTT Definition 5.5.3.1 (`Pr^R ⊆ \widehat{Cat}_∞`).**
The subcategory of `largeCatInfinity.{u}` whose objects are `u`-presentable ∞-categories and whose
morphisms are accessible `u`-small-limit-preserving functors. -/
abbrev prR : (largeCatInfinity.{u}).Subcomplex := prRAt.{u, u + 1}

private theorem preservesSmallColimits_catInfinityEdgeFunctor_of_eq
    {e₁ e₂ : (Δ[1] : SSet.{max u v + 1}) ⟶ catInfinity.{max u v}} (h : e₁ = e₂) :
    PresheafAmbient.PreservesSmallColimits.{u, max u v} (catInfinityEdgeFunctor e₁) ↔
      PresheafAmbient.PreservesSmallColimits.{u, max u v} (catInfinityEdgeFunctor e₂) := by
  subst h; rfl

private theorem preservesSmallLimits_catInfinityEdgeFunctor_of_eq
    {e₁ e₂ : (Δ[1] : SSet.{max u v + 1}) ⟶ catInfinity.{max u v}} (h : e₁ = e₂) :
    PreservesSmallLimits.{u, max u v} (catInfinityEdgeFunctor e₁) ↔
      PreservesSmallLimits.{u, max u v} (catInfinityEdgeFunctor e₂) := by
  subst h; rfl

private theorem isAccessibleFunctor_catInfinityEdgeFunctor_of_eq
    {e₁ e₂ : (Δ[1] : SSet.{max u v + 1}) ⟶ catInfinity.{max u v}} (h : e₁ = e₂) :
    IsAccessibleFunctor.{u, max u v} (catInfinityEdgeFunctor e₁) ↔
      IsAccessibleFunctor.{u, max u v} (catInfinityEdgeFunctor e₂) := by
  subst h; rfl

private theorem simplexHom_zero_eq_id (i : ⦋0⦌ ⟶ ⦋0⦌) : i = 𝟙 ⦋0⦌ :=
  SimplexCategory.Hom.ext_zero_left _ _ (Subsingleton.elim (α := Fin 1) _ _)

private theorem simplexHom_one_to_zero {x : catInfinity.{w} _⦋0⦌} (θ : ⦋1⦌ ⟶ ⦋0⦌) :
    stdSimplex.map θ ≫ (SSet.yonedaEquiv.symm x : (Δ[0] : SSet.{w + 1}) ⟶ catInfinity.{w}) =
      SSet.const x := by
  rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]

/-- **HTT Definition 5.5.3.1(1) for `prLAt`.** A vertex of `catInfinity` belongs to `prLAt` if and
only if it represents a presentable ∞-category. -/
theorem mem_prLAt_obj_zero_iff (x : catInfinity.{max u v} _⦋0⦌) :
    x ∈ prLAt.{u, v}.obj (op ⦋0⦌) ↔
      IsPresentableQuasicategory.{u, max u v} (catInfinity.vertexEquiv x).1 := by
  constructor
  · intro hx
    have h0 := hx.1 (𝟙 ⦋0⦌)
    simpa only [catInfinityVertex, CategoryTheory.Functor.map_id, Category.id_comp,
      Equiv.apply_symm_apply] using h0
  · intro hPres
    refine ⟨fun i ↦ ?_, fun θ ↦ ?_⟩
    · rw [simplexHom_zero_eq_id i, CategoryTheory.Functor.map_id, Category.id_comp]
      change IsPresentableQuasicategory.{u, max u v}
        (catInfinity.vertexEquiv (SSet.yonedaEquiv (SSet.yonedaEquiv.symm x))).1
      rw [Equiv.apply_symm_apply]
      exact hPres
    · rw [preservesSmallColimits_catInfinityEdgeFunctor_of_eq (simplexHom_one_to_zero θ)]
      obtain ⟨_, _, hF⟩ := catInfinityEdgeFunctor_const x
      rw [hF]
      exact preservesSmallColimits_eqToHom _

/-- **HTT Definition 5.5.3.1(1) for `prRAt`.** A vertex of `catInfinity` belongs to `prRAt` if and
only if it represents a presentable ∞-category. -/
theorem mem_prRAt_obj_zero_iff (x : catInfinity.{max u v} _⦋0⦌) :
    x ∈ prRAt.{u, v}.obj (op ⦋0⦌) ↔
      IsPresentableQuasicategory.{u, max u v} (catInfinity.vertexEquiv x).1 := by
  constructor
  · intro hx
    have h0 := hx.1 (𝟙 ⦋0⦌)
    simpa only [catInfinityVertex, CategoryTheory.Functor.map_id, Category.id_comp,
      Equiv.apply_symm_apply] using h0
  · intro hPres
    refine ⟨fun i ↦ ?_, fun θ ↦ ?_⟩
    · rw [simplexHom_zero_eq_id i, CategoryTheory.Functor.map_id, Category.id_comp]
      change IsPresentableQuasicategory.{u, max u v}
        (catInfinity.vertexEquiv (SSet.yonedaEquiv (SSet.yonedaEquiv.symm x))).1
      rw [Equiv.apply_symm_apply]
      exact hPres
    · rw [isAccessibleFunctor_catInfinityEdgeFunctor_of_eq (simplexHom_one_to_zero θ),
        preservesSmallLimits_catInfinityEdgeFunctor_of_eq (simplexHom_one_to_zero θ)]
      obtain ⟨h0, _, hF⟩ := catInfinityEdgeFunctor_const x
      rw [hF]
      let : (catInfinityEdgeSource (SSet.const x : (Δ[1] : SSet.{max u v + 1}) ⟶ _)).1.Quasicategory :=
        (catInfinityEdgeSource _).2
      have hSrcPres : IsPresentableQuasicategory.{u, max u v}
          (catInfinityEdgeSource (SSet.const x : (Δ[1] : SSet.{max u v + 1}) ⟶ _)).1 :=
        h0.symm ▸ hPres
      exact ⟨isAccessibleFunctor_eqToHom _ hSrcPres, preservesSmallLimits_eqToHom _⟩

/-- **HTT Definition 5.5.3.1(1) for `prL`.** The vertices of `prL.{u}` are the `u`-presentable
∞-categories in `largeCatInfinity.{u}`. -/
theorem mem_prL_obj_zero_iff (x : largeCatInfinity.{u} _⦋0⦌) :
    x ∈ prL.{u}.obj (op ⦋0⦌) ↔
      IsPresentableQuasicategory.{u, u + 1} (catInfinity.vertexEquiv x).1 :=
  mem_prLAt_obj_zero_iff.{u, u + 1} x

/-- **HTT Definition 5.5.3.1(1) for `prR`.** The vertices of `prR.{u}` are the `u`-presentable
∞-categories in `largeCatInfinity.{u}`. -/
theorem mem_prR_obj_zero_iff (x : largeCatInfinity.{u} _⦋0⦌) :
    x ∈ prR.{u}.obj (op ⦋0⦌) ↔
      IsPresentableQuasicategory.{u, u + 1} (catInfinity.vertexEquiv x).1 :=
  mem_prRAt_obj_zero_iff.{u, u + 1} x

private theorem simplexHom_zero_to_one_cases (i : ⦋0⦌ ⟶ ⦋1⦌) :
    i = SimplexCategory.δ (1 : Fin 2) ∨ i = SimplexCategory.δ (0 : Fin 2) := by
  have h : i.toOrderHom 0 = 0 ∨ i.toOrderHom 0 = 1 := by
    generalize i.toOrderHom 0 = k; fin_cases k <;> simp
  rcases h with h0 | h1
  · left
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j
    fin_cases j; exact h0
  · right
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j
    fin_cases j; exact h1

private theorem simplexHom_one_to_one_cases (θ : ⦋1⦌ ⟶ ⦋1⦌) :
    θ = 𝟙 ⦋1⦌ ∨ θ = SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 ∨ θ = SimplexCategory.const ⦋1⦌ ⦋1⦌ 1 := by
  have h0 : θ.toOrderHom 0 = 0 ∨ θ.toOrderHom 0 = 1 := by
    generalize θ.toOrderHom 0 = k; fin_cases k <;> simp
  have h1 : θ.toOrderHom 1 = 0 ∨ θ.toOrderHom 1 = 1 := by
    generalize θ.toOrderHom 1 = k; fin_cases k <;> simp
  have hmono : θ.toOrderHom 0 ≤ θ.toOrderHom 1 := θ.toOrderHom.monotone (by decide)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · right; left
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j
    fin_cases j <;> assumption
  · left
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j
    fin_cases j <;> assumption
  · rw [h0, h1] at hmono; exact absurd hmono (by decide)
  · right; right
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j
    fin_cases j <;> assumption

private theorem stdSimplex_const_one_comp {X : SSet.{w}} (e : (Δ[1] : SSet.{w}) ⟶ X) (k : Fin 2) :
    stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ k) ≫ e =
      SSet.const (SSet.yonedaEquiv (edgeEndpointPoint e k)) := by
  fin_cases k
  · have hFact : SimplexCategory.const ⦋1⦌ ⦋1⦌ (0 : Fin 2) =
        SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ (1 : Fin 2) := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j <;> rfl
    change stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ (0 : Fin 2)) ≫ e = _
    rw [hFact, stdSimplex.map_comp, Category.assoc]
    change stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ stdSimplex.δ (1 : Fin 2) ≫ e = _
    rw [← edgeEndpointPoint_zero e, ← SSet.yonedaEquiv.symm_apply_apply (edgeEndpointPoint e 0),
      SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    rfl
  · have hFact : SimplexCategory.const ⦋1⦌ ⦋1⦌ (1 : Fin 2) =
        SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ (0 : Fin 2) := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j <;> rfl
    change stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ (1 : Fin 2)) ≫ e = _
    rw [hFact, stdSimplex.map_comp, Category.assoc]
    change stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ stdSimplex.δ (0 : Fin 2) ≫ e = _
    rw [← edgeEndpointPoint_one e, ← SSet.yonedaEquiv.symm_apply_apply (edgeEndpointPoint e 1),
      SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    rfl

/-- **HTT Definition 5.5.3.1(2) for `prLAt`.** An edge `e : Δ[1] ⟶ catInfinity` belongs to `prLAt`
if and only if its source and target are presentable and its functor preserves `u`-small colimits. -/
theorem mem_prLAt_obj_one_iff (e : (Δ[1] : SSet.{max u v + 1}) ⟶ catInfinity.{max u v}) :
    SSet.yonedaEquiv e ∈ prLAt.{u, v}.obj (op ⦋1⦌) ↔
      IsPresentableQuasicategory.{u, max u v} (catInfinityEdgeSource e).1 ∧
      IsPresentableQuasicategory.{u, max u v} (catInfinityEdgeTarget e).1 ∧
      PresheafAmbient.PreservesSmallColimits.{u, max u v} (catInfinityEdgeFunctor e) := by
  constructor
  · intro he
    refine ⟨?_, ?_, ?_⟩
    · have h0 := he.1 (SimplexCategory.δ (1 : Fin 2))
      rw [Equiv.symm_apply_apply] at h0
      change IsPresentableQuasicategory.{u, max u v} (catInfinityVertex (stdSimplex.δ 1 ≫ e)).1 at h0
      rwa [← edgeEndpointPoint_zero] at h0
    · have h1 := he.1 (SimplexCategory.δ (0 : Fin 2))
      rw [Equiv.symm_apply_apply] at h1
      change IsPresentableQuasicategory.{u, max u v} (catInfinityVertex (stdSimplex.δ 0 ≫ e)).1 at h1
      rwa [← edgeEndpointPoint_one] at h1
    · intro K _ q hq
      have hId : stdSimplex.map (𝟙 ⦋1⦌) ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv e) = e := by
        rw [CategoryTheory.Functor.map_id, Category.id_comp, Equiv.symm_apply_apply]
      exact (preservesSmallColimits_catInfinityEdgeFunctor_of_eq.{u, v} hId).1
        (fun {K'} _ q' hq' ↦ he.2 (𝟙 ⦋1⦌) q' hq') q hq
  · rintro ⟨hSrc, hTgt, hCol⟩
    refine ⟨fun i ↦ ?_, fun θ ↦ ?_⟩
    · rw [Equiv.symm_apply_apply]
      rcases simplexHom_zero_to_one_cases i with rfl | rfl
      · change IsPresentableQuasicategory.{u, max u v} (catInfinityVertex (stdSimplex.δ 1 ≫ e)).1
        rw [← edgeEndpointPoint_zero]; exact hSrc
      · change IsPresentableQuasicategory.{u, max u v} (catInfinityVertex (stdSimplex.δ 0 ≫ e)).1
        rw [← edgeEndpointPoint_one]; exact hTgt
    · rw [Equiv.symm_apply_apply]
      rcases simplexHom_one_to_one_cases θ with rfl | rfl | rfl
      · rw [preservesSmallColimits_catInfinityEdgeFunctor_of_eq.{u, v}
          ((congrArg (· ≫ e) (CategoryTheory.Functor.map_id stdSimplex ⦋1⦌)).trans (Category.id_comp e))]
        exact hCol
      · rw [preservesSmallColimits_catInfinityEdgeFunctor_of_eq.{u, v} (stdSimplex_const_one_comp e 0)]
        obtain ⟨_, _, hF⟩ := catInfinityEdgeFunctor_const (SSet.yonedaEquiv (edgeEndpointPoint e 0))
        rw [hF]; exact preservesSmallColimits_eqToHom _
      · rw [preservesSmallColimits_catInfinityEdgeFunctor_of_eq.{u, v} (stdSimplex_const_one_comp e 1)]
        obtain ⟨_, _, hF⟩ := catInfinityEdgeFunctor_const (SSet.yonedaEquiv (edgeEndpointPoint e 1))
        rw [hF]; exact preservesSmallColimits_eqToHom _

/-- **HTT Definition 5.5.3.1(3) for `prRAt`.** An edge `e : Δ[1] ⟶ catInfinity` belongs to `prRAt`
if and only if its source and target are presentable and its functor is accessible and preserves
`u`-small limits. -/
theorem mem_prRAt_obj_one_iff (e : (Δ[1] : SSet.{max u v + 1}) ⟶ catInfinity.{max u v}) :
    SSet.yonedaEquiv e ∈ prRAt.{u, v}.obj (op ⦋1⦌) ↔
      IsPresentableQuasicategory.{u, max u v} (catInfinityEdgeSource e).1 ∧
      IsPresentableQuasicategory.{u, max u v} (catInfinityEdgeTarget e).1 ∧
      IsAccessibleFunctor.{u, max u v} (catInfinityEdgeFunctor e) ∧
      PreservesSmallLimits.{u, max u v} (catInfinityEdgeFunctor e) := by
  constructor
  · intro he
    have hId : stdSimplex.map (𝟙 ⦋1⦌) ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv e) = e := by
      rw [CategoryTheory.Functor.map_id, Category.id_comp, Equiv.symm_apply_apply]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h0 := he.1 (SimplexCategory.δ (1 : Fin 2))
      rw [Equiv.symm_apply_apply] at h0
      change IsPresentableQuasicategory.{u, max u v} (catInfinityVertex (stdSimplex.δ 1 ≫ e)).1 at h0
      rwa [← edgeEndpointPoint_zero] at h0
    · have h1 := he.1 (SimplexCategory.δ (0 : Fin 2))
      rw [Equiv.symm_apply_apply] at h1
      change IsPresentableQuasicategory.{u, max u v} (catInfinityVertex (stdSimplex.δ 0 ≫ e)).1 at h1
      rwa [← edgeEndpointPoint_one] at h1
    · exact (isAccessibleFunctor_catInfinityEdgeFunctor_of_eq.{u, v} hId).1 (he.2 (𝟙 ⦋1⦌)).1
    · exact (preservesSmallLimits_catInfinityEdgeFunctor_of_eq.{u, v} hId).1 (he.2 (𝟙 ⦋1⦌)).2
  · rintro ⟨hSrc, hTgt, hAcc, hLim⟩
    refine ⟨fun i ↦ ?_, fun θ ↦ ?_⟩
    · rw [Equiv.symm_apply_apply]
      rcases simplexHom_zero_to_one_cases i with rfl | rfl
      · change IsPresentableQuasicategory.{u, max u v} (catInfinityVertex (stdSimplex.δ 1 ≫ e)).1
        rw [← edgeEndpointPoint_zero]; exact hSrc
      · change IsPresentableQuasicategory.{u, max u v} (catInfinityVertex (stdSimplex.δ 0 ≫ e)).1
        rw [← edgeEndpointPoint_one]; exact hTgt
    · rw [Equiv.symm_apply_apply]
      rcases simplexHom_one_to_one_cases θ with rfl | rfl | rfl
      · rw [isAccessibleFunctor_catInfinityEdgeFunctor_of_eq.{u, v}
            ((congrArg (· ≫ e) (CategoryTheory.Functor.map_id stdSimplex ⦋1⦌)).trans (Category.id_comp e)),
          preservesSmallLimits_catInfinityEdgeFunctor_of_eq.{u, v}
            ((congrArg (· ≫ e) (CategoryTheory.Functor.map_id stdSimplex ⦋1⦌)).trans (Category.id_comp e))]
        exact ⟨hAcc, hLim⟩
      · rw [isAccessibleFunctor_catInfinityEdgeFunctor_of_eq.{u, v} (stdSimplex_const_one_comp e 0),
          preservesSmallLimits_catInfinityEdgeFunctor_of_eq.{u, v} (stdSimplex_const_one_comp e 0)]
        let e₀ : (Δ[1] : SSet.{max u v + 1}) ⟶ catInfinity.{max u v} :=
          SSet.const (SSet.yonedaEquiv (edgeEndpointPoint e 0))
        obtain ⟨h0, _, hF⟩ := catInfinityEdgeFunctor_const (SSet.yonedaEquiv (edgeEndpointPoint e 0))
        change IsAccessibleFunctor.{u, max u v} (catInfinityEdgeFunctor e₀) ∧
          PreservesSmallLimits.{u, max u v} (catInfinityEdgeFunctor e₀)
        rw [hF]
        let : (catInfinityEdgeSource e₀).1.Quasicategory := (catInfinityEdgeSource e₀).2
        have hP : IsPresentableQuasicategory.{u, max u v} (catInfinityEdgeSource e₀).1 :=
          h0.symm ▸ hSrc
        exact ⟨isAccessibleFunctor_eqToHom _ hP, preservesSmallLimits_eqToHom _⟩
      · rw [isAccessibleFunctor_catInfinityEdgeFunctor_of_eq.{u, v} (stdSimplex_const_one_comp e 1),
          preservesSmallLimits_catInfinityEdgeFunctor_of_eq.{u, v} (stdSimplex_const_one_comp e 1)]
        let e₁ : (Δ[1] : SSet.{max u v + 1}) ⟶ catInfinity.{max u v} :=
          SSet.const (SSet.yonedaEquiv (edgeEndpointPoint e 1))
        obtain ⟨h0, _, hF⟩ := catInfinityEdgeFunctor_const (SSet.yonedaEquiv (edgeEndpointPoint e 1))
        change IsAccessibleFunctor.{u, max u v} (catInfinityEdgeFunctor e₁) ∧
          PreservesSmallLimits.{u, max u v} (catInfinityEdgeFunctor e₁)
        rw [hF]
        let : (catInfinityEdgeSource e₁).1.Quasicategory := (catInfinityEdgeSource e₁).2
        have hP : IsPresentableQuasicategory.{u, max u v} (catInfinityEdgeSource e₁).1 :=
          h0.symm ▸ hTgt
        exact ⟨isAccessibleFunctor_eqToHom _ hP, preservesSmallLimits_eqToHom _⟩

/-- **HTT Definition 5.5.3.1(2).** An edge `e : Δ[1] ⟶ largeCatInfinity.{u}` belongs to `prL.{u}`
iff its endpoints are presentable and its functor preserves `u`-small colimits. -/
theorem mem_prL_obj_one_iff (e : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}) :
    SSet.yonedaEquiv e ∈ prL.{u}.obj (op ⦋1⦌) ↔
      IsPresentableQuasicategory.{u, u + 1} (catInfinityEdgeSource e).1 ∧
      IsPresentableQuasicategory.{u, u + 1} (catInfinityEdgeTarget e).1 ∧
      PresheafAmbient.PreservesSmallColimits.{u, u + 1} (catInfinityEdgeFunctor e) :=
  mem_prLAt_obj_one_iff.{u, u + 1} e

/-- **HTT Definition 5.5.3.1(3).** An edge `e : Δ[1] ⟶ largeCatInfinity.{u}` belongs to `prR.{u}`
iff its endpoints are presentable and its functor is accessible and preserves `u`-small limits. -/
theorem mem_prR_obj_one_iff (e : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}) :
    SSet.yonedaEquiv e ∈ prR.{u}.obj (op ⦋1⦌) ↔
      IsPresentableQuasicategory.{u, u + 1} (catInfinityEdgeSource e).1 ∧
      IsPresentableQuasicategory.{u, u + 1} (catInfinityEdgeTarget e).1 ∧
      IsAccessibleFunctor.{u, u + 1} (catInfinityEdgeFunctor e) ∧
      PreservesSmallLimits.{u, u + 1} (catInfinityEdgeFunctor e) :=
  mem_prRAt_obj_one_iff.{u, u + 1} e

/-- **HTT Definition 5.5.3.1(2) (explicit functor form).** A functor `F : C ⟶ D` between
quasicategories in `SmallQuasicategory.{max u v}` gives a morphism in `prLAt.{u, v}` if and only if
`C` and `D` are presentable and `F` preserves `u`-small colimits. -/
theorem mem_prLAt_edgeEquiv_symm_iff {C D : SmallQuasicategory.{max u v}} (F : C.1 ⟶ D.1) :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv C D).symm F).val ∈ prLAt.{u, v}.obj (op ⦋1⦌) ↔
      IsPresentableQuasicategory.{u, max u v} C.1 ∧
      IsPresentableQuasicategory.{u, max u v} D.1 ∧
      PresheafAmbient.PreservesSmallColimits.{u, max u v} F := by
  rw [mem_prLAt_obj_one_iff]
  obtain ⟨hC, hD, hF⟩ := catInfinityEdgeFunctor_eq_of_edgeEquiv
    (e := ((catInfinity.edgeEquiv C D).symm F).val) rfl
  rw [hF, preservesSmallColimits_conj_eqToHom]
  have h1 : IsPresentableQuasicategory.{u, max u v}
      (catInfinityEdgeSource ((catInfinity.edgeEquiv C D).symm F).val).1 ↔
      IsPresentableQuasicategory.{u, max u v} C.1 := by rw [hC]
  have h2 : IsPresentableQuasicategory.{u, max u v}
      (catInfinityEdgeTarget ((catInfinity.edgeEquiv C D).symm F).val).1 ↔
      IsPresentableQuasicategory.{u, max u v} D.1 := by rw [hD]
  rw [h1, h2]

/-- **HTT Definition 5.5.3.1(3) (explicit functor form).** A functor `G : C ⟶ D` between
quasicategories in `SmallQuasicategory.{max u v}` gives a morphism in `prRAt.{u, v}` if and only if
`C` and `D` are presentable, `G` is accessible, and `G` preserves `u`-small limits. -/
theorem mem_prRAt_edgeEquiv_symm_iff {C D : SmallQuasicategory.{max u v}} (G : C.1 ⟶ D.1) :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv C D).symm G).val ∈ prRAt.{u, v}.obj (op ⦋1⦌) ↔
      IsPresentableQuasicategory.{u, max u v} C.1 ∧
      IsPresentableQuasicategory.{u, max u v} D.1 ∧
      IsAccessibleFunctor.{u, max u v} G ∧
      PreservesSmallLimits.{u, max u v} G := by
  rw [mem_prRAt_obj_one_iff]
  obtain ⟨hC, hD, hG⟩ := catInfinityEdgeFunctor_eq_of_edgeEquiv
    (e := ((catInfinity.edgeEquiv C D).symm G).val) rfl
  rw [hG, isAccessibleFunctor_conj_eqToHom, preservesSmallLimits_conj_eqToHom]
  have h1 : IsPresentableQuasicategory.{u, max u v}
      (catInfinityEdgeSource ((catInfinity.edgeEquiv C D).symm G).val).1 ↔
      IsPresentableQuasicategory.{u, max u v} C.1 := by rw [hC]
  have h2 : IsPresentableQuasicategory.{u, max u v}
      (catInfinityEdgeTarget ((catInfinity.edgeEquiv C D).symm G).val).1 ↔
      IsPresentableQuasicategory.{u, max u v} D.1 := by rw [hD]
  rw [h1, h2]

/-- **HTT Definition 5.5.3.1(2) (explicit functor form in `largeCatInfinity`).** -/
theorem mem_prL_edgeEquiv_symm_iff {C D : SmallQuasicategory.{u + 1}} (F : C.1 ⟶ D.1) :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv C D).symm F).val ∈ prL.{u}.obj (op ⦋1⦌) ↔
      IsPresentableQuasicategory.{u, u + 1} C.1 ∧
      IsPresentableQuasicategory.{u, u + 1} D.1 ∧
      PresheafAmbient.PreservesSmallColimits.{u, u + 1} F :=
  mem_prLAt_edgeEquiv_symm_iff.{u, u + 1} F

/-- **HTT Definition 5.5.3.1(3) (explicit functor form in `largeCatInfinity`).** -/
theorem mem_prR_edgeEquiv_symm_iff {C D : SmallQuasicategory.{u + 1}} (G : C.1 ⟶ D.1) :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv C D).symm G).val ∈ prR.{u}.obj (op ⦋1⦌) ↔
      IsPresentableQuasicategory.{u, u + 1} C.1 ∧
      IsPresentableQuasicategory.{u, u + 1} D.1 ∧
      IsAccessibleFunctor.{u, u + 1} G ∧
      PreservesSmallLimits.{u, u + 1} G :=
  mem_prRAt_edgeEquiv_symm_iff.{u, u + 1} G

/-! ### Section 4: Structural properties — Quasicategory, HTT §1.2.11 pullback, and repleteness -/

private theorem factor_through_two_face (k : SimplexCategory) (β : k ⟶ ⦋2⦌) (hk : k.len ≤ 1) :
    ∃ (j : Fin 3) (γ : k ⟶ ⦋1⦌), γ ≫ SimplexCategory.δ j = β := by
  have hNotSurj : ¬ Function.Surjective β.toOrderHom := fun hSurj ↦ by
    have hCard := Fintype.card_le_of_surjective β.toOrderHom hSurj
    simp only [Fintype.card_fin] at hCard
    omega
  simp only [Function.Surjective, not_forall, not_exists] at hNotSurj
  obtain ⟨j, hj⟩ := hNotSurj
  exact ⟨j, simplexFactorMissing β j hj, simplexFactorMissing_comp_δ β j hj⟩

/-- Closure of `prLAt` under 2-simplex composition in `catInfinity`. -/
theorem mem_prLAt_of_twoSimplex (σ : (Δ[2] : SSet.{max u v + 1}) ⟶ catInfinity.{max u v})
    (h2 : SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ) ∈ prLAt.{u, v}.obj (op ⦋1⦌))
    (h0 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ) ∈ prLAt.{u, v}.obj (op ⦋1⦌)) :
    SSet.yonedaEquiv σ ∈ prLAt.{u, v}.obj (op ⦋2⦌) := by
  let b : (∂Δ[2] : SSet.{max u v + 1}) ⟶ catInfinity.{max u v} := (boundary 2).ι ≫ σ
  obtain ⟨C₀, C₁, C₂, f, g, h, hf, hg, hh⟩ := catInfinity.exists_boundary_functors b
  have hFace (i : Fin 3) : boundary.ι i ≫ b = stdSimplex.δ i ≫ σ := by
    dsimp only [b]; rw [← Category.assoc, boundary.ι_ι]
  rw [hFace 2] at hf; rw [hFace 0] at hg; rw [hFace 1] at hh
  have h2' := (mem_prLAt_edgeEquiv_symm_iff.{u, v} f).1 (hf ▸ h2)
  have h0' := (mem_prLAt_edgeEquiv_symm_iff.{u, v} g).1 (hg ▸ h0)
  let : C₂.1.Quasicategory := C₂.2
  have hHom : AreHomotopic h (f ≫ g) := catInfinity_twoSimplex_areHomotopic σ hf hg hh
  have hhCol : PresheafAmbient.PreservesSmallColimits.{u, max u v} h :=
    (preservesSmallColimits_iff_of_areHomotopic hHom).2 (preservesSmallColimits_comp h2'.2.2 h0'.2.2)
  have h1 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ) ∈ prLAt.{u, v}.obj (op ⦋1⦌) := by
    rw [hh, mem_prLAt_edgeEquiv_symm_iff]
    exact ⟨h2'.1, h0'.2.1, hhCol⟩
  have hMemFace (j : Fin 3) :
      SSet.yonedaEquiv (stdSimplex.δ j ≫ σ) ∈ prLAt.{u, v}.obj (op ⦋1⦌) := by
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
  refine ⟨fun i ↦ ?_, fun θ ↦ ?_⟩
  · obtain ⟨j, γ, hγ⟩ := factor_through_two_face ⦋0⦌ i (by decide)
    rw [Equiv.symm_apply_apply, ← hγ, stdSimplex.map_comp, Category.assoc]
    have hV := (hMemFace j).1 γ
    rwa [Equiv.symm_apply_apply] at hV
  · obtain ⟨j, γ, hγ⟩ := factor_through_two_face ⦋1⦌ θ (by decide)
    rw [Equiv.symm_apply_apply, ← hγ, stdSimplex.map_comp, Category.assoc]
    have hE : PresheafAmbient.PreservesSmallColimits.{u, max u v}
        (catInfinityEdgeFunctor (stdSimplex.map γ ≫
          SSet.yonedaEquiv.symm (SSet.yonedaEquiv (stdSimplex.δ j ≫ σ)))) :=
      (hMemFace j).2 γ
    rwa [Equiv.symm_apply_apply] at hE

/-- Closure of `prRAt` under 2-simplex composition in `catInfinity`. -/
theorem mem_prRAt_of_twoSimplex (σ : (Δ[2] : SSet.{max u v + 1}) ⟶ catInfinity.{max u v})
    (h2 : SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ) ∈ prRAt.{u, v}.obj (op ⦋1⦌))
    (h0 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ) ∈ prRAt.{u, v}.obj (op ⦋1⦌)) :
    SSet.yonedaEquiv σ ∈ prRAt.{u, v}.obj (op ⦋2⦌) := by
  let b : (∂Δ[2] : SSet.{max u v + 1}) ⟶ catInfinity.{max u v} := (boundary 2).ι ≫ σ
  obtain ⟨C₀, C₁, C₂, f, g, h, hf, hg, hh⟩ := catInfinity.exists_boundary_functors b
  have hFace (i : Fin 3) : boundary.ι i ≫ b = stdSimplex.δ i ≫ σ := by
    dsimp only [b]; rw [← Category.assoc, boundary.ι_ι]
  rw [hFace 2] at hf; rw [hFace 0] at hg; rw [hFace 1] at hh
  have h2' := (mem_prRAt_edgeEquiv_symm_iff.{u, v} f).1 (hf ▸ h2)
  have h0' := (mem_prRAt_edgeEquiv_symm_iff.{u, v} g).1 (hg ▸ h0)
  let : C₂.1.Quasicategory := C₂.2
  have hHom : AreHomotopic h (f ≫ g) := catInfinity_twoSimplex_areHomotopic σ hf hg hh
  have hhAcc : IsAccessibleFunctor.{u, max u v} h :=
    (isAccessibleFunctor_iff_of_areHomotopic hHom).2 (h2'.2.2.1.comp h0'.2.2.1)
  have hhLim : PreservesSmallLimits.{u, max u v} h :=
    (preservesSmallLimits_iff_of_areHomotopic hHom).2
      (PreservesSmallLimits.comp h2'.2.2.2 h0'.2.2.2)
  have h1 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ) ∈ prRAt.{u, v}.obj (op ⦋1⦌) := by
    rw [hh, mem_prRAt_edgeEquiv_symm_iff]
    exact ⟨h2'.1, h0'.2.1, hhAcc, hhLim⟩
  have hMemFace (j : Fin 3) :
      SSet.yonedaEquiv (stdSimplex.δ j ≫ σ) ∈ prRAt.{u, v}.obj (op ⦋1⦌) := by
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
  refine ⟨fun i ↦ ?_, fun θ ↦ ?_⟩
  · obtain ⟨j, γ, hγ⟩ := factor_through_two_face ⦋0⦌ i (by decide)
    rw [Equiv.symm_apply_apply, ← hγ, stdSimplex.map_comp, Category.assoc]
    have hV := (hMemFace j).1 γ
    rwa [Equiv.symm_apply_apply] at hV
  · obtain ⟨j, γ, hγ⟩ := factor_through_two_face ⦋1⦌ θ (by decide)
    rw [Equiv.symm_apply_apply, ← hγ, stdSimplex.map_comp, Category.assoc]
    have hE := (hMemFace j).2 γ
    rwa [Equiv.symm_apply_apply] at hE

/-! #### Repleteness (closure under categorical equivalences / isomorphisms in `catInfinity`) -/

/-- **Repleteness of `prLAt` (from source).** If an edge `e` of `catInfinity` is an isomorphism in
the homotopy category and its source belongs to `prLAt`, then `e` (and hence its target) belongs to
`prLAt`. -/
theorem mem_prLAt_of_isIso_source (e : (Δ[1] : SSet.{max u v + 1}) ⟶ catInfinity.{max u v})
    (hIso : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv e))))
    (hSrc : IsPresentableQuasicategory.{u, max u v} (catInfinityEdgeSource e).1) :
    SSet.yonedaEquiv e ∈ prLAt.{u, v}.obj (op ⦋1⦌) := by
  let C := catInfinityEdgeSource e
  let D := catInfinityEdgeTarget e
  let F : C.1 ⟶ D.1 := catInfinityEdgeFunctor e
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  have heEq : e = ((catInfinity.edgeEquiv C D).symm F).val :=
    congrArg Subtype.val ((catInfinity.edgeEquiv C D).symm_apply_apply
      (catInfinityEdgeAsNerveEdge e)).symm
  have hCat : SSet.categoricalEquivalences F := by
    rw [← isIso_homMk_catInfinity_iff_categoricalEquivalences F]
    rwa [← heEq]
  rw [mem_prLAt_obj_one_iff]
  exact ⟨hSrc, hSrc.of_categoricalEquivalences hCat,
    preservesSmallColimits_of_categoricalEquivalences hCat⟩

/-- **Repleteness of `prLAt` (from target).** If an edge `e` of `catInfinity` is an isomorphism in
the homotopy category and its target belongs to `prLAt`, then `e` (and hence its source) belongs to
`prLAt`. -/
theorem mem_prLAt_of_isIso_target (e : (Δ[1] : SSet.{max u v + 1}) ⟶ catInfinity.{max u v})
    (hIso : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv e))))
    (hTgt : IsPresentableQuasicategory.{u, max u v} (catInfinityEdgeTarget e).1) :
    SSet.yonedaEquiv e ∈ prLAt.{u, v}.obj (op ⦋1⦌) := by
  let C := catInfinityEdgeSource e
  let D := catInfinityEdgeTarget e
  let F : C.1 ⟶ D.1 := catInfinityEdgeFunctor e
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  have heEq : e = ((catInfinity.edgeEquiv C D).symm F).val :=
    congrArg Subtype.val ((catInfinity.edgeEquiv C D).symm_apply_apply
      (catInfinityEdgeAsNerveEdge e)).symm
  have hCat : SSet.categoricalEquivalences F := by
    rw [← isIso_homMk_catInfinity_iff_categoricalEquivalences F]
    rwa [← heEq]
  have hSrc : IsPresentableQuasicategory.{u, max u v} C.1 :=
    (@isPresentableQuasicategory_iff_of_categoricalEquivalences.{u, max u v} C.1 D.1 C.2 D.2 F hCat).2 hTgt
  rw [mem_prLAt_obj_one_iff]
  exact ⟨hSrc, hTgt, preservesSmallColimits_of_categoricalEquivalences hCat⟩

/-- **Repleteness of `prRAt` (from source).** If an edge `e` of `catInfinity` is an isomorphism in
the homotopy category and its source belongs to `prRAt`, then `e` (and hence its target) belongs to
`prRAt`. -/
theorem mem_prRAt_of_isIso_source (e : (Δ[1] : SSet.{max u v + 1}) ⟶ catInfinity.{max u v})
    (hIso : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv e))))
    (hSrc : IsPresentableQuasicategory.{u, max u v} (catInfinityEdgeSource e).1) :
    SSet.yonedaEquiv e ∈ prRAt.{u, v}.obj (op ⦋1⦌) := by
  let C := catInfinityEdgeSource e
  let D := catInfinityEdgeTarget e
  let F : C.1 ⟶ D.1 := catInfinityEdgeFunctor e
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  have heEq : e = ((catInfinity.edgeEquiv C D).symm F).val :=
    congrArg Subtype.val ((catInfinity.edgeEquiv C D).symm_apply_apply
      (catInfinityEdgeAsNerveEdge e)).symm
  have hCat : SSet.categoricalEquivalences F := by
    rw [← isIso_homMk_catInfinity_iff_categoricalEquivalences F]
    rwa [← heEq]
  rw [mem_prRAt_obj_one_iff]
  exact ⟨hSrc, hSrc.of_categoricalEquivalences hCat,
    IsAccessibleFunctor.of_categoricalEquivalences hCat hSrc,
    PreservesSmallLimits.of_categoricalEquivalences hCat⟩

/-- **Repleteness of `prRAt` (from target).** If an edge `e` of `catInfinity` is an isomorphism in
the homotopy category and its target belongs to `prRAt`, then `e` (and hence its source) belongs to
`prRAt`. -/
theorem mem_prRAt_of_isIso_target (e : (Δ[1] : SSet.{max u v + 1}) ⟶ catInfinity.{max u v})
    (hIso : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv e))))
    (hTgt : IsPresentableQuasicategory.{u, max u v} (catInfinityEdgeTarget e).1) :
    SSet.yonedaEquiv e ∈ prRAt.{u, v}.obj (op ⦋1⦌) := by
  let C := catInfinityEdgeSource e
  let D := catInfinityEdgeTarget e
  let F : C.1 ⟶ D.1 := catInfinityEdgeFunctor e
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  have heEq : e = ((catInfinity.edgeEquiv C D).symm F).val :=
    congrArg Subtype.val ((catInfinity.edgeEquiv C D).symm_apply_apply
      (catInfinityEdgeAsNerveEdge e)).symm
  have hCat : SSet.categoricalEquivalences F := by
    rw [← isIso_homMk_catInfinity_iff_categoricalEquivalences F]
    rwa [← heEq]
  have hSrc : IsPresentableQuasicategory.{u, max u v} C.1 :=
    (@isPresentableQuasicategory_iff_of_categoricalEquivalences.{u, max u v} C.1 D.1 C.2 D.2 F hCat).2 hTgt
  rw [mem_prRAt_obj_one_iff]
  exact ⟨hSrc, hTgt,
    IsAccessibleFunctor.of_categoricalEquivalences hCat hSrc,
    PreservesSmallLimits.of_categoricalEquivalences hCat⟩

/-- Repleteness of `prL.{u}` in `largeCatInfinity.{u}`. -/
theorem mem_prL_of_isIso_source (e : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
    (hIso : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv e))))
    (hSrc : IsPresentableQuasicategory.{u, u + 1} (catInfinityEdgeSource e).1) :
    SSet.yonedaEquiv e ∈ prL.{u}.obj (op ⦋1⦌) :=
  mem_prLAt_of_isIso_source.{u, u + 1} e hIso hSrc

/-- Repleteness of `prL.{u}` in `largeCatInfinity.{u}` (from target). -/
theorem mem_prL_of_isIso_target (e : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
    (hIso : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv e))))
    (hTgt : IsPresentableQuasicategory.{u, u + 1} (catInfinityEdgeTarget e).1) :
    SSet.yonedaEquiv e ∈ prL.{u}.obj (op ⦋1⦌) :=
  mem_prLAt_of_isIso_target.{u, u + 1} e hIso hTgt

/-- Repleteness of `prR.{u}` in `largeCatInfinity.{u}`. -/
theorem mem_prR_of_isIso_source (e : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
    (hIso : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv e))))
    (hSrc : IsPresentableQuasicategory.{u, u + 1} (catInfinityEdgeSource e).1) :
    SSet.yonedaEquiv e ∈ prR.{u}.obj (op ⦋1⦌) :=
  mem_prRAt_of_isIso_source.{u, u + 1} e hIso hSrc

/-- Repleteness of `prR.{u}` in `largeCatInfinity.{u}` (from target). -/
theorem mem_prR_of_isIso_target (e : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
    (hIso : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv e))))
    (hTgt : IsPresentableQuasicategory.{u, u + 1} (catInfinityEdgeTarget e).1) :
    SSet.yonedaEquiv e ∈ prR.{u}.obj (op ⦋1⦌) :=
  mem_prRAt_of_isIso_target.{u, u + 1} e hIso hTgt

/-! #### HTT §1.2.11 pullback characterization & quasicategory structure -/

set_option linter.checkUnivs false in
/-- The object predicate on `catInfinity.{max u v}.HomotopyCategory` for `prLAt` and `prRAt`. -/
def prLHomotopyObj : ObjectProperty catInfinity.{max u v}.HomotopyCategory :=
  fun x ↦ IsPresentableQuasicategory.{u, max u v}
    (catInfinity.vertexEquiv (HomotopyCategory.objEquiv x)).1

set_option linter.checkUnivs false in
/-- Morphism predicate on `catInfinity.{max u v}.HomotopyCategory` for `prLAt.{u, v}`. -/
def prLHomotopyHom {x y : catInfinity.{max u v}.HomotopyCategory} (m : x ⟶ y) : Prop :=
  ∃ e : catInfinity.{max u v}.Edge (HomotopyCategory.objEquiv x) (HomotopyCategory.objEquiv y),
    HomotopyCategory.homMk e = m ∧
    PresheafAmbient.PreservesSmallColimits.{u, max u v}
      (catInfinityEdgeFunctor (SSet.yonedaEquiv.symm e.edge))

set_option linter.checkUnivs false in
/-- Morphism predicate on `catInfinity.{max u v}.HomotopyCategory` for `prRAt.{u, v}`. -/
def prRHomotopyHom {x y : catInfinity.{max u v}.HomotopyCategory} (m : x ⟶ y) : Prop :=
  ∃ e : catInfinity.{max u v}.Edge (HomotopyCategory.objEquiv x) (HomotopyCategory.objEquiv y),
    HomotopyCategory.homMk e = m ∧
    IsAccessibleFunctor.{u, max u v}
      (catInfinityEdgeFunctor (SSet.yonedaEquiv.symm e.edge)) ∧
    PreservesSmallLimits.{u, max u v}
      (catInfinityEdgeFunctor (SSet.yonedaEquiv.symm e.edge))

private def catInfinityNerveEdgeOfEdge {x y : catInfinity.{w} _⦋0⦌}
    (e : catInfinity.{w}.Edge x y) :
    CoherentNerveEdge (C := catInfinitySimplicial.{w})
      (catInfinity.vertexEquiv x) (catInfinity.vertexEquiv y) :=
  ⟨SSet.yonedaEquiv.symm e.edge,
    by rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; exact congrArg _ e.src_eq,
    by rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; exact congrArg _ e.tgt_eq⟩

private theorem catInfinityEdgeFunctor_eq_of_edge {x y : catInfinity.{w} _⦋0⦌}
    (e : catInfinity.{w}.Edge x y) :
    let C := catInfinity.vertexEquiv x
    let D := catInfinity.vertexEquiv y
    let eMap : (Δ[1] : SSet.{w + 1}) ⟶ catInfinity.{w} := SSet.yonedaEquiv.symm e.edge
    let F : C.1 ⟶ D.1 := catInfinity.edgeEquiv C D (catInfinityNerveEdgeOfEdge e)
    ∃ (hC : catInfinityEdgeSource eMap = C) (hD : catInfinityEdgeTarget eMap = D),
      catInfinityEdgeFunctor eMap =
        eqToHom (congrArg Subtype.val hC) ≫ F ≫ eqToHom (congrArg Subtype.val hD.symm) := by
  intro C D eMap F
  exact catInfinityEdgeFunctor_eq_of_edgeEquiv (F := F)
    (congrArg Subtype.val ((catInfinity.edgeEquiv C D).symm_apply_apply
      (catInfinityNerveEdgeOfEdge e)).symm)

/-- Membership of an edge in `prLAt` depends only on its homotopy-category morphism class. -/
theorem prLHomotopyHom_homMk_iff {x y : catInfinity.{max u v} _⦋0⦌}
    (e : catInfinity.{max u v}.Edge x y) :
    prLHomotopyHom.{u, v} (HomotopyCategory.homMk e) ↔
      PresheafAmbient.PreservesSmallColimits.{u, max u v}
        (catInfinityEdgeFunctor (SSet.yonedaEquiv.symm e.edge)) := by
  constructor
  · rintro ⟨e', he', hCol⟩
    let D := catInfinity.vertexEquiv (HomotopyCategory.objEquiv (HomotopyCategory.mk y))
    let : D.1.Quasicategory := D.2
    have hAreHom := catInfinity_areHomotopic_of_homMk_eq e' e he'
    obtain ⟨hC', hD', hEq'⟩ := catInfinityEdgeFunctor_eq_of_edge e'
    obtain ⟨hC, hD, hEq⟩ := catInfinityEdgeFunctor_eq_of_edge e
    rw [hEq', preservesSmallColimits_conj_eqToHom] at hCol
    rw [hEq, preservesSmallColimits_conj_eqToHom]
    exact (preservesSmallColimits_iff_of_areHomotopic hAreHom).1 hCol
  · intro hCol
    exact ⟨e, rfl, hCol⟩

/-- Membership of an edge in `prRAt` depends only on its homotopy-category morphism class. -/
theorem prRHomotopyHom_homMk_iff {x y : catInfinity.{max u v} _⦋0⦌}
    (e : catInfinity.{max u v}.Edge x y) :
    prRHomotopyHom.{u, v} (HomotopyCategory.homMk e) ↔
      IsAccessibleFunctor.{u, max u v}
        (catInfinityEdgeFunctor (SSet.yonedaEquiv.symm e.edge)) ∧
      PreservesSmallLimits.{u, max u v}
        (catInfinityEdgeFunctor (SSet.yonedaEquiv.symm e.edge)) := by
  constructor
  · rintro ⟨e', he', hAcc, hLim⟩
    let D := catInfinity.vertexEquiv (HomotopyCategory.objEquiv (HomotopyCategory.mk y))
    let : D.1.Quasicategory := D.2
    have hAreHom := catInfinity_areHomotopic_of_homMk_eq e' e he'
    obtain ⟨hC', hD', hEq'⟩ := catInfinityEdgeFunctor_eq_of_edge e'
    obtain ⟨hC, hD, hEq⟩ := catInfinityEdgeFunctor_eq_of_edge e
    rw [hEq', isAccessibleFunctor_conj_eqToHom] at hAcc
    rw [hEq', preservesSmallLimits_conj_eqToHom] at hLim
    rw [hEq, isAccessibleFunctor_conj_eqToHom, preservesSmallLimits_conj_eqToHom]
    exact ⟨(isAccessibleFunctor_iff_of_areHomotopic hAreHom).1 hAcc,
      (preservesSmallLimits_iff_of_areHomotopic hAreHom).1 hLim⟩
  · rintro ⟨hAcc, hLim⟩
    exact ⟨e, rfl, hAcc, hLim⟩

theorem prLHomotopyHom_comp {x y z : catInfinity.{max u v}.HomotopyCategory}
    {m₁ : x ⟶ y} {m₂ : y ⟶ z}
    (hm₁ : prLHomotopyHom.{u, v} m₁) (hm₂ : prLHomotopyHom.{u, v} m₂) :
    prLHomotopyHom.{u, v} (m₁ ≫ m₂) := by
  obtain ⟨e₁, he₁, hCol₁⟩ := hm₁
  obtain ⟨e₂, he₂, hCol₂⟩ := hm₂
  obtain ⟨⟨p, hp⟩⟩ := Truncated.Quasicategory₂.fill21 e₁.toTruncated e₂.toTruncated
  let e₃ := Edge.ofTruncated p
  let cs : Edge.CompStruct e₁ e₂ e₃ := Edge.CompStruct.ofTruncated hp
  have hComp : HomotopyCategory.homMk e₃ = m₁ ≫ m₂ := by
    rw [← he₁, ← he₂]
    exact (HomotopyCategory.homMk_comp_homMk cs).symm
  refine ⟨e₃, hComp, ?_⟩
  let C₀ := catInfinity.vertexEquiv (HomotopyCategory.objEquiv x)
  let C₁ := catInfinity.vertexEquiv (HomotopyCategory.objEquiv y)
  let C₂ := catInfinity.vertexEquiv (HomotopyCategory.objEquiv z)
  let : C₂.1.Quasicategory := C₂.2
  let f : C₀.1 ⟶ C₁.1 := catInfinity.edgeEquiv C₀ C₁ (catInfinityNerveEdgeOfEdge e₁)
  let g : C₁.1 ⟶ C₂.1 := catInfinity.edgeEquiv C₁ C₂ (catInfinityNerveEdgeOfEdge e₂)
  let h : C₀.1 ⟶ C₂.1 := catInfinity.edgeEquiv C₀ C₂ (catInfinityNerveEdgeOfEdge e₃)
  let σ : (Δ[2] : SSet.{max u v + 1}) ⟶ catInfinity.{max u v} := SSet.yonedaEquiv.symm cs.simplex
  have hδ (i : Fin 3) : stdSimplex.δ i ≫ σ =
      SSet.yonedaEquiv.symm (catInfinity.{max u v}.δ i cs.simplex) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  have hf : stdSimplex.δ (2 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv C₀ C₁).symm f).val := by
    rw [hδ 2, cs.d₂]
    exact (congrArg Subtype.val ((catInfinity.edgeEquiv C₀ C₁).symm_apply_apply
      (catInfinityNerveEdgeOfEdge e₁))).symm
  have hg : stdSimplex.δ (0 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv C₁ C₂).symm g).val := by
    rw [hδ 0, cs.d₀]
    exact (congrArg Subtype.val ((catInfinity.edgeEquiv C₁ C₂).symm_apply_apply
      (catInfinityNerveEdgeOfEdge e₂))).symm
  have hh : stdSimplex.δ (1 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv C₀ C₂).symm h).val := by
    rw [hδ 1, cs.d₁]
    exact (congrArg Subtype.val ((catInfinity.edgeEquiv C₀ C₂).symm_apply_apply
      (catInfinityNerveEdgeOfEdge e₃))).symm
  have hHom : AreHomotopic h (f ≫ g) := catInfinity_twoSimplex_areHomotopic σ hf hg hh
  obtain ⟨_, _, hEq₁⟩ := catInfinityEdgeFunctor_eq_of_edge e₁
  obtain ⟨_, _, hEq₂⟩ := catInfinityEdgeFunctor_eq_of_edge e₂
  obtain ⟨_, _, hEq₃⟩ := catInfinityEdgeFunctor_eq_of_edge e₃
  rw [hEq₁, preservesSmallColimits_conj_eqToHom] at hCol₁
  rw [hEq₂, preservesSmallColimits_conj_eqToHom] at hCol₂
  rw [hEq₃, preservesSmallColimits_conj_eqToHom]
  exact (preservesSmallColimits_iff_of_areHomotopic hHom).2
    (preservesSmallColimits_comp hCol₁ hCol₂)

theorem prRHomotopyHom_comp {x y z : catInfinity.{max u v}.HomotopyCategory}
    {m₁ : x ⟶ y} {m₂ : y ⟶ z}
    (hm₁ : prRHomotopyHom.{u, v} m₁) (hm₂ : prRHomotopyHom.{u, v} m₂) :
    prRHomotopyHom.{u, v} (m₁ ≫ m₂) := by
  obtain ⟨e₁, he₁, hAcc₁, hLim₁⟩ := hm₁
  obtain ⟨e₂, he₂, hAcc₂, hLim₂⟩ := hm₂
  obtain ⟨⟨p, hp⟩⟩ := Truncated.Quasicategory₂.fill21 e₁.toTruncated e₂.toTruncated
  let e₃ := Edge.ofTruncated p
  let cs : Edge.CompStruct e₁ e₂ e₃ := Edge.CompStruct.ofTruncated hp
  have hComp : HomotopyCategory.homMk e₃ = m₁ ≫ m₂ := by
    rw [← he₁, ← he₂]
    exact (HomotopyCategory.homMk_comp_homMk cs).symm
  refine ⟨e₃, hComp, ?_⟩
  let C₀ := catInfinity.vertexEquiv (HomotopyCategory.objEquiv x)
  let C₁ := catInfinity.vertexEquiv (HomotopyCategory.objEquiv y)
  let C₂ := catInfinity.vertexEquiv (HomotopyCategory.objEquiv z)
  let : C₂.1.Quasicategory := C₂.2
  let f : C₀.1 ⟶ C₁.1 := catInfinity.edgeEquiv C₀ C₁ (catInfinityNerveEdgeOfEdge e₁)
  let g : C₁.1 ⟶ C₂.1 := catInfinity.edgeEquiv C₁ C₂ (catInfinityNerveEdgeOfEdge e₂)
  let h : C₀.1 ⟶ C₂.1 := catInfinity.edgeEquiv C₀ C₂ (catInfinityNerveEdgeOfEdge e₃)
  let σ : (Δ[2] : SSet.{max u v + 1}) ⟶ catInfinity.{max u v} := SSet.yonedaEquiv.symm cs.simplex
  have hδ (i : Fin 3) : stdSimplex.δ i ≫ σ =
      SSet.yonedaEquiv.symm (catInfinity.{max u v}.δ i cs.simplex) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  have hf : stdSimplex.δ (2 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv C₀ C₁).symm f).val := by
    rw [hδ 2, cs.d₂]
    exact (congrArg Subtype.val ((catInfinity.edgeEquiv C₀ C₁).symm_apply_apply
      (catInfinityNerveEdgeOfEdge e₁))).symm
  have hg : stdSimplex.δ (0 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv C₁ C₂).symm g).val := by
    rw [hδ 0, cs.d₀]
    exact (congrArg Subtype.val ((catInfinity.edgeEquiv C₁ C₂).symm_apply_apply
      (catInfinityNerveEdgeOfEdge e₂))).symm
  have hh : stdSimplex.δ (1 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv C₀ C₂).symm h).val := by
    rw [hδ 1, cs.d₁]
    exact (congrArg Subtype.val ((catInfinity.edgeEquiv C₀ C₂).symm_apply_apply
      (catInfinityNerveEdgeOfEdge e₃))).symm
  have hHom : AreHomotopic h (f ≫ g) := catInfinity_twoSimplex_areHomotopic σ hf hg hh
  obtain ⟨_, _, hEq₁⟩ := catInfinityEdgeFunctor_eq_of_edge e₁
  obtain ⟨_, _, hEq₂⟩ := catInfinityEdgeFunctor_eq_of_edge e₂
  obtain ⟨_, _, hEq₃⟩ := catInfinityEdgeFunctor_eq_of_edge e₃
  rw [hEq₁, isAccessibleFunctor_conj_eqToHom] at hAcc₁
  rw [hEq₁, preservesSmallLimits_conj_eqToHom] at hLim₁
  rw [hEq₂, isAccessibleFunctor_conj_eqToHom] at hAcc₂
  rw [hEq₂, preservesSmallLimits_conj_eqToHom] at hLim₂
  rw [hEq₃, isAccessibleFunctor_conj_eqToHom, preservesSmallLimits_conj_eqToHom]
  exact ⟨(isAccessibleFunctor_iff_of_areHomotopic hHom).2 (hAcc₁.comp hAcc₂),
    (preservesSmallLimits_iff_of_areHomotopic hHom).2 (PreservesSmallLimits.comp hLim₁ hLim₂)⟩

set_option linter.checkUnivs false in
/-- The ordinary homotopy subcategory `(hCat_∞)^L ⊆ h(catInfinity.{max u v})` of HTT §1.2.11 /
Definition 5.5.3.1. -/
structure PrLHomotopyCat where
  obj : catInfinity.{max u v}.HomotopyCategory
  presentable : prLHomotopyObj.{u, v} obj

instance : Category (PrLHomotopyCat.{u, v}) where
  Hom X Y := { m : X.obj ⟶ Y.obj // prLHomotopyHom.{u, v} m }
  id X := ⟨𝟙 X.obj, by
    let x := HomotopyCategory.objEquiv X.obj
    have hId : HomotopyCategory.homMk (Edge.id x) = 𝟙 X.obj := by
      change HomotopyCategory.homMk (Edge.id x) = 𝟙 (HomotopyCategory.mk x)
      exact HomotopyCategory.homMk_id x
    refine ⟨Edge.id x, hId, ?_⟩
    have hConst : SSet.yonedaEquiv.symm (Edge.id x).edge =
        (SSet.const x : (Δ[1] : SSet.{max u v + 1}) ⟶ catInfinity.{max u v}) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, yonedaEquiv_const_one]
    rw [preservesSmallColimits_catInfinityEdgeFunctor_of_eq.{u, v} hConst]
    obtain ⟨_, _, hF⟩ := catInfinityEdgeFunctor_const x
    rw [hF]; exact preservesSmallColimits_eqToHom _⟩
  comp f g := ⟨f.1 ≫ g.1, prLHomotopyHom_comp f.2 g.2⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

/-- Inclusion functor from `PrLHomotopyCat.{u, v}` into `catInfinity.{max u v}.HomotopyCategory`. -/
def prLHomotopyInclusion : PrLHomotopyCat.{u, v} ⥤ catInfinity.{max u v}.HomotopyCategory where
  obj X := X.obj
  map f := f.1

instance : prLHomotopyInclusion.{u, v}.Faithful where
  map_injective h := Subtype.ext h

theorem prLHomotopyInclusion_obj_injective :
    Function.Injective prLHomotopyInclusion.{u, v}.obj := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ h
  cases h; rfl

set_option linter.checkUnivs false in
/-- The ordinary homotopy subcategory `(hCat_∞)^R ⊆ h(catInfinity.{max u v})` of HTT §1.2.11 /
Definition 5.5.3.1. -/
structure PrRHomotopyCat where
  obj : catInfinity.{max u v}.HomotopyCategory
  presentable : prLHomotopyObj.{u, v} obj

instance : Category (PrRHomotopyCat.{u, v}) where
  Hom X Y := { m : X.obj ⟶ Y.obj // prRHomotopyHom.{u, v} m }
  id X := ⟨𝟙 X.obj, by
    let x := HomotopyCategory.objEquiv X.obj
    have hId : HomotopyCategory.homMk (Edge.id x) = 𝟙 X.obj := by
      change HomotopyCategory.homMk (Edge.id x) = 𝟙 (HomotopyCategory.mk x)
      exact HomotopyCategory.homMk_id x
    refine ⟨Edge.id x, hId, ?_⟩
    let e₀ : (Δ[1] : SSet.{max u v + 1}) ⟶ catInfinity.{max u v} := SSet.const x
    have hConst : SSet.yonedaEquiv.symm (Edge.id x).edge = e₀ := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, yonedaEquiv_const_one]
    rw [isAccessibleFunctor_catInfinityEdgeFunctor_of_eq.{u, v} hConst,
      preservesSmallLimits_catInfinityEdgeFunctor_of_eq.{u, v} hConst]
    obtain ⟨h0, _, hF⟩ := catInfinityEdgeFunctor_const x
    change IsAccessibleFunctor.{u, max u v} (catInfinityEdgeFunctor e₀) ∧
      PreservesSmallLimits.{u, max u v} (catInfinityEdgeFunctor e₀)
    rw [hF]
    let : (catInfinityEdgeSource e₀).1.Quasicategory := (catInfinityEdgeSource e₀).2
    have hP : IsPresentableQuasicategory.{u, max u v} (catInfinityEdgeSource e₀).1 :=
      h0.symm ▸ X.presentable
    exact ⟨isAccessibleFunctor_eqToHom _ hP, preservesSmallLimits_eqToHom _⟩⟩
  comp f g := ⟨f.1 ≫ g.1, prRHomotopyHom_comp f.2 g.2⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

/-- Inclusion functor from `PrRHomotopyCat.{u, v}` into `catInfinity.{max u v}.HomotopyCategory`. -/
def prRHomotopyInclusion : PrRHomotopyCat.{u, v} ⥤ catInfinity.{max u v}.HomotopyCategory where
  obj X := X.obj
  map f := f.1

instance : prRHomotopyInclusion.{u, v}.Faithful where
  map_injective h := Subtype.ext h

theorem prRHomotopyInclusion_obj_injective :
    Function.Injective prRHomotopyInclusion.{u, v}.obj := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ h
  cases h; rfl

private theorem homProp_of_mk₁_eq {C : Type*} [Category C]
    (P : ∀ {x y : C}, (x ⟶ y) → Prop)
    {a b a' b' : C} {m : a ⟶ b} {m' : a' ⟶ b'}
    (h : ComposableArrows.mk₁ m = ComposableArrows.mk₁ m') :
    P m ↔ P m' := by
  have ha : a = a' := CategoryTheory.Functor.congr_obj h 0
  have hb : b = b' := CategoryTheory.Functor.congr_obj h 1
  subst ha hb
  have hm : m = m' := by
    have := CategoryTheory.Functor.congr_hom h (homOfLE (by decide : (0 : Fin 2) ≤ 1))
    simpa using this
  rw [hm]

private theorem nerve_unit_obj_vertex {C : SSet.{w}} {d : SimplexCategoryᵒᵖ}
    (σ : C.obj d) (i : Fin (d.unop.len + 1)) :
    ((nerveAdjunction.unit.app C).app d σ).obj i =
      SSet.HomotopyCategory.mk (C.map (SimplexCategory.const ⦋0⦌ d.unop i).op σ) := by
  have h := congrArg nerveEquiv
    ((nerveAdjunction.unit.app C).naturality_apply (SimplexCategory.const ⦋0⦌ d.unop i).op σ)
  exact h.symm.trans (nerveAdjunction_unit_vertex _)

private theorem nerve_unit_arrow_mk₁ {C : SSet.{w}} {d : SimplexCategoryᵒᵖ}
    (σ : C.obj d) {a b : Fin (d.unop.len + 1)} (f : a ⟶ b) :
    ComposableArrows.mk₁ (((nerveAdjunction.unit.app C).app d σ).map f) =
      ComposableArrows.mk₁ (HomotopyCategory.homMk
        (Edge.mk' (C.map (SimplexCategory.mkOfLe a b (leOfHom f)).op σ))) := by
  let θ : ⦋1⦌ ⟶ d.unop := SimplexCategory.mkOfLe a b (leOfHom f)
  let uσ := (nerveAdjunction.unit.app C).app d σ
  have hFace : (nerve C.HomotopyCategory).map θ.op uσ = ComposableArrows.mk₁ (uσ.map f) := by
    refine ComposableArrows.ext₁ rfl rfl ?_
    let F : Fin 2 ⥤ Fin (d.unop.len + 1) := (SimplexCategory.toCat.map θ).toFunctor
    have hf : F.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) = f := Subsingleton.elim _ _
    change uσ.map (F.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) =
      𝟙 (uσ.obj a) ≫ uσ.map f ≫ 𝟙 (uσ.obj b)
    simp only [hf, Category.id_comp, Category.comp_id]
    rfl
  have hNat : (nerveAdjunction.unit.app C).app (op ⦋1⦌) (C.map θ.op σ) =
      (nerve C.HomotopyCategory).map θ.op uσ :=
    (nerveAdjunction.unit.app C).naturality_apply θ.op σ
  exact hFace.symm.trans (hNat.symm.trans (nerveAdjunction_unit_edge (C.map θ.op σ)))

private theorem stdSimplex_map_comp_yonedaSymm {C : SSet.{w}} {d : SimplexCategoryᵒᵖ}
    {k : SimplexCategory} (α : k ⟶ d.unop) (σ : C.obj d) :
    stdSimplex.map α ≫ SSet.yonedaEquiv.symm σ = SSet.yonedaEquiv.symm (C.map α.op σ) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]

/-- `prLAt.{u, v}` coincides identically with the HTT §1.2.11 homotopy subcategory defined by
`prLHomotopyInclusion.{u, v}`. -/
theorem prLAt_eq_homotopySubcategory :
    prLAt.{u, v} = homotopySubcategory prLHomotopyInclusion.{u, v} := by
  ext n σ
  let uσ := (nerveAdjunction.unit.app catInfinity.{max u v}).app n σ
  change σ ∈ prLAt.{u, v}.obj n ↔
    ∃ r : (nerve PrLHomotopyCat.{u, v}).obj n, r ⋙ prLHomotopyInclusion.{u, v} = uσ
  constructor
  · rintro ⟨hV, hE⟩
    let r : (nerve PrLHomotopyCat.{u, v}).obj n :=
      { obj := fun i ↦ ⟨uσ.obj i, by
          rw [nerve_unit_obj_vertex σ i]
          have hi := hV (SimplexCategory.const ⦋0⦌ n.unop i)
          rw [stdSimplex_map_comp_yonedaSymm] at hi
          change IsPresentableQuasicategory.{u, max u v}
            (catInfinity.vertexEquiv (SSet.yonedaEquiv (SSet.yonedaEquiv.symm _))).1 at hi
          rw [Equiv.apply_symm_apply] at hi
          exact hi⟩
        map := fun {a b} f ↦ ⟨uσ.map f, by
          rw [homProp_of_mk₁_eq (@prLHomotopyHom.{u, v}) (nerve_unit_arrow_mk₁ σ f),
            prLHomotopyHom_homMk_iff]
          let θ := SimplexCategory.mkOfLe a b (leOfHom f)
          change PresheafAmbient.PreservesSmallColimits.{u, max u v}
            (catInfinityEdgeFunctor (SSet.yonedaEquiv.symm (catInfinity.{max u v}.map θ.op σ)))
          exact (preservesSmallColimits_catInfinityEdgeFunctor_of_eq.{u, v}
            (stdSimplex_map_comp_yonedaSymm θ σ)).1 (fun {K} _ q hq ↦ hE θ q hq)⟩
        map_id := fun a ↦ Subtype.ext (uσ.map_id a)
        map_comp := fun f g ↦ Subtype.ext (uσ.map_comp f g) }
    refine ⟨r, CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a b f ↦ ?_⟩
    simp [r, prLHomotopyInclusion]
    exact (Category.id_comp _).symm
  · rintro ⟨r, hr⟩
    refine ⟨fun i ↦ ?_, fun θ ↦ ?_⟩
    · have hiEq : i = SimplexCategory.const ⦋0⦌ n.unop (i.toOrderHom 0) := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a; fin_cases a; rfl
      rw [hiEq, stdSimplex_map_comp_yonedaSymm]
      have hObj : (r.obj (i.toOrderHom 0)).obj = uσ.obj (i.toOrderHom 0) :=
        CategoryTheory.Functor.congr_obj hr (i.toOrderHom 0)
      have hPres := (r.obj (i.toOrderHom 0)).presentable
      change IsPresentableQuasicategory.{u, max u v}
        (catInfinity.vertexEquiv (HomotopyCategory.objEquiv (r.obj (i.toOrderHom 0)).obj)).1 at hPres
      rw [hObj, nerve_unit_obj_vertex] at hPres
      change IsPresentableQuasicategory.{u, max u v}
        (catInfinity.vertexEquiv (SSet.yonedaEquiv (SSet.yonedaEquiv.symm _))).1
      rw [Equiv.apply_symm_apply]
      exact hPres
    · have hle : θ.toOrderHom 0 ≤ θ.toOrderHom 1 := θ.toOrderHom.monotone (by decide)
      have hθEq : θ = SimplexCategory.mkOfLe (θ.toOrderHom 0) (θ.toOrderHom 1) hle := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a; fin_cases a <;> rfl
      let θ' : ⦋1⦌ ⟶ n.unop := SimplexCategory.mkOfLe (θ.toOrderHom 0) (θ.toOrderHom 1) hle
      have hEdge : PresheafAmbient.PreservesSmallColimits.{u, max u v}
          (catInfinityEdgeFunctor (SSet.yonedaEquiv.symm (catInfinity.{max u v}.map θ'.op σ))) := by
        apply (prLHomotopyHom_homMk_iff.{u, v} (Edge.mk' (catInfinity.{max u v}.map θ'.op σ))).1
        rw [← homProp_of_mk₁_eq (@prLHomotopyHom.{u, v}) (nerve_unit_arrow_mk₁ σ (homOfLE hle))]
        have hMk : ComposableArrows.mk₁ ((r.map (homOfLE hle)).1) =
            ComposableArrows.mk₁ (uσ.map (homOfLE hle)) :=
          congrArg (fun F : ComposableArrows catInfinity.{max u v}.HomotopyCategory n.unop.len ↦
            ComposableArrows.mk₁ (F.map (homOfLE hle))) hr
        exact (homProp_of_mk₁_eq (@prLHomotopyHom.{u, v}) hMk).1 (r.map (homOfLE hle)).2
      intro K _ q hq
      exact (preservesSmallColimits_catInfinityEdgeFunctor_of_eq.{u, v}
        ((congrArg (fun α ↦ stdSimplex.map α ≫ SSet.yonedaEquiv.symm σ) hθEq).trans
          (stdSimplex_map_comp_yonedaSymm θ' σ))).2 hEdge q hq

/-- `prRAt.{u, v}` coincides identically with the HTT §1.2.11 homotopy subcategory defined by
`prRHomotopyInclusion.{u, v}`. -/
theorem prRAt_eq_homotopySubcategory :
    prRAt.{u, v} = homotopySubcategory prRHomotopyInclusion.{u, v} := by
  ext n σ
  let uσ := (nerveAdjunction.unit.app catInfinity.{max u v}).app n σ
  change σ ∈ prRAt.{u, v}.obj n ↔
    ∃ r : (nerve PrRHomotopyCat.{u, v}).obj n, r ⋙ prRHomotopyInclusion.{u, v} = uσ
  constructor
  · rintro ⟨hV, hE⟩
    let r : (nerve PrRHomotopyCat.{u, v}).obj n :=
      { obj := fun i ↦ ⟨uσ.obj i, by
          rw [nerve_unit_obj_vertex σ i]
          have hi := hV (SimplexCategory.const ⦋0⦌ n.unop i)
          rw [stdSimplex_map_comp_yonedaSymm] at hi
          change IsPresentableQuasicategory.{u, max u v}
            (catInfinity.vertexEquiv (SSet.yonedaEquiv (SSet.yonedaEquiv.symm _))).1 at hi
          rw [Equiv.apply_symm_apply] at hi
          exact hi⟩
        map := fun {a b} f ↦ ⟨uσ.map f, by
          rw [homProp_of_mk₁_eq (@prRHomotopyHom.{u, v}) (nerve_unit_arrow_mk₁ σ f),
            prRHomotopyHom_homMk_iff]
          let θ := SimplexCategory.mkOfLe a b (leOfHom f)
          exact ⟨(isAccessibleFunctor_catInfinityEdgeFunctor_of_eq.{u, v}
              (stdSimplex_map_comp_yonedaSymm θ σ)).1 (hE θ).1,
            (preservesSmallLimits_catInfinityEdgeFunctor_of_eq.{u, v}
              (stdSimplex_map_comp_yonedaSymm θ σ)).1 (fun {K} _ q hq ↦ (hE θ).2 q hq)⟩⟩
        map_id := fun a ↦ Subtype.ext (uσ.map_id a)
        map_comp := fun f g ↦ Subtype.ext (uσ.map_comp f g) }
    refine ⟨r, CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a b f ↦ ?_⟩
    simp [r, prRHomotopyInclusion]
    exact (Category.id_comp _).symm
  · rintro ⟨r, hr⟩
    refine ⟨fun i ↦ ?_, fun θ ↦ ?_⟩
    · have hiEq : i = SimplexCategory.const ⦋0⦌ n.unop (i.toOrderHom 0) := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a; fin_cases a; rfl
      rw [hiEq, stdSimplex_map_comp_yonedaSymm]
      have hObj : (r.obj (i.toOrderHom 0)).obj = uσ.obj (i.toOrderHom 0) :=
        CategoryTheory.Functor.congr_obj hr (i.toOrderHom 0)
      have hPres := (r.obj (i.toOrderHom 0)).presentable
      change IsPresentableQuasicategory.{u, max u v}
        (catInfinity.vertexEquiv (HomotopyCategory.objEquiv (r.obj (i.toOrderHom 0)).obj)).1 at hPres
      rw [hObj, nerve_unit_obj_vertex] at hPres
      change IsPresentableQuasicategory.{u, max u v}
        (catInfinity.vertexEquiv (SSet.yonedaEquiv (SSet.yonedaEquiv.symm _))).1
      rw [Equiv.apply_symm_apply]
      exact hPres
    · have hle : θ.toOrderHom 0 ≤ θ.toOrderHom 1 := θ.toOrderHom.monotone (by decide)
      have hθEq : θ = SimplexCategory.mkOfLe (θ.toOrderHom 0) (θ.toOrderHom 1) hle := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a; fin_cases a <;> rfl
      let θ' : ⦋1⦌ ⟶ n.unop := SimplexCategory.mkOfLe (θ.toOrderHom 0) (θ.toOrderHom 1) hle
      have hEdge : IsAccessibleFunctor.{u, max u v}
            (catInfinityEdgeFunctor (SSet.yonedaEquiv.symm (catInfinity.{max u v}.map θ'.op σ))) ∧
          PreservesSmallLimits.{u, max u v}
            (catInfinityEdgeFunctor (SSet.yonedaEquiv.symm (catInfinity.{max u v}.map θ'.op σ))) := by
        apply (prRHomotopyHom_homMk_iff.{u, v} (Edge.mk' (catInfinity.{max u v}.map θ'.op σ))).1
        rw [← homProp_of_mk₁_eq (@prRHomotopyHom.{u, v}) (nerve_unit_arrow_mk₁ σ (homOfLE hle))]
        have hMk : ComposableArrows.mk₁ ((r.map (homOfLE hle)).1) =
            ComposableArrows.mk₁ (uσ.map (homOfLE hle)) :=
          congrArg (fun F : ComposableArrows catInfinity.{max u v}.HomotopyCategory n.unop.len ↦
            ComposableArrows.mk₁ (F.map (homOfLE hle))) hr
        exact (homProp_of_mk₁_eq (@prRHomotopyHom.{u, v}) hMk).1 (r.map (homOfLE hle)).2
      have hMapEq := (congrArg (fun α ↦ stdSimplex.map α ≫ SSet.yonedaEquiv.symm σ) hθEq).trans
        (stdSimplex_map_comp_yonedaSymm θ' σ)
      exact ⟨(isAccessibleFunctor_catInfinityEdgeFunctor_of_eq.{u, v} hMapEq).2 hEdge.1,
        (preservesSmallLimits_catInfinityEdgeFunctor_of_eq.{u, v} hMapEq).2 hEdge.2⟩

/-- The inclusion `prLAt.{u, v}.ι : prLAt ⟶ catInfinity` is an inner fibration. -/
theorem innerFibration_prLAt_ι : InnerFibration prLAt.{u, v}.ι := by
  rw [prLAt_eq_homotopySubcategory.{u, v}]
  exact innerFibration_homotopySubcategory_ι prLHomotopyInclusion.{u, v}
    prLHomotopyInclusion_obj_injective.{u, v}

/-- The inclusion `prRAt.{u, v}.ι : prRAt ⟶ catInfinity` is an inner fibration. -/
theorem innerFibration_prRAt_ι : InnerFibration prRAt.{u, v}.ι := by
  rw [prRAt_eq_homotopySubcategory.{u, v}]
  exact innerFibration_homotopySubcategory_ι prRHomotopyInclusion.{u, v}
    prRHomotopyInclusion_obj_injective.{u, v}

/-- The inclusion `prL.{u}.ι : prL ⟶ largeCatInfinity` is an inner fibration. -/
theorem innerFibration_prL_ι : InnerFibration prL.{u}.ι :=
  innerFibration_prLAt_ι.{u, u + 1}

/-- The inclusion `prR.{u}.ι : prR ⟶ largeCatInfinity` is an inner fibration. -/
theorem innerFibration_prR_ι : InnerFibration prR.{u}.ι :=
  innerFibration_prRAt_ι.{u, u + 1}

/-- `prLAt.{u, v}` is a quasicategory. -/
instance quasicategory_prLAt : (prLAt.{u, v} : SSet.{max u v + 1}).Quasicategory := by
  rw [prLAt_eq_homotopySubcategory.{u, v}]
  exact quasicategory_homotopySubcategory prLHomotopyInclusion.{u, v}
    prLHomotopyInclusion_obj_injective.{u, v}

/-- `prRAt.{u, v}` is a quasicategory. -/
instance quasicategory_prRAt : (prRAt.{u, v} : SSet.{max u v + 1}).Quasicategory := by
  rw [prRAt_eq_homotopySubcategory.{u, v}]
  exact quasicategory_homotopySubcategory prRHomotopyInclusion.{u, v}
    prRHomotopyInclusion_obj_injective.{u, v}

/-- `prL.{u}` is a quasicategory. -/
instance quasicategory_prL : (prL.{u} : SSet.{u + 2}).Quasicategory :=
  quasicategory_prLAt.{u, u + 1}

/-- `prR.{u}` is a quasicategory. -/
instance quasicategory_prR : (prR.{u} : SSet.{u + 2}).Quasicategory :=
  quasicategory_prRAt.{u, u + 1}

/-- **HTT §1.2.11 pullback characterization for `prLAt`.** `prLAt.{u, v}` is the simplicial pullback
of `nerve PrLHomotopyCat.{u, v} ⟶ nerve catInfinity.{max u v}.HomotopyCategory` along
`nerveAdjunction.unit.app catInfinity.{max u v}`. -/
def prLAtPullbackIso :
    (prLAt.{u, v} : SSet.{max u v + 1}) ≅
      pullback (nerveAdjunction.unit.app catInfinity.{max u v})
        (nerveMap prLHomotopyInclusion.{u, v}) :=
  eqToIso (congrArg Subcomplex.toSSet prLAt_eq_homotopySubcategory.{u, v}) ≪≫
    homotopySubcategoryIsoPullback prLHomotopyInclusion.{u, v}
      prLHomotopyInclusion_obj_injective.{u, v}

theorem prLAtPullbackIso_hom_fst :
    prLAtPullbackIso.{u, v}.hom ≫
        pullback.fst (nerveAdjunction.unit.app catInfinity.{max u v})
          (nerveMap prLHomotopyInclusion.{u, v}) =
      prLAt.{u, v}.ι := by
  unfold prLAtPullbackIso
  rw [Iso.trans_hom, Category.assoc, homotopySubcategoryIsoPullback_hom_fst]
  have h : ∀ {A B : (catInfinity.{max u v}).Subcomplex} (hAB : A = B),
      (eqToIso (congrArg Subcomplex.toSSet hAB)).hom ≫ B.ι = A.ι := by
    rintro A _ rfl; exact Category.id_comp _
  exact h prLAt_eq_homotopySubcategory.{u, v}

/-- **HTT §1.2.11 pullback characterization for `prRAt`.** `prRAt.{u, v}` is the simplicial pullback
of `nerve PrRHomotopyCat.{u, v} ⟶ nerve catInfinity.{max u v}.HomotopyCategory` along
`nerveAdjunction.unit.app catInfinity.{max u v}`. -/
def prRAtPullbackIso :
    (prRAt.{u, v} : SSet.{max u v + 1}) ≅
      pullback (nerveAdjunction.unit.app catInfinity.{max u v})
        (nerveMap prRHomotopyInclusion.{u, v}) :=
  eqToIso (congrArg Subcomplex.toSSet prRAt_eq_homotopySubcategory.{u, v}) ≪≫
    homotopySubcategoryIsoPullback prRHomotopyInclusion.{u, v}
      prRHomotopyInclusion_obj_injective.{u, v}

theorem prRAtPullbackIso_hom_fst :
    prRAtPullbackIso.{u, v}.hom ≫
        pullback.fst (nerveAdjunction.unit.app catInfinity.{max u v})
          (nerveMap prRHomotopyInclusion.{u, v}) =
      prRAt.{u, v}.ι := by
  unfold prRAtPullbackIso
  rw [Iso.trans_hom, Category.assoc, homotopySubcategoryIsoPullback_hom_fst]
  have h : ∀ {A B : (catInfinity.{max u v}).Subcomplex} (hAB : A = B),
      (eqToIso (congrArg Subcomplex.toSSet hAB)).hom ≫ B.ι = A.ι := by
    rintro A _ rfl; exact Category.id_comp _
  exact h prRAt_eq_homotopySubcategory.{u, v}

/-- **HTT §1.2.11 pullback characterization for `prL.{u} ⊆ largeCatInfinity.{u}`.** -/
def prLPullbackIso :
    (prL.{u} : SSet.{u + 2}) ≅
      pullback (nerveAdjunction.unit.app largeCatInfinity.{u})
        (nerveMap prLHomotopyInclusion.{u, u + 1}) :=
  prLAtPullbackIso.{u, u + 1}

theorem prLPullbackIso_hom_fst :
    prLPullbackIso.{u}.hom ≫
        pullback.fst (nerveAdjunction.unit.app largeCatInfinity.{u})
          (nerveMap prLHomotopyInclusion.{u, u + 1}) =
      prL.{u}.ι :=
  prLAtPullbackIso_hom_fst.{u, u + 1}

/-- **HTT §1.2.11 pullback characterization for `prR.{u} ⊆ largeCatInfinity.{u}`.** -/
def prRPullbackIso :
    (prR.{u} : SSet.{u + 2}) ≅
      pullback (nerveAdjunction.unit.app largeCatInfinity.{u})
        (nerveMap prRHomotopyInclusion.{u, u + 1}) :=
  prRAtPullbackIso.{u, u + 1}

theorem prRPullbackIso_hom_fst :
    prRPullbackIso.{u}.hom ≫
        pullback.fst (nerveAdjunction.unit.app largeCatInfinity.{u})
          (nerveMap prRHomotopyInclusion.{u, u + 1}) =
      prR.{u}.ι :=
  prRAtPullbackIso_hom_fst.{u, u + 1}

/-! ### Section 5: Compatibility `prLAt.op ≅ prLOp` and `prL.op ≅ largePrLOp` -/

private theorem opObjEquiv_yonedaEquiv_opIso_inv_comp {X : SSet.{w}} {n : ℕ}
    (f : (Δ[n] : SSet.{w}) ⟶ X) :
    opObjEquiv (SSet.yonedaEquiv ((stdSimplex.opIso ⦋n⦌).inv ≫ SSet.opFunctor.map f)) =
      SSet.yonedaEquiv f := by
  change f.app (op ⦋n⦌) (opObjEquiv ((stdSimplex.opIso ⦋n⦌).inv.app (op ⦋n⦌)
    (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)))) = f.app (op ⦋n⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
  congr 1
  apply stdSimplex.ext
  intro i
  rw [stdSimplex.opIso_inv_app_hom_apply, stdSimplex.opObjEquiv_opObjEquiv_symm_apply]
  exact Fin.rev_rev i

private theorem oppositeIso_vertex_eq (x : (Δ[0] : SSet.{w + 1}) ⟶ catInfinity.{w}) :
    ambientOppositeVertex
        ((stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map x ≫ catInfinity.oppositeIso.{w}.hom) =
      catInfinityVertex x := by
  have h1 : SSet.yonedaEquiv
      ((stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map x ≫ catInfinity.oppositeIso.{w}.hom) =
      catInfinity.oppositeIso.{w}.hom.app (op ⦋0⦌) (opObjEquiv.symm (SSet.yonedaEquiv x)) := by
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    congr 1
    apply opObjEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact opObjEquiv_yonedaEquiv_opIso_inv_comp x
  unfold ambientOppositeVertex catInfinityVertex
  rw [h1, catInfinity.oppositeIso_vertex]

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeIso_edge_eq (e : (Δ[1] : SSet.{w + 1}) ⟶ catInfinity.{w}) :
    let e' : (Δ[1] : SSet.{w + 1}) ⟶ ambientOppositeCatInfinity.{w} :=
      (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map e ≫ catInfinity.oppositeIso.{w}.hom
    ∃ (hSrc : ambientOppositeEdgeTarget e' = catInfinityEdgeSource e)
      (hTgt : ambientOppositeEdgeSource e' = catInfinityEdgeTarget e),
      ambientOppositeEdgeFunctor e' =
        eqToHom (congrArg Subtype.val hSrc) ≫
          catInfinityEdgeFunctor e ≫
          eqToHom (congrArg Subtype.val hTgt.symm) := by
  intro e'
  have hEnd0 : edgeEndpointPoint e' 0 =
      (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (edgeEndpointPoint e 1) ≫
        catInfinity.oppositeIso.{w}.hom := by
    rw [edgeEndpointPoint_zero, edgeEndpointPoint_one]
    have hNat := stdSimplex_opIso_inv_naturality.{w + 1} (SimplexCategory.δ (1 : Fin 2))
    have hRev : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) =
        SimplexCategory.δ (0 : Fin 2) := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j; rfl
    rw [hRev] at hNat
    calc stdSimplex.δ (1 : Fin 2) ≫ e'
        = (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ (stdSimplex.opIso ⦋1⦌).inv) ≫
            SSet.opFunctor.map e ≫ catInfinity.oppositeIso.{w}.hom := by
          dsimp only [e']; rw [← Category.assoc]; rfl
      _ = ((stdSimplex.opIso ⦋0⦌).inv ≫
            SSet.opFunctor.map (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)))) ≫
            SSet.opFunctor.map e ≫ catInfinity.oppositeIso.{w}.hom := by
          rw [hNat]
      _ = (stdSimplex.opIso ⦋0⦌).inv ≫
            SSet.opFunctor.map (stdSimplex.δ (0 : Fin 2) ≫ e) ≫
            catInfinity.oppositeIso.{w}.hom := by
          rw [Category.assoc, ← Category.assoc (SSet.opFunctor.map _), ← Functor.map_comp]; rfl
  have hEnd1 : edgeEndpointPoint e' 1 =
      (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (edgeEndpointPoint e 0) ≫
        catInfinity.oppositeIso.{w}.hom := by
    rw [edgeEndpointPoint_one, edgeEndpointPoint_zero]
    have hNat := stdSimplex_opIso_inv_naturality.{w + 1} (SimplexCategory.δ (0 : Fin 2))
    have hRev : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)) =
        SimplexCategory.δ (1 : Fin 2) := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j; rfl
    rw [hRev] at hNat
    calc stdSimplex.δ (0 : Fin 2) ≫ e'
        = (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ (stdSimplex.opIso ⦋1⦌).inv) ≫
            SSet.opFunctor.map e ≫ catInfinity.oppositeIso.{w}.hom := by
          dsimp only [e']; rw [← Category.assoc]; rfl
      _ = ((stdSimplex.opIso ⦋0⦌).inv ≫
            SSet.opFunctor.map (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)))) ≫
            SSet.opFunctor.map e ≫ catInfinity.oppositeIso.{w}.hom := by
          rw [hNat]
      _ = (stdSimplex.opIso ⦋0⦌).inv ≫
            SSet.opFunctor.map (stdSimplex.δ (1 : Fin 2) ≫ e) ≫
            catInfinity.oppositeIso.{w}.hom := by
          rw [Category.assoc, ← Category.assoc (SSet.opFunctor.map _), ← Functor.map_comp]; rfl
  have hSrc : ambientOppositeEdgeTarget e' = catInfinityEdgeSource e := by
    change ambientOppositeVertex (edgeEndpointPoint e' 1) = catInfinityVertex (edgeEndpointPoint e 0)
    rw [hEnd1]
    exact oppositeIso_vertex_eq _
  have hTgt : ambientOppositeEdgeSource e' = catInfinityEdgeTarget e := by
    change ambientOppositeVertex (edgeEndpointPoint e' 0) = catInfinityVertex (edgeEndpointPoint e 1)
    rw [hEnd0]
    exact oppositeIso_vertex_eq _
  refine ⟨hSrc, hTgt, ?_⟩
  let C := catInfinityEdgeSource e
  let D := catInfinityEdgeTarget e
  have hY : SSet.yonedaEquiv e' =
      catInfinity.oppositeIso.{w}.hom.app (op ⦋1⦌) (opObjEquiv.symm (SSet.yonedaEquiv e)) := by
    dsimp only [e']
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    congr 1
    apply opObjEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact opObjEquiv_yonedaEquiv_opIso_inv_comp e
  have hEdgeEq : ∀ (C' D' : SmallQuasicategory.{w}) (hC' : C' = C) (hD' : D' = D)
      (he' : CoherentNerveEdge (C := ambientOppositeQuasicategories.{w}) (op D') (op C'))
      (hval : he'.val = e'),
      catInfinity.homVertexEquiv C' D'
          (coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{w}) (op D') (op C') he') =
        eqToHom (congrArg Subtype.val hC') ≫
          catInfinityEdgeFunctor e ≫
          eqToHom (congrArg Subtype.val hD'.symm) := by
    rintro _ _ rfl rfl he' hval
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change catInfinity.homVertexEquiv C D
        (coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{w}) (op D) (op C) he') =
      catInfinity.homVertexEquiv C D
        (coherentNerveEdgeEquiv (C := catInfinitySimplicial.{w}) C D (catInfinityEdgeAsNerveEdge e))
    congr 1
    rw [coherentNerveEdgeEquiv_apply, coherentNerveEdgeEquiv_apply]
    congr 1
    let G : NativeCoherentOpposite.O (cosimplicialThickening.{w + 1}.obj ⦋1⦌) ⟶
        ambientOppositeQuasicategories.{w} :=
      enrichedOppositeFunctor (SSet.yonedaEquiv e)
    have hE' : SSet.yonedaEquiv he'.val =
        NativeCoherentOpposite.revForward.{w + 1} ⦋1⦌ ≫ G := by
      rw [hval, hY]
      rfl
    have hRev0 : (NativeCoherentOpposite.revForward.{w + 1} ⦋1⦌).obj coherentIntervalSource =
        op coherentIntervalTarget := by
      change op (SimplicialThickening.mk (ULift.up (Fin.rev (0 : Fin 2)))) = _
      rfl
    have hRev1 : (NativeCoherentOpposite.revForward.{w + 1} ⦋1⦌).obj coherentIntervalTarget =
        op coherentIntervalSource := by
      change op (SimplicialThickening.mk (ULift.up (Fin.rev (1 : Fin 2)))) = _
      rfl
    have hComp := RightMappingComparison.homMap_comp
      (F := NativeCoherentOpposite.revForward.{w + 1} ⦋1⦌)
      (G := G)
      (H := SSet.yonedaEquiv he'.val) hE'.symm hRev0 hRev1
      (by
        change op ((SSet.yonedaEquiv e).obj coherentIntervalTarget) = op D
        exact congrArg op ((coherentNerveEdge_target e).symm.trans
          (catInfinityEdgeAsNerveEdge e).property.2))
      (by
        change op ((SSet.yonedaEquiv e).obj coherentIntervalSource) = op C
        exact congrArg op ((coherentNerveEdge_source e).symm.trans
          (catInfinityEdgeAsNerveEdge e).property.1))
      ((coherentNerveEdge_source he'.val).symm.trans he'.property.1)
      ((coherentNerveEdge_target he'.val).symm.trans he'.property.2)
    rw [← hComp, ← Category.assoc]
    have hPath : coherentIntervalPathIso.{w + 1}.hom ≫
        RightMappingComparison.homMap (NativeCoherentOpposite.revForward.{w + 1} ⦋1⦌) hRev0 hRev1 =
        coherentIntervalPathIso.{w + 1}.hom := by
      let := intervalPathSubsingleton.{w + 1}
      exact SimplicialThickening.hom_ext_of_subsingleton _ _
    rw [hPath]
    rfl
  exact hEdgeEq (ambientOppositeEdgeTarget e') (ambientOppositeEdgeSource e') hSrc hTgt
    (ambientOppositeEdgeAsNerveEdge e') rfl

private theorem mem_prLAt_iff_oppositeIso_mem_prLOp
    (n : SimplexCategoryᵒᵖ) (σ : (catInfinity.{max u v}).op.obj n) :
    opObjEquiv σ ∈ prLAt.{u, v}.obj n ↔
      catInfinity.oppositeIso.{max u v}.hom.app n σ ∈ prLOp.{u, v}.obj n := by
  cases n with | op m =>
  let s : catInfinity.{max u v}.obj (op m) := opObjEquiv σ
  let t : ambientOppositeCatInfinity.{max u v}.obj (op m) :=
    catInfinity.oppositeIso.{max u v}.hom.app (op m) σ
  have hVertex (i : ⦋0⦌ ⟶ m) :
      stdSimplex.map i ≫ SSet.yonedaEquiv.symm t =
        (stdSimplex.opIso ⦋0⦌).inv ≫
          SSet.opFunctor.map (stdSimplex.map (SimplexCategory.rev.map i) ≫ SSet.yonedaEquiv.symm s) ≫
          catInfinity.oppositeIso.{max u v}.hom := by
    apply SSet.yonedaEquiv.injective
    rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
    have hApp := catInfinity.oppositeIso.{max u v}.hom.naturality_apply i.op σ
    change (ambientOppositeCatInfinity.{max u v}.map i.op) t = _
    rw [← hApp, ← Category.assoc, SSet.yonedaEquiv_comp]
    congr 1
    apply opObjEquiv.injective
    rw [SSet.op_map, opObjEquiv_yonedaEquiv_opIso_inv_comp]
    change catInfinity.{max u v}.map (SimplexCategory.rev.map i).op s = _
    rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
  have hEdge (θ : ⦋1⦌ ⟶ m) :
      stdSimplex.map θ ≫ SSet.yonedaEquiv.symm t =
        (stdSimplex.opIso ⦋1⦌).inv ≫
          SSet.opFunctor.map (stdSimplex.map (SimplexCategory.rev.map θ) ≫ SSet.yonedaEquiv.symm s) ≫
          catInfinity.oppositeIso.{max u v}.hom := by
    apply SSet.yonedaEquiv.injective
    rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
    have hApp := catInfinity.oppositeIso.{max u v}.hom.naturality_apply θ.op σ
    change (ambientOppositeCatInfinity.{max u v}.map θ.op) t = _
    rw [← hApp, ← Category.assoc, SSet.yonedaEquiv_comp]
    congr 1
    apply opObjEquiv.injective
    rw [SSet.op_map, opObjEquiv_yonedaEquiv_opIso_inv_comp]
    change catInfinity.{max u v}.map (SimplexCategory.rev.map θ).op s = _
    rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
  constructor
  · rintro ⟨hV, hE⟩
    refine ⟨fun i ↦ ?_, fun θ ↦ ?_⟩
    · rw [hVertex i, oppositeIso_vertex_eq]
      exact hV (SimplexCategory.rev.map i)
    · rw [hEdge θ]
      obtain ⟨hSrc, hTgt, hF⟩ := oppositeIso_edge_eq
        (stdSimplex.map (SimplexCategory.rev.map θ) ≫ SSet.yonedaEquiv.symm s)
      rw [hF, preservesSmallColimits_conj_eqToHom]
      exact hE (SimplexCategory.rev.map θ)
  · rintro ⟨hV, hE⟩
    refine ⟨fun i ↦ ?_, fun θ ↦ ?_⟩
    · have h := hV (SimplexCategory.rev.map i)
      rw [hVertex (SimplexCategory.rev.map i), SimplexCategory.rev_map_rev_map,
        oppositeIso_vertex_eq] at h
      exact h
    · intro K _ q hq
      have h : PresheafAmbient.PreservesSmallColimits.{u, max u v}
          (ambientOppositeEdgeFunctor
            (stdSimplex.map (SimplexCategory.rev.map θ) ≫ SSet.yonedaEquiv.symm t)) :=
        fun {K'} _ q' hq' ↦ hE (SimplexCategory.rev.map θ) q' hq'
      rw [hEdge (SimplexCategory.rev.map θ), SimplexCategory.rev_map_rev_map] at h
      obtain ⟨hSrc, hTgt, hF⟩ := oppositeIso_edge_eq
        (stdSimplex.map θ ≫ SSet.yonedaEquiv.symm s)
      rw [hF, preservesSmallColimits_conj_eqToHom] at h
      exact h q hq

/-- **Compatibility with `Chapter6/UniversalColimitsClassification.lean` (`prLOp`).**
`catInfinity.oppositeIso` restricts to a strict simplicial isomorphism `(prLAt.{u, v}).op ≅ prLOp.{u, v}`. -/
def prLAtOpIso :
    (prLAt.{u, v} : SSet.{max u v + 1}).op ≅ (prLOp.{u, v} : SSet.{max u v + 1}) :=
  NatIso.ofComponents (fun n ↦ Equiv.toIso
    { toFun := fun x ↦ ⟨catInfinity.oppositeIso.{max u v}.hom.app n (opObjEquiv.symm (opObjEquiv x).1),
        (mem_prLAt_iff_oppositeIso_mem_prLOp.{u, v} n _).1
          (by simpa only [Equiv.apply_symm_apply] using (opObjEquiv x).2)⟩
      invFun := fun y ↦ opObjEquiv.symm ⟨opObjEquiv (catInfinity.oppositeIso.{max u v}.inv.app n y.1),
        (mem_prLAt_iff_oppositeIso_mem_prLOp.{u, v} n _).2 (by
          have hInv := ConcreteCategory.congr_hom
            (NatTrans.congr_app catInfinity.oppositeIso.{max u v}.inv_hom_id n) y.1
          change catInfinity.oppositeIso.{max u v}.hom.app n
              (catInfinity.oppositeIso.{max u v}.inv.app n y.1) = y.1 at hInv
          rw [hInv]
          exact y.2)⟩
      left_inv := fun x ↦ by
        apply opObjEquiv.injective
        apply Subtype.ext
        rw [Equiv.apply_symm_apply]
        change opObjEquiv (catInfinity.oppositeIso.{max u v}.inv.app n
            (catInfinity.oppositeIso.{max u v}.hom.app n (opObjEquiv.symm (opObjEquiv x).1))) =
          (opObjEquiv x).1
        have hInv := ConcreteCategory.congr_hom
          (NatTrans.congr_app catInfinity.oppositeIso.{max u v}.hom_inv_id n)
          (opObjEquiv.symm (opObjEquiv x).1)
        change catInfinity.oppositeIso.{max u v}.inv.app n
            (catInfinity.oppositeIso.{max u v}.hom.app n (opObjEquiv.symm (opObjEquiv x).1)) =
          opObjEquiv.symm (opObjEquiv x).1 at hInv
        rw [hInv, Equiv.apply_symm_apply]
      right_inv := fun y ↦ by
        apply Subtype.ext
        dsimp only
        rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
        exact ConcreteCategory.congr_hom
          (NatTrans.congr_app catInfinity.oppositeIso.{max u v}.inv_hom_id n) y.1 })
    (fun {n m} f ↦ by
      apply ConcreteCategory.hom_ext
      intro x
      apply Subtype.ext
      have hNat := ConcreteCategory.congr_hom
        (catInfinity.oppositeIso.{max u v}.hom.naturality f) (opObjEquiv.symm (opObjEquiv x).1)
      exact hNat)

/-- `prLAtOpIso` commutes strictly with the subcategory inclusions into
`catInfinity.op ≅ ambientOppositeCatInfinity`. -/
theorem prLAtOpIso_hom_ι :
    prLAtOpIso.{u, v}.hom ≫ prLOp.{u, v}.ι =
      SSet.opFunctor.map prLAt.{u, v}.ι ≫ catInfinity.oppositeIso.{max u v}.hom := by
  apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro x
  rfl

/-- **Compatibility with `Chapter6/UniversalColimitsClassification.lean` (`largePrLOp`).**
The opposite of `prL.{u} ⊆ largeCatInfinity.{u}` is canonically isomorphic to
`largePrLOp.{u} ⊆ ambientOppositeCatInfinity.{u + 1}`. -/
def prLOpIso :
    (prL.{u} : SSet.{u + 2}).op ≅ (largePrLOp.{u} : SSet.{u + 2}) :=
  prLAtOpIso.{u, u + 1}

/-- `prLOpIso` commutes strictly with the subcategory inclusions into
`largeCatInfinity.{u}.op ≅ ambientOppositeCatInfinity.{u + 1}`. -/
theorem prLOpIso_hom_ι :
    prLOpIso.{u}.hom ≫ largePrLOp.{u}.ι =
      SSet.opFunctor.map prL.{u}.ι ≫ catInfinity.oppositeIso.{u + 1}.hom :=
  prLAtOpIso_hom_ι.{u, u + 1}

/-- `prLOp.{u, v}` is a quasicategory (via `prLAtOpIso` from `quasicategory_prLAt`). -/
instance quasicategory_prLOp : (prLOp.{u, v} : SSet.{max u v + 1}).Quasicategory := by
  let : (prLAt.{u, v} : SSet.{max u v + 1}).op.Quasicategory := quasicategory_op
  exact quasicategory_of_iso prLAtOpIso.{u, v}

/-- `largePrLOp.{u}` is a quasicategory. -/
instance quasicategory_largePrLOp : (largePrLOp.{u} : SSet.{u + 2}).Quasicategory :=
  quasicategory_prLOp.{u, u + 1}

/-! ### Section 6: Adjoint functor membership in `prL` and `prR` -/

/-- Every left adjoint functor between `u`-presentable quasicategories in `SmallQuasicategory.{max u v}`
is a morphism in `prLAt.{u, v}` (by HTT Proposition 5.2.3.5). -/
theorem mem_prLAt_of_isQuasicategoryLeftAdjoint {C D : SmallQuasicategory.{max u v}}
    (hC : IsPresentableQuasicategory.{u, max u v} C.1)
    (hD : IsPresentableQuasicategory.{u, max u v} D.1)
    {F : C.1 ⟶ D.1} {G : D.1 ⟶ C.1} (hAdj : IsQuasicategoryLeftAdjoint F G) :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv C D).symm F).val ∈ prLAt.{u, v}.obj (op ⦋1⦌) :=
  (mem_prLAt_edgeEquiv_symm_iff.{u, v} F).2
    ⟨hC, hD, preservesSmallColimits_of_isQuasicategoryLeftAdjoint hAdj⟩

/-- Every left adjoint functor between `u`-presentable ∞-categories belongs to `prL.{u}`. -/
theorem mem_prL_of_isQuasicategoryLeftAdjoint {C D : SmallQuasicategory.{u + 1}}
    (hC : IsPresentableQuasicategory.{u, u + 1} C.1)
    (hD : IsPresentableQuasicategory.{u, u + 1} D.1)
    {F : C.1 ⟶ D.1} {G : D.1 ⟶ C.1} (hAdj : IsQuasicategoryLeftAdjoint F G) :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv C D).symm F).val ∈ prL.{u}.obj (op ⦋1⦌) :=
  mem_prLAt_of_isQuasicategoryLeftAdjoint.{u, u + 1} hC hD hAdj

/-- Every accessible right adjoint functor between `u`-presentable quasicategories in
`SmallQuasicategory.{max u v}` is a morphism in `prRAt.{u, v}` (by HTT Proposition 5.2.3.5). -/
theorem mem_prRAt_of_isQuasicategoryLeftAdjoint {C D : SmallQuasicategory.{max u v}}
    (hC : IsPresentableQuasicategory.{u, max u v} C.1)
    (hD : IsPresentableQuasicategory.{u, max u v} D.1)
    {F : C.1 ⟶ D.1} {G : D.1 ⟶ C.1} (hAdj : IsQuasicategoryLeftAdjoint F G)
    (hAcc : IsAccessibleFunctor.{u, max u v} G) :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv D C).symm G).val ∈ prRAt.{u, v}.obj (op ⦋1⦌) :=
  (mem_prRAt_edgeEquiv_symm_iff.{u, v} G).2
    ⟨hD, hC, hAcc, PreservesSmallLimits.of_isQuasicategoryLeftAdjoint hAdj⟩

/-- Every accessible right adjoint functor between `u`-presentable ∞-categories belongs to `prR.{u}`. -/
theorem mem_prR_of_isQuasicategoryLeftAdjoint {C D : SmallQuasicategory.{u + 1}}
    (hC : IsPresentableQuasicategory.{u, u + 1} C.1)
    (hD : IsPresentableQuasicategory.{u, u + 1} D.1)
    {F : C.1 ⟶ D.1} {G : D.1 ⟶ C.1} (hAdj : IsQuasicategoryLeftAdjoint F G)
    (hAcc : IsAccessibleFunctor.{u, u + 1} G) :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv D C).symm G).val ∈ prR.{u}.obj (op ⦋1⦌) :=
  mem_prRAt_of_isQuasicategoryLeftAdjoint.{u, u + 1} hC hD hAdj hAcc

end

end HigherToposTheory
