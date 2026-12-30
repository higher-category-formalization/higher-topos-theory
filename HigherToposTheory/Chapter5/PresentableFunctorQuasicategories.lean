module

public import HigherToposTheory.Chapter5.AccessibleFunctorSmallGeneration
public import HigherToposTheory.Chapter5.AccessibleCoproducts
public import HigherToposTheory.Chapter5.AccessiblePresheafLocalization
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter6.AccessibleDiagramCategories
import HigherToposTheory.Chapter6.CompactObjectsEssentiallySmall
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import HigherToposTheory.Chapter6.EffectiveEpimorphisms
import HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter5.ContinuousFunctorLimits
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import LeanFormalizations.Quasicategories.CategoricalInverses
import LeanFormalizations.Quasicategories.FunctionSpaceVertices
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Accessibility and presentability of functor quasicategories

[HTT Proposition 5.4.4.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=452)
(April 9, 2017, printed p. 434): if `C` is accessible and `K` is a small simplicial set, then
the functor quasicategory `Fun(K, C)` is accessible.
[HTT Proposition 5.5.3.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=485)
(printed p. 467): if moreover `C` is presentable, then so is `Fun(K, C)`.

The explicit-rank accessibility proof works at smallness universe `u` for quasicategories in
`SSet.{u + 1}`. Presentability holds in `SSet.{max (u + 1) w}` at the same smallness universe
`u`, by ambient accessibility and pointwise colimits. The Ind-presentation form uses
`IsIndPresentableQuasicategory` (HTT Definitions 5.4.2.1 and 5.5.0.1).

The proof follows HTT. Choose a regular cardinal `τ` sharply above the rank `κ` of `C` such
that `K` is `τ`-small. Then `C` is `τ`-accessible (HTT Proposition 5.4.2.9). The full
subcategory `C^τ` of `τ`-compact objects is essentially small, and the functors `K ⟶ C^τ` are
`τ`-compact in `Fun(K, C)` (HTT Proposition 5.3.4.13). Every functor `F : K ⟶ C` is the colimit
of the `τ`-filtered comma `Fun(K, C^τ)_{/F}` (HTT Lemma 5.4.4.2, applied in
`smallGeneration_of_sharpRank`), which has a small cofinal model.

## Main results

* `IsKappaAccessibleQuasicategory.exists_functorQuasicategory`
* `IsAccessibleQuasicategory.functorQuasicategory`
* `IsPresentableQuasicategory.functorQuasicategoryInAmbient` and its one-step specialization
  `IsPresentableQuasicategory.functorQuasicategory`
* `IsIndPresentableQuasicategory.functorQuasicategory`
* `IsIndAccessible.functorQuasicategory` and `IsIndAccessible.functorQuasicategory_admitsSmallColimits`:
  the same statements for the literal `Ind_κ`-presentation form of HTT Definition 5.4.2.1.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint IsKappaSmall
  exists_edge_of_homotopyCategory_hom)
open scoped Simplicial

universe u w

namespace HigherToposTheory

noncomputable section

namespace FunctorAccessibility

/-- Isomorphic vertices give homotopic points. -/
private theorem areHomotopic_const_of_iso {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌}
    (i : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    AreHomotopic (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) (SSet.const y) := by
  obtain ⟨f, hf⟩ := exists_edge_of_homotopyCategory_hom i.hom
  have h := (areHomotopic_const_of_isIso f
    (show IsIso (HomotopyCategory.homMk f) from hf ▸ Iso.isIso_hom i)).comp_left
      (stdSimplex.δ (0 : Fin 2))
  rwa [SSet.comp_const, stdSimplex.δ_comp_yonedaEquiv_symm, f.tgt_eq,
    SSet.yonedaEquiv_symm_zero] at h

private theorem point_comp_eq_const {J X : SSet.{u}} (c : simplicialRightCone J ⟶ X) :
    simplicialRightConePoint.app J ≫ c = SSet.const (c.app (op ⦋0⦌) (simplicialRightConeVertex J)) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  rfl

private instance mono_simplicialRightConePoint (J : SSet.{u}) :
    Mono (simplicialRightConePoint.app J) :=
  ⟨fun g h _ ↦ stdSimplex.isTerminalObj₀.hom_ext g h⟩

/-- In a `τ`-accessible quasicategory, every vertex is exactly the apex of a colimit cone on a
small `τ`-filtered diagram of `τ`-compact objects. -/
theorem exists_compactPresentation {C : SSet.{u + 1}} {τ : Cardinal.{u}}
    (hC : IsKappaAccessibleQuasicategory.{u + 1, u, u} C τ) (y : C _⦋0⦌) :
    ∃ (J : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} J)
      (d : J ⟶ (kappaCompactObjectSubcategory.{u + 1, u, u} C τ : SSet.{u + 1}))
      (c : simplicialRightCone J ⟶ C), IsKappaFiltered J τ ∧ IsColimitDiagram c ∧
        simplicialRightConeDiagram.app J ≫ c =
          d ≫ (kappaCompactObjectSubcategory.{u + 1, u, u} C τ).ι ∧
        simplicialRightConePoint.app J ≫ c = SSet.const y := by
  obtain ⟨hCol, B, _, _, f, _, hComp, hGen⟩ := hC
  let : C.Quasicategory := hCol.quasicategory
  obtain ⟨J, hJ, hfilt, d, c, hbase, hc, ⟨i⟩⟩ := hGen y
  have h : AreHomotopic (simplicialRightConePoint.app J ≫ c) (SSet.const y) := by
    rw [point_comp_eq_const]
    exact areHomotopic_const_of_iso i
  obtain ⟨c', hc'y, hcc'⟩ := exists_homotopic_extension_of_base (simplicialRightConePoint.app J) c h
  have hbase' := hcc'.comp_left (simplicialRightConeDiagram.app J)
  have hcompact (v : J _⦋0⦌) : IsKappaCompactObject.{u + 1, u, u} τ
      ((simplicialRightConeDiagram.app J ≫ c').app (op ⦋0⦌) v) := by
    obtain ⟨e⟩ := hbase'.nonempty_vertex_iso v
    refine IsKappaCompactObject.of_iso e ?_
    rw [hbase]
    exact hComp (d.app (op ⦋0⦌) v)
  let P : ObjectProperty C.HomotopyCategory :=
    fun x ↦ IsKappaCompactObject.{u + 1, u, u} τ (SSet.HomotopyCategory.objEquiv x)
  have hRange : Subcomplex.range (simplicialRightConeDiagram.app J ≫ c') ≤ fullSubcategory C P :=
    range_le_fullSubcategory_of_vertices P _ hcompact
  exact ⟨J, hJ, Subcomplex.lift _ hRange, c', hfilt,
    (isColimitDiagram_iff_of_areHomotopic hcc').1 hc, (Subcomplex.lift_ι _ _).symm, hc'y⟩

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition 5.4.4.3** with an explicit rank. If `C` is `κ`-accessible and `K` is a
small simplicial set, then the functor quasicategory `Fun(K, C)` is `τ`-accessible for a regular
cardinal `τ` sharply above `κ`. Its compact generators are the functors valued in the
`τ`-compact objects of `C`. -/
theorem _root_.HigherToposTheory.IsKappaAccessibleQuasicategory.exists_functorQuasicategory
    {K C : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] {κ : Cardinal.{u}}
    (hC : IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ) :
    ∃ τ : Cardinal.{u}, κ < τ ∧ HasSharpCardinalBound κ τ ∧
      IsKappaAccessibleQuasicategory.{u + 1, u, u} ((ihom K).obj C) τ := by
  let : C.Quasicategory := hC.1.quasicategory
  have hκ : κ.IsRegular := hC.1.isRegular
  obtain ⟨τ, hτ, hlt, hsharp, hK⟩ := exists_sharpCardinalForSmallShape K hκ
  have hCτ := hC.of_hasSharpCardinalBound hτ hsharp
  -- A presheaf model of `C`, used for the smallness of the comma categories.
  obtain ⟨S, hS, a, ha⟩ := hC.exists_categoricalEquivalence_indObjects
  let : S.Quasicategory := hS
  let E := (indObjects S κ : SSet.{u + 1})
  let : E.Quasicategory := fullSubcategory_quasicategory _
  let O := (SSet.uliftFunctor.{u + 1, u}).obj S.op
  let : FunctorToTypes.Small.{u} O := fun d ↦
    inferInstanceAs (Small.{u} (ULift.{u + 1} (S.op.obj d)))
  obtain ⟨e, hae, hea⟩ := (categoricalEquivalences_iff_exists_inverse a).1 ha
  have he : categoricalEquivalences e :=
    (categoricalEquivalences_iff_exists_inverse e).2 ⟨a, hea, hae⟩
  -- A small model of the `τ`-compact objects.
  let D := (kappaCompactObjectSubcategory.{u + 1, u, u} C τ : SSet.{u + 1})
  let : D.Quasicategory := fullSubcategory_quasicategory _
  let i := (kappaCompactObjectSubcategory.{u + 1, u, u} C τ).ι
  let i' := (ihom K).map i
  obtain ⟨A, hA, g, hg⟩ := IsAccessibleQuasicategory.exists_smallModel_kappaCompactObjects
    ⟨locallySmall_of_isKappaAccessible hC, κ, hC⟩ τ
  let : A.Quasicategory := hA
  -- A small model of the functors with compact values.
  obtain ⟨B, hB, b, hb⟩ := exists_smallModel_compactGeneratorFunctors (K := K) g hg
  let : B.Quasicategory := hB
  let L := (SSet.uliftFunctor.{u + 1, u}).obj B
  let : L.Quasicategory := (LeanFormalizations.Quasicategories.quasicategory_ulift_iff B).2 hB
  let : FunctorToTypes.Small.{u} L := fun d ↦
    inferInstanceAs (Small.{u} (ULift.{u + 1} (B.obj d)))
  let X := (ihom K).obj C
  let : X.Quasicategory := functorSimplicialSet_quasicategory K C
  let : ((ihom K).obj D).Quasicategory := functorSimplicialSet_quasicategory K D
  obtain ⟨b', hbb', hb'b⟩ := (categoricalEquivalences_iff_exists_inverse b).1 hb
  refine ⟨τ, hlt, hsharp, hCτ.1.diagramCategory K, L, inferInstance, inferInstance, b ≫ i', ?_,
    ?_, ?_⟩
  · exact SimplicialMap.IsFullyFaithful.comp
      ((SimplicialMap.isGeometricEquivalence_iff b).1
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences b hb)).1
      (isFullyFaithful_ihom_map_fullSubcategory K C _)
  · intro x
    let G := (functionSpaceVertexEquiv K D).symm (b.app (op ⦋0⦌) x)
    have hx : (b ≫ i').app (op ⦋0⦌) x =
        SSet.yonedaEquiv (functionSpaceDiagramPoint (G ≫ i)) := by
      simp only [functionSpaceDiagramPoint, Equiv.apply_symm_apply]
      change i'.app (op ⦋0⦌) (b.app (op ⦋0⦌) x) = _
      rw [← functionSpaceVertexEquiv_post, show functionSpaceVertexEquiv K D G = b.app (op ⦋0⦌) x
        from Equiv.apply_symm_apply _ _]
    rw [hx]
    exact isKappaCompactObject_compactGeneratorDiagram hK hCτ.1 G
  · intro x
    let H := (functionSpaceVertexEquiv K C).symm x
    obtain ⟨-, -, -, T, hT, r, hFilter, -, hc, hbase, htip⟩ :=
      smallGeneration_of_sharpRank (indObjects S κ).ι e he hκ hτ hlt hsharp hK hC.1 g hg H
        (fun w ↦ by
          obtain ⟨J, hJ, d, c, h₁, h₂, h₃, h₄⟩ := exists_compactPresentation hCτ (H.app (op ⦋0⦌) w)
          exact ⟨J, hJ, d, c, h₁, h₂, h₃, h₄.trans (SSet.const_comp _ _).symm⟩)
    let p := functionSpaceDiagramPoint H
    let δ := r ≫ pullback.snd (simplicialOvercategoryProjection p) i'
    let c := simplicialRightConeFunctor.map r ≫ joinCommaCone i' p
    have hδ : AreHomotopic (simplicialRightConeDiagram.app T ≫ c) ((δ ≫ b') ≫ b ≫ i') := by
      rw [hbase]
      have h : AreHomotopic (b' ≫ b) (𝟙 _) :=
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hb'b
      have h' := (h.comp_left δ).comp_right i'
      simp only [Category.assoc, Category.comp_id] at h'
      exact h'.symm
    have : Mono (simplicialRightConeDiagram.app T) :=
      LeanFormalizations.Quasicategories.mono_rightConeInclusion T
    obtain ⟨c', hc'base, hcc'⟩ :=
      exists_homotopic_extension_of_base (simplicialRightConeDiagram.app T) c hδ
    refine ⟨T, hT, hFilter, δ ≫ b', c', hc'base, (isColimitDiagram_iff_of_areHomotopic hcc').1 hc,
      ?_⟩
    obtain ⟨iso⟩ := hcc'.nonempty_vertex_iso (simplicialRightConeVertex T)
    have hx : c.app (op ⦋0⦌) (simplicialRightConeVertex T) = x := by
      have h := congrArg SSet.yonedaEquiv htip
      rw [point_comp_eq_const, SSet.yonedaEquiv_const] at h
      exact h.trans ((Equiv.apply_symm_apply _ _).trans (Equiv.apply_symm_apply _ _))
    rw [← hx]
    exact ⟨iso.symm⟩

/-- **HTT Proposition 5.4.4.3.** If `C` is an accessible quasicategory and `K` is a small
simplicial set, then the functor quasicategory `Fun(K, C)` is accessible. -/
theorem _root_.HigherToposTheory.IsAccessibleQuasicategory.functorQuasicategory
    {K C : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (hC : IsAccessibleQuasicategory.{u, u + 1} C) :
    IsAccessibleQuasicategory.{u, u + 1} ((ihom K).obj C) := by
  obtain ⟨-, κ, hκ⟩ := hC
  obtain ⟨τ, -, -, hτ⟩ := hκ.exists_functorQuasicategory (K := K)
  exact ⟨locallySmall_of_isKappaAccessible hτ, τ, hτ⟩

/-- **HTT Proposition 5.5.3.6.** If `C` is a presentable quasicategory and `K` is a small
simplicial set, then the functor quasicategory `Fun(K, C)` is presentable. -/
theorem _root_.HigherToposTheory.IsPresentableQuasicategory.functorQuasicategoryInAmbient
    {K C : SSet.{max (u + 1) w}} [FunctorToTypes.Small.{u} K]
    (hC : IsPresentableQuasicategory.{u, max (u + 1) w} C) :
    IsPresentableQuasicategory.{u, max (u + 1) w} ((ihom K).obj C) := by
  obtain ⟨-, κ, hκ⟩ := hC.1
  let : C.Quasicategory := hκ.1.quasicategory
  exact ⟨isAccessibleQuasicategory_ihom.{u, w} hC.1, fun p ↦
    exists_colimitDiagram_functorSimplicialSet p fun s ↦ hC.2 (p ≫ evalAtVertex s C)⟩

/-- **HTT Proposition 5.5.3.6** in the ambient universe `u + 1`. -/
theorem _root_.HigherToposTheory.IsPresentableQuasicategory.functorQuasicategory
    {K C : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (hC : IsPresentableQuasicategory.{u, u + 1} C) :
    IsPresentableQuasicategory.{u, u + 1} ((ihom K).obj C) :=
  hC.functorQuasicategoryInAmbient.{u, u}

/-- **HTT Proposition 5.5.3.6** in the Ind-presentation form of presentability, with the same
smallness bound `u` for the original shape `K` and for presentability. -/
theorem _root_.HigherToposTheory.IsIndPresentableQuasicategory.functorQuasicategory
    {K C : SSet.{max (u + 1) w}} [FunctorToTypes.Small.{u} K] [C.Quasicategory]
    (hC : IsIndPresentableQuasicategory.{u, w} C) :
    IsIndPresentableQuasicategory.{u, w} ((ihom K).obj C) := by
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  have h := (isPresentableQuasicategory_iff_isIndPresentableQuasicategory.{u, w} C).2 hC
  exact (isPresentableQuasicategory_iff_isIndPresentableQuasicategory.{u, w} _).1
    (h.functorQuasicategoryInAmbient.{u, w})

/-- **HTT Proposition 5.4.4.3** for accessibility in the literal sense of HTT Definition 5.4.2.1:
if `C ≃ Ind_κ(C₀)` for a small quasicategory `C₀` and `K` is small, then `Fun(K, C)` is again
equivalent to `Ind_τ(D₀)` for a small quasicategory `D₀`. -/
theorem _root_.HigherToposTheory.IsIndAccessible.functorQuasicategory
    {K C : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] [C.Quasicategory]
    (hC : IsIndAccessible.{u} C) : IsIndAccessible.{u} ((ihom K).obj C) := by
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  obtain ⟨-, τ, hτ⟩ := hC.isAccessibleQuasicategory.functorQuasicategory (K := K)
  exact ⟨τ, hτ.1.isRegular, hτ.exists_categoricalEquivalence_indObjects⟩

/-- **HTT Proposition 5.5.3.6** for presentability in the literal sense of HTT Definitions
5.4.2.1 and 5.5.0.1: if `C` is accessible in the `Ind_κ`-presentation sense and admits small
colimits, and `K` is small, then the same holds for `Fun(K, C)`. -/
theorem _root_.HigherToposTheory.IsIndAccessible.functorQuasicategory_admitsSmallColimits
    {K C : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] [C.Quasicategory]
    (hC : IsIndAccessible.{u} C) (hcol : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} C) :
    IsIndAccessible.{u} ((ihom K).obj C) ∧
      PresheafAmbient.AdmitsSmallColimits.{u, u + 1} ((ihom K).obj C) :=
  ⟨hC.functorQuasicategory,
    (IsPresentableQuasicategory.functorQuasicategory ⟨hC.isAccessibleQuasicategory, hcol⟩).2⟩

end FunctorAccessibility

end

end HigherToposTheory
