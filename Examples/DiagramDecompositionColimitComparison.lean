import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.DiagramDecompositionColimitComparison
import HigherToposTheory.Chapter4.DiagramDecompositionExtension
import HigherToposTheory.Chapter4.Idempotents
import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne
import LeanFormalizations.Quasicategories.PointUndercategoryInitial

/-!
In the one-stage decomposition of `Δ⁰` over itself, `K_F` is its right cone. The nerve
includes the cone point and is right anodyne. Map this decomposition to the vertex `0`
of `Δ¹`. The identity cocone of the prefix diagram transfers to a colimit of the
nerve restriction with apex `0`. A second example uses the empty stage followed
by the full point. Its nerve restriction sends the indexing arrow to the
nonconstant edge of `Δ¹` and has a colimit at vertex `1`.
-/

open CategoryTheory Limits MorphismProperty Opposite SSet
open HigherToposTheory HigherToposTheory.DiagramDecomposition
open LeanFormalizations.Quasicategories (pointUndercategoryIdentity
  isInitial_pointUndercategoryIdentity joinExtensionsProjection_app_identity rightFibrations)
open scoped Simplicial

universe u

namespace DiagramDecompositionColimitComparisonTests

noncomputable section

private theorem pointDiagram_nerveInclusion_rightAnodyne (K : SSet.{u}) :
    IsRightAnodyne (nerveInclusion (pointDiagram K)) := by
  let i : Discrete PUnit.{u + 1} := ⟨⟨⟩⟩
  let a : (Δ[0] : SSet.{u}) ⟶ nerve (Discrete PUnit.{u + 1}) := SSet.const (nerveEquiv.symm i)
  have hi : IsTerminal i :=
    IsTerminal.ofUniqueHom (fun j ↦ eqToHom (Subsingleton.elim j i)) fun _ _ ↦ Subsingleton.elim _ _
  have ha : IsRightAnodyne a :=
    (isRightAnodyne_iff_rightAnodyneExtensions a).2
      ((isFinal_nerve_iff_nonempty_isTerminal i).2 ⟨hi⟩).rightAnodyneExtensions_point
  apply isRightAnodyne_of_comp ha
  have h : a ≫ nerveInclusion (pointDiagram K) = conePoint K := SSet.const_comp _ _
  rw [h, ← simplicialJoinInr_coneComparison K, isRightAnodyne_iff_rightAnodyneExtensions]
  let : IsIso (coneComparison K) := isIso_coneComparison K
  exact rightFibrations.llp.comp_mem _ _
    ((isRightAnodyne_iff_rightAnodyneExtensions (simplicialRightConePoint.app K)).1
      (isRightAnodyne_simplicialRightConePoint K))
    (llp_of_isIso _ (coneComparison K))

private theorem isColimitDiagram_constantPoint {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌) :
    IsColimitDiagram (SSet.const x : simplicialRightCone (Δ[0] : SSet.{u}) ⟶ C) := by
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
  let c : (simplicialUndercategory p) _⦋0⦌ := pointUndercategoryIdentity x
  have hc : IsInfinityColimit p c := isInitial_pointUndercategoryIdentity x
  have h := (isInfinityColimit_iff_isColimitDiagram p c).1 hc
  change IsColimitDiagram ((simplicialUndercategoryHomEquiv p Δ[0] (SSet.yonedaEquiv.symm c)).val)
    at h
  rw [simplicialUndercategoryHomEquiv_stdSimplex_right, Equiv.apply_symm_apply] at h
  exact h

private theorem point_colimit_apex {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌) :
    let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
    ∃ c : (simplicialUndercategory p) _⦋0⦌,
      (simplicialUndercategoryProjection p).app (op ⦋0⦌) c = x ∧ SimplicialMap.IsHInitial c := by
  intro p
  let c : (simplicialUndercategory p) _⦋0⦌ := pointUndercategoryIdentity x
  refine ⟨c, ?_, (isInfinityColimit_iff_isHInitial p c).1 (isInitial_pointUndercategoryIdentity x)⟩
  rw [← simplicialUndercategoryIsoShared_projection p]
  exact joinExtensionsProjection_app_identity x

theorem nerveDiagram_hasColimit_at_zero :
    let x : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    let F := pointDiagram (Δ[0] : SSet.{0})
    let q : decompositionSSet F ⟶ (Δ[1] : SSet.{0}) := SSet.const x
    ∃ c : (simplicialUndercategory (nerveInclusion F ≫ q)) _⦋0⦌,
      (simplicialUndercategoryProjection (nerveInclusion F ≫ q)).app (op ⦋0⦌) c = x ∧
        SimplicialMap.IsHInitial c := by
  intro x F q
  let p : (Δ[0] : SSet.{0}) ⟶ (Δ[1] : SSet.{0}) := SSet.const x
  have hp : prefixInclusion F ≫ q = p := SSet.comp_const _ _
  have hc (i : Discrete PUnit) : IsColimitDiagram (coneMap F i ≫ q) := by
    have h : coneMap F i ≫ q = SSet.const x := SSet.comp_const _ _
    exact h.symm ▸ isColimitDiagram_constantPoint x
  exact (exists_colimit_at_iff F p q hp hc (pointDiagram_nerveInclusion_rightAnodyne _) x).1
    (point_colimit_apex x)

private theorem isColimitDiagram_constantInitialShape {K C : SSet.{u}} [C.Quasicategory]
    (hK : IsInitial K) (x : C _⦋0⦌) (hx : SimplicialMap.IsHInitial x) :
    IsColimitDiagram (SSet.const x : simplicialRightCone K ⟶ C) := by
  let r : simplicialRightCone K ⟶ C := SSet.const x
  let p := simplicialJoinInl K Δ[0] ≫ r
  let c := (simplicialUndercategoryVertexEquiv p).symm ⟨r, rfl⟩
  let π := simplicialUndercategoryProjection p
  let : IsIso π := isIso_simplicialUndercategoryProjection_of_isInitial hK p
  have he : (simplicialUndercategoryHomEquiv p Δ[0] (SSet.yonedaEquiv.symm c)).val = r :=
    congrArg Subtype.val ((simplicialUndercategoryVertexEquiv p).apply_symm_apply ⟨r, rfl⟩)
  have hr : simplicialJoinInr K Δ[0] ≫ r = SSet.const x :=
    SSet.comp_const (simplicialJoinInr K Δ[0]) x
  have h := simplicialUndercategoryProjection_homEquiv p (SSet.yonedaEquiv.symm c)
  rw [he, hr] at h
  have ha := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at ha
  exact (isColimitDiagram_iff_isHInitial r).2
    ((SimplicialMap.isHInitial_iff_of_iso (asIso π) c).1 (ha.symm ▸ hx))

private abbrev Point := (Δ[0] : SSet.{0})
private abbrev Interval := (Δ[1] : SSet.{0})

private def emptyThenPoint : Fin 2 ⥤ Over Point :=
  ComposableArrows.mk₁ (Over.homMk (⊥ : Point.Subcomplex).ι (Category.comp_id _) :
    Over.mk (⊥ : Point.Subcomplex).ι ⟶ Over.mk (𝟙 Point))

private theorem emptyThenPoint_liftNerve (n : ℕ) (σ : Point _⦋n⦌) :
    IsWeaklyContractible (nerve (SimplexLiftCategory emptyThenPoint σ)) := by
  let G := simplexLiftFunctor emptyThenPoint σ
  let last := G.elementsMk 1 ⟨σ, rfl⟩
  refine isWeaklyContractible_nerve_of_isTerminal (c := last) (IsTerminal.ofUniqueHom (fun x ↦ ?_) ?_)
  · let f : x.obj ⟶ last.obj := homOfLE (Fin.le_last x.obj)
    exact Functor.Elements.homMk f (Subtype.ext ((G.map f) x.val).property)
  · exact fun _ _ ↦ Functor.Elements.hom_ext (Subsingleton.elim _ _)

private theorem emptyThenPoint_degenerateLiftNerve (n : ℕ) (σ : Point _⦋n⦌) (hσ : σ ∈ Point.degenerate n) :
    simplicialGeometricWeakEquivalences (nerveMap (degenerateLift emptyThenPoint σ).ι) := by
  have hm (i : Fin 2) : Mono (emptyThenPoint.obj i).hom := by
    fin_cases i
    · change Mono (⊥ : Point.Subcomplex).ι
      infer_instance
    · change Mono (𝟙 Point)
      infer_instance
  have hd (x : SimplexLiftCategory emptyThenPoint σ) : degenerateLift emptyThenPoint σ x := by
    change x.val.val ∈ (emptyThenPoint.obj x.obj).left.degenerate n
    by_contra hx
    have h := (SSet.nonDegenerate_iff_of_mono (emptyThenPoint.obj x.obj).hom x.val.val).2 hx
    exact (x.val.property ▸ h) hσ
  have : (degenerateLift emptyThenPoint σ).ι.IsEquivalence :=
    { essSurj := ⟨fun x ↦ ⟨⟨x, hd x⟩, ⟨Iso.refl _⟩⟩⟩ }
  exact simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence _

private def intervalVertex (i : Fin 2) : Interval _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

-- The stage cone at 0 is the initial vertex of Δ¹. The next stage is the
-- identity cocone at 1, so the resulting indexing arrow has distinct endpoints.
example :
    ∃ q : decompositionSSet emptyThenPoint ⟶ Interval,
      (nerveInclusion emptyThenPoint ≫ q).app (op ⦋0⦌) (nerveEquiv.symm 0) = intervalVertex 0 ∧
      (nerveInclusion emptyThenPoint ≫ q).app (op ⦋0⦌) (nerveEquiv.symm 1) = intervalVertex 1 ∧
      ∃ c : (simplicialUndercategory (nerveInclusion emptyThenPoint ≫ q)) _⦋0⦌,
        (simplicialUndercategoryProjection (nerveInclusion emptyThenPoint ≫ q)).app (op ⦋0⦌) c =
          intervalVertex 1 ∧ SimplicialMap.IsHInitial c := by
  let p : Point ⟶ Interval := SSet.const (intervalVertex 1)
  let cones (i : Fin 2) : simplicialRightCone (emptyThenPoint.obj i).left ⟶ Interval :=
    SSet.const (intervalVertex i)
  have hcones (i : Fin 2) : IsColimitDiagram (cones i) := by
    fin_cases i
    · exact isColimitDiagram_constantInitialShape Subcomplex.isInitialBot _
        isHInitial_stdSimplex_zero
    · exact isColimitDiagram_constantPoint _
  have hext (i : Fin 2) : simplicialRightConeDiagram.app (emptyThenPoint.obj i).left ≫ cones i =
      (emptyThenPoint.obj i).hom ≫ p := by
    fin_cases i
    · exact Subcomplex.isInitialBot.hom_ext _ _
    · exact (SSet.comp_const _ _).trans (Category.id_comp _).symm
  obtain ⟨q, hp, hq⟩ := exists_decomposition_extension emptyThenPoint p cones hext hcones
  have hv (i : Fin 2) :
      (nerveInclusion emptyThenPoint ≫ q).app (op ⦋0⦌) (nerveEquiv.symm i) = intervalVertex i := by
    change q.app (op ⦋0⦌) (vertex emptyThenPoint i) = _
    rw [← coneMap_vertex]
    exact congrArg (fun f ↦ f.app (op ⦋0⦌) (simplicialRightConeVertex (emptyThenPoint.obj i).left)) (hq i)
  refine ⟨q, hv 0, hv 1, ?_⟩
  exact (exists_colimit_at_iff_of_simplexLiftConditions emptyThenPoint p q hp
    (fun i ↦ (hq i).symm ▸ hcones i) (fun n σ _ ↦ emptyThenPoint_liftNerve n σ)
    emptyThenPoint_degenerateLiftNerve (intervalVertex 1)).1 (point_colimit_apex _)

end

end DiagramDecompositionColimitComparisonTests
