module

public import HigherToposTheory.Chapter5.AccessibleFunctorCompactTransport
public import HigherToposTheory.Chapter5.AccessibleFunctorSmallSlices
public import HigherToposTheory.Chapter5.AccessibleFunctorPresentations
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter4.PointedSpacesSmallPullback
import all HigherToposTheory.Chapter5.SmallFunctorCoreColimits
import HigherToposTheory.Chapter5.RightExactInvariance
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks
import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
import LeanFormalizations.Quasicategories.FunctionSpaceVertices

/-!
# Small filtered generation on the original functor category

An equivalent presheaf model bounds the size of a model for the comma.
Filteredness and the colimit use the canonical comma and all of its
original evaluations.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint IsKappaSmall)
open scoped Simplicial

universe u v

namespace HigherToposTheory.FunctorAccessibility

private theorem diagramPoint_post {K C E : SSet.{u}} (F : K ⟶ C) (e : C ⟶ E) :
    functionSpaceDiagramPoint F ≫ (ihom K).map e = functionSpaceDiagramPoint (F ≫ e) := by
  apply SSet.yonedaEquiv.injective
  simpa only [SSet.yonedaEquiv_comp, functionSpaceDiagramPoint, Equiv.apply_symm_apply] using
    (functionSpaceVertexEquiv_post F e)

set_option backward.isDefEq.respectTransparency false in
/-- A small cofinal model for the comma in an original category equivalent
to a subcategory of presheaves. Its map ends in the actual original comma,
and its transported cone has the original base projection and tip. -/
theorem exists_smallFilteredPresentation_joinDiagramComma
    {O K B D C E : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} O] [FunctorToTypes.Small.{u} K] [FunctorToTypes.Small.{u} B]
    [B.Quasicategory] [D.Quasicategory] [C.Quasicategory] [E.Quasicategory]
    (j : E ⟶ (ihom O).obj spaces.{u}) [Mono j]
    (e : C ⟶ E) (he : categoricalEquivalences e)
    (i : D ⟶ C) (g : B ⟶ D) (hg : categoricalEquivalences g) (F : K ⟶ C)
    {τ : Cardinal.{v}}
    (hFilter : IsKappaFiltered (joinComma ((ihom K).map i) (functionSpaceDiagramPoint F)) τ)
    (hColim : IsColimitDiagram (joinCommaCone ((ihom K).map i) (functionSpaceDiagramPoint F))) :
    let i' := (ihom K).map i
    let p := functionSpaceDiagramPoint F
    ∃ (T : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} T) (r : T ⟶ joinComma i' p),
      let c := simplicialRightConeFunctor.map r ≫ joinCommaCone i' p
      IsKappaFiltered T τ ∧ IsCofinal r ∧ IsColimitDiagram c ∧
        simplicialRightConeDiagram.app T ≫ c =
          (r ≫ pullback.snd (simplicialOvercategoryProjection p) i') ≫ i' ∧
        simplicialRightConePoint.app T ≫ c = p := by
  let p := functionSpaceDiagramPoint F
  let a := (ihom K).map (g ≫ i)
  let b := (ihom K).map ((g ≫ i) ≫ e)
  let i' := (ihom K).map i
  let g' := (ihom K).map g
  let e' := (ihom K).map e
  let p' := p ≫ e'
  let X := joinComma a p
  let Y := joinComma b p'
  have hB : FunctorToTypes.Small.{u} Y := by
    change FunctorToTypes.Small.{u} (joinComma b p')
    rw [show p' = functionSpaceDiagramPoint (F ≫ e) from diagramPoint_post F e]
    exact degreewiseSmall_joinDiagramComma_of_monoToPresheaves j ((g ≫ i) ≫ e) (F ≫ e)
  have quasicategory_comma {A Z : SSet.{u + 1}} [A.Quasicategory] [Z.Quasicategory]
      (m : A ⟶ Z) (x : (Δ[0] : SSet.{u + 1}) ⟶ Z) : (joinComma m x).Quasicategory :=
    (quasicategory_and_isofibration_of_isPullback (IsPullback.of_hasPullback _ _)
      (quasicategoryIsofibrations_of_isRightFibration (isRightFibration_simplicialOvercategoryProjection x))).1
  let : X.Quasicategory := quasicategory_comma a p
  let : Y.Quasicategory := quasicategory_comma b p'
  let s : X ⟶ Y := joinCommaMap a b p (𝟙 _) e' (by simp [a, b, e', Functor.map_comp])
  have hs : categoricalEquivalences s :=
    categoricalEquivalences_joinCommaMap _ _ _ _ _ _ (categoricalEquivalences.id_mem _) (he.ihom_map K)
  obtain ⟨t, hst, hts⟩ := (categoricalEquivalences_iff_exists_inverse s).1 hs
  have ht : categoricalEquivalences t :=
    (categoricalEquivalences_iff_exists_inverse t).2 ⟨s, hts, hst⟩
  let m : X ⟶ joinComma i' p := joinCommaMap a i' p g' (𝟙 _) (by simp [a, g', i', Functor.map_comp]) ≫
    eqToHom (congrArg (joinComma i') (Category.comp_id p))
  have hm : categoricalEquivalences m := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_joinCommaMap _ _ _ _ _ _ (hg.ihom_map K) (categoricalEquivalences.id_mem _))
    (categoricalEquivalences.of_isIso _)
  exact ⟨Y, hB, t ≫ m, isFilteredPresentation_reindex_joinCommaCone i' p _
    (categoricalEquivalences.comp_mem _ _ ht hm) hFilter hColim⟩

/-- The full functor category of the original compact generators has a
small categorical model, whose map is induced by postcomposition. -/
theorem exists_smallModel_compactGeneratorFunctors
    {K C : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] [C.Quasicategory]
    {A : SSet.{u}} [A.Quasicategory] {τ : Cardinal.{v}}
    (g : (SSet.uliftFunctor.{u + 1, u}).obj A ⟶
      (kappaCompactObjectSubcategory.{u + 1, v, u} C τ : SSet.{u + 1}))
    (hg : categoricalEquivalences g) :
    ∃ (B : SSet.{u}) (_ : B.Quasicategory)
      (b : (SSet.uliftFunctor.{u + 1, u}).obj B ⟶
        (ihom K).obj (kappaCompactObjectSubcategory.{u + 1, v, u} C τ : SSet.{u + 1})),
      categoricalEquivalences b := by
  let U := SSet.uliftFunctor.{u + 1, u}
  let D := (kappaCompactObjectSubcategory.{u + 1, v, u} C τ : SSet.{u + 1})
  let : D.Quasicategory := fullSubcategory_quasicategory _
  let : (U.obj A).Quasicategory := (LeanFormalizations.Quasicategories.quasicategory_ulift_iff A).2 inferInstance
  let : FunctorToTypes.Small.{u} (U.obj A) := fun d ↦
    small_of_injective (ULift.down_injective : Function.Injective (ULift.down : ULift.{u + 1} (A.obj d) → A.obj d))
  let M := (ihom K).obj (U.obj A)
  obtain ⟨hM, he⟩ := smallModel_functorSimplicialSet K hg
  let : FunctorToTypes.Small.{u} M := hM
  let B := FunctorToTypes.shrink.{u} M
  let e := simplicialShrinkLiftIso M
  let : InnerFibration e.hom := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
  let : (U.obj B).Quasicategory := quasicategory_of_innerFibration e.hom
  exact ⟨B, (LeanFormalizations.Quasicategories.quasicategory_ulift_iff B).1 inferInstance,
    e.hom ≫ (ihom K).map g, categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) he⟩

/-- The enlarged rank can be chosen in the universe of the small shape,
even if the given simplicial set lives in the ambient category's universe. -/
theorem exists_sharpCardinalForSmallShape (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧ κ < τ ∧ HasSharpCardinalBound κ τ ∧ IsKappaSmall K τ := by
  let B := FunctorToTypes.shrink.{u} K
  obtain ⟨τ, hτ, hlt, hsharp, hB⟩ := exists_sharpCardinalForShape B hκ
  exact ⟨τ, hτ, hlt, hsharp,
    ((LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff B τ).2 hB).of_mono
      (simplicialShrinkLiftIso K).inv⟩

private theorem small_of_rankBound {L : SSet.{u + 1}} {τ : Cardinal.{u}}
    (hτ : τ.IsRegular) (hL : IsKappaSmall L (Cardinal.lift.{u + 1} τ)) :
    FunctorToTypes.Small.{u} L := by
  intro d
  let : Fact (Cardinal.lift.{u + 1} τ).IsRegular := ⟨Cardinal.isRegular_lift_iff.2 hτ⟩
  have hd : HasCardinalLT (L.obj d) τ := (hasCardinalLT_lift_iff _ _).1
    (hasCardinalLT_degree_of_isKappaSmall hL d.unop.len)
  have hb := (show Cardinal.lift.{u} (Cardinal.mk (L.obj d)) < Cardinal.lift.{u + 1} τ from hd)
  rw [← Cardinal.mk_out τ] at hb
  obtain ⟨e⟩ := Cardinal.lift_mk_le'.1 hb.le
  exact small_of_injective e.injective

private theorem kappaCompactObjectSubcategory_lift (C : SSet.{u + 1}) (τ : Cardinal.{u}) :
    kappaCompactObjectSubcategory.{u + 1, u + 1, u} C (Cardinal.lift.{u + 1} τ) =
      kappaCompactObjectSubcategory.{u + 1, u, u} C τ := by
  apply congrArg (fullSubcategory C)
  funext x
  exact propext isKappaCompactObject_lift_iff

set_option backward.isDefEq.respectTransparency false in
/-- At a sharp rank in the value universe, the literal canonical comma is
filtered and colimiting and its actual evaluations are cofinal. The
colimit admits a small cofinal reindexing with the same original tip. -/
theorem smallGeneration_of_sharpRank
    {O K C E : SSet.{u + 1}} [FunctorToTypes.Small.{u} O] [FunctorToTypes.Small.{u} K]
    [C.Quasicategory] [E.Quasicategory] {A : SSet.{u}} [A.Quasicategory]
    (j : E ⟶ (ihom O).obj spaces.{u}) [Mono j]
    (e : C ⟶ E) (he : categoricalEquivalences e)
    {κ τ : Cardinal.{u}} (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hκτ : κ < τ)
    (hsharp : HasSharpCardinalBound κ τ) (hK : IsKappaSmall K τ)
    (hC : HasSmallKappaFilteredColimits.{u + 1, u, u} C κ)
    (g : (SSet.uliftFunctor.{u + 1, u}).obj A ⟶
      (kappaCompactObjectSubcategory.{u + 1, u, u} C τ : SSet.{u + 1}))
    (hg : categoricalEquivalences g)
    (F : K ⟶ C)
    (hgen : ∀ x : K _⦋0⦌, ∃ (J : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} J)
      (d : J ⟶ (kappaCompactObjectSubcategory.{u + 1, u, u} C τ : SSet.{u + 1}))
      (c : simplicialRightCone J ⟶ C), IsKappaFiltered J τ ∧ IsColimitDiagram c ∧
        simplicialRightConeDiagram.app J ≫ c = d ≫ (kappaCompactObjectSubcategory.{u + 1, u, u} C τ).ι ∧
        simplicialRightConePoint.app J ≫ c = SSet.const x ≫ F) :
    let i := (kappaCompactObjectSubcategory.{u + 1, u, u} C τ).ι
    let i' := (ihom K).map i
    let p := functionSpaceDiagramPoint F
    IsKappaFiltered (joinComma i' p) τ ∧ (∀ x : K _⦋0⦌, IsCofinal (joinDiagramCommaEval i F x)) ∧
      IsColimitDiagram (joinCommaCone i' p) ∧
      ∃ (T : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} T) (r : T ⟶ joinComma i' p),
        let c := simplicialRightConeFunctor.map r ≫ joinCommaCone i' p
        IsKappaFiltered T τ ∧ IsCofinal r ∧ IsColimitDiagram c ∧
          simplicialRightConeDiagram.app T ≫ c =
            (r ≫ pullback.snd (simplicialOvercategoryProjection p) i') ≫ i' ∧
          simplicialRightConePoint.app T ≫ c = p := by
  let U := SSet.uliftFunctor.{u + 1, u}
  let D := (kappaCompactObjectSubcategory.{u + 1, u, u} C τ : SSet.{u + 1})
  let : D.Quasicategory := fullSubcategory_quasicategory _
  let : (U.obj A).Quasicategory := (LeanFormalizations.Quasicategories.quasicategory_ulift_iff A).2 inferInstance
  let : FunctorToTypes.Small.{u} (U.obj A) := fun d ↦
    small_of_injective (ULift.down_injective : Function.Injective (ULift.down : ULift.{u + 1} (A.obj d) → A.obj d))
  have hC' : HasSmallKappaFilteredColimits.{u + 1, u + 1, u} C (Cardinal.lift.{u + 1} κ) :=
    hasSmallKappaFilteredColimits_lift_iff.2 hC
  have hlike : IsKappaSmall K (Cardinal.lift.{u + 1} τ) := (hasCardinalLT_lift_iff _ _).2 hK
  let Presents (Q : C.Subcomplex) (x : K _⦋0⦌) :=
    ∃ (J : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} J) (d : J ⟶ (Q : SSet.{u + 1}))
      (c : simplicialRightCone J ⟶ C), IsKappaFiltered J (Cardinal.lift.{u + 1} τ) ∧ IsColimitDiagram c ∧
        simplicialRightConeDiagram.app J ≫ c = d ≫ Q.ι ∧
        simplicialRightConePoint.app J ≫ c = SSet.const x ≫ F
  have hgen' (x : K _⦋0⦌) : Presents
      (kappaCompactObjectSubcategory.{u + 1, u + 1, u} C (Cardinal.lift.{u + 1} τ)) x := by
    rw [kappaCompactObjectSubcategory_lift]
    simpa only [Presents, isKappaFiltered_lift_iff] using hgen x
  let Canonical (Q : C.Subcomplex) :=
    IsKappaFiltered (joinComma ((ihom K).map Q.ι) (functionSpaceDiagramPoint F)) (Cardinal.lift.{u + 1} τ) ∧
      (∀ x : K _⦋0⦌, IsCofinal (joinDiagramCommaEval Q.ι F x)) ∧
      IsColimitDiagram (joinCommaCone ((ihom K).map Q.ι) (functionSpaceDiagramPoint F))
  have hs : Canonical (kappaCompactObjectSubcategory.{u + 1, u + 1, u} C (Cardinal.lift.{u + 1} τ)) :=
    filtered_joinDiagramComma_of_compactObjectPresentations F
    (Cardinal.isRegular_lift_iff.2 hκ) (Cardinal.isRegular_lift_iff.2 hτ) (Cardinal.lift_lt.2 hκτ)
    hsharp.lift hlike hC' (fun hL ↦ small_of_rankBound hτ hL) hgen'
  rw [kappaCompactObjectSubcategory_lift] at hs
  simp only [Canonical, isKappaFiltered_lift_iff] at hs
  exact ⟨hs.1, hs.2.1, hs.2.2, exists_smallFilteredPresentation_joinDiagramComma
    j e he _ g hg F hs.1 hs.2.2⟩

end HigherToposTheory.FunctorAccessibility
