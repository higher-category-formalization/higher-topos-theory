module

public import HigherToposTheory.Chapter5.PrintedRepresentableArrowColimits
import all HigherToposTheory.Chapter5.PrintedRepresentableArrowColimits
import all HigherToposTheory.Chapter5.ConeCylinderSectionTransport
import all HigherToposTheory.Chapter1.SimplicialCones
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import all HigherToposTheory.Chapter4.RelativeColimitInvariance
import all HigherToposTheory.Chapter4.FixedTargetSliceComparison
import all HigherToposTheory.Chapter3.MappingRightFibration
public import HigherToposTheory.Chapter5.SmoothRightFibrationSections
import all HigherToposTheory.Chapter5.SmoothRightFibrationSections
import all HigherToposTheory.Chapter5.ContravariantColimitRestriction
import LeanFormalizations.Quasicategories.RightAnodyneCylinderEndpoint
import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter1.GeometricKanComparison

/-!
# Testing presheaf colimit preservation by dependent sections

For the actual arrow family of HTT Lemma 5.1.5.5, a pointwise section
comparison into the dependent product is enough to prove preservation
of the specified colimit.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.PresheafArrowColimit

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_dependentSectionBase_of_contravariant {B R T J C : SSet.{u}}
    (i : R ⟶ B) (q : T ⟶ B) (j : J ⟶ T) [Mono j] (f : R ⟶ C)
    (z : Over C) (hz : rightFibrations z.hom)
    (h : contravariantHEquivalences R (arrowFamilyRestriction i q j)) :
    let π := arrowFamilyTarget i q
    let Z := (Over.pullback ((arrowFamily i q).hom ≫ f)).obj z
    simplicialGeometricWeakEquivalences ((sectionSpaceFunctor Z.hom).map
      ((Over.pullback π).map (Over.homMk j (Category.comp_id j) :
        Over.mk j ⟶ Over.mk (𝟙 T))).op) := by
  let E := (arrowFamily i q).left
  let π := arrowFamilyTarget i q
  let g := arrowFamilyRestriction i q j
  let f₀ := (arrowFamily i q).hom ≫ f
  let Z := (Over.pullback f₀).obj z
  let A := Over.mk j
  let H := Over.mk (𝟙 T)
  let k : A ⟶ H := Over.homMk j (Category.comp_id j)
  let Q := Over.pullback π
  let g₀ : Over.mk g.left ⟶ Over.mk (𝟙 E) := Over.homMk g.left (Category.comp_id _)
  let l := (isPullback_arrowFamilyRestriction i q j).flip.isoPullback
  let r := asIso (pullback.snd (𝟙 T) π)
  let a : Over.mk g.left ≅ Q.obj A := Over.isoMk l
    (isPullback_arrowFamilyRestriction i q j).flip.isoPullback_hom_snd
  let b : Q.obj H ≅ Over.mk (𝟙 E) := Over.isoMk r (Category.comp_id _)
  have hComm : a.hom ≫ Q.map k ≫ b.hom = g₀ := by
    apply Over.OverMorphism.ext
    have hQ : (Q.map k).left ≫ pullback.snd (𝟙 T) π = pullback.snd j π := pullback.lift_snd _ _ _
    change l.hom ≫ (Q.map k).left ≫ pullback.snd (𝟙 T) π = g.left
    rw [hQ]
    exact (isPullback_arrowFamilyRestriction i q j).flip.isoPullback_hom_snd
  let G := sectionSpaceFunctor Z.hom
  have hCom : G.map b.hom.op ≫ G.map (Q.map k).op ≫ G.map a.hom.op = G.map g₀.op := by
    simpa only [op_comp, G.map_comp, Category.assoc] using
      congrArg (fun φ : Over.mk g.left ⟶ Over.mk (𝟙 E) ↦ G.map φ.op) hComm
  have hg₀ : simplicialGeometricWeakEquivalences (G.map g₀.op) := by
    apply (geometric_sectionRestriction_iff_baseChange f₀ g₀ z).2
    let g' := (Over.map f).map g
    have h' := contravariantHEquivalences_over_map f g h
    let : Mono g'.left := mono_arrowFamilyRestriction i q j
    have hGeom := geometric_sectionSpace_map_of_contravariant z.hom hz g' h'
    let Xc := Over.mk (g.left ≫ f₀)
    have hLift : g.left ≫ f₀ = (arrowFamily i (j ≫ q)).hom ≫ f := by
      rw [← Category.assoc, g.w]
    let e : Xc ≅ (Over.map f).obj (arrowFamily i (j ≫ q)) :=
      Over.isoMk (Iso.refl _) ((Category.id_comp _).trans hLift.symm)
    let e' : (Over.map f).obj (arrowFamily i q) ≅ (Over.map f₀).obj (Over.mk (𝟙 E)) :=
      Over.isoMk (Iso.refl _) ((Category.id_comp _).trans (Category.id_comp _))
    have hB : (Over.map f₀).map g₀ = e.hom ≫ g' ≫ e'.hom := by
      apply Over.OverMorphism.ext
      change g.left = 𝟙 _ ≫ g.left ≫ 𝟙 _
      simp
    let F := sectionSpaceFunctor z.hom
    change simplicialGeometricWeakEquivalences (F.map ((Over.map f₀).map g₀).op)
    have hh : F.map ((Over.map f₀).map g₀).op = F.map e'.hom.op ≫ F.map g'.op ≫ F.map e.hom.op := by
      have hEq := congrArg (fun l ↦ F.map l.op) hB
      simpa only [op_comp, F.map_comp, Category.assoc] using hEq
    rw [hh]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ (simplicialGeometricWeakEquivalences.of_isIso _)
      (simplicialGeometricWeakEquivalences.comp_mem _ _ hGeom (simplicialGeometricWeakEquivalences.of_isIso _))
  have hG : simplicialGeometricWeakEquivalences
      (G.map b.hom.op ≫ G.map (Q.map k).op ≫ G.map a.hom.op) := hCom.symm ▸ hg₀
  rw [simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso,
    simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso] at hG
  exact hG

set_option backward.isDefEq.respectTransparency false in
/-- The supplied cone is colimiting when the section comparisons are
equivalences at every target vertex and restricting the arrow family
along the cone base is a contravariant equivalence. -/
theorem isColimitDiagram_of_arrowFamilySectionComparisons
    {B R K C : SSet.{u}} [B.Quasicategory] [C.Quasicategory]
    (i : R ⟶ B) (q : simplicialRightCone K ⟶ B) (F : B ⟶ C)
    (hArrow : contravariantHEquivalences R (arrowFamilyRestriction i q (simplicialRightConeDiagram.app K)))
    (h : ∀ y : C _⦋0⦌,
      let π := arrowFamilyTarget i q
      let z := Over.mk (simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ C))
      let Z := (Over.pullback ((arrowFamily i q).hom ≫ i ≫ F)).obj z
      ∃ m : (Over.pullback (q ≫ F)).obj z ⟶ (dependentProduct π).obj Z,
        RightFibrationPointwiseEquivalence m) :
    IsColimitDiagram (q ≫ F) := by
  apply (isColimitDiagram_iff_representableSectionRestriction _).2
  intro y
  let j := simplicialRightConeDiagram.app K
  let T := simplicialRightCone K
  let π := arrowFamilyTarget i q
  let p := simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ C)
  let z := Over.mk p
  let W := (Over.pullback (q ≫ F)).obj z
  let Z := (Over.pullback ((arrowFamily i q).hom ≫ i ≫ F)).obj z
  obtain ⟨m, hm⟩ := h y
  have hZ : rightFibrations z.hom := (isRightFibration_iff_rightFibrations p).1
    (isRightFibration_simplicialOvercategoryProjection _)
  have hW : rightFibrations W.hom := rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hZ
  have hZZ : rightFibrations Z.hom := rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hZ
  have hDep := rightFibrations_dependentProduct_of_smooth π (isSmooth_arrowFamilyTarget i q) hZZ
  have hSec := ((rightFibrationPointwiseEquivalence_tfae m hW hDep).out 1 3).1 hm
  let k : Over.mk j ⟶ Over.mk (𝟙 T) := Over.homMk j (Category.comp_id _)
  have hin : Mono j := mono_simplicialJoinInl K (Δ[0] : SSet.{u})
  let : Mono j := hin
  have hR := geometric_dependentSectionBase_of_contravariant i q j (i ≫ F) z hZ hArrow
  have hW' := (geometric_sectionRestriction_iff_dependentProduct π Z W m hSec k).2 hR
  have hP := (geometric_sectionRestriction_iff_baseChange (q ≫ F) k z).1 hW'
  let σ := sectionSpaceRestriction j p (q ≫ F)
  let : (sectionSpace p (q ≫ F)).KanComplex := sectionSpace_kanComplex_of_rightFibration p hZ (q ≫ F)
  let : (sectionSpace p (j ≫ q ≫ F)).KanComplex := sectionSpace_kanComplex_of_rightFibration p hZ (j ≫ q ≫ F)
  change HasSimplicialHomotopyInverse σ
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan σ).1
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map σ).1
  change simplicialGeometricWeakEquivalences (sectionSpaceRestriction j p (𝟙 T ≫ q ≫ F) ≫
    eqToHom _) at hP
  rw [simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso] at hP
  exact (congrArg (fun v : T ⟶ C ↦ simplicialGeometricWeakEquivalences
    (sectionSpaceRestriction j p v)) (Category.id_comp (q ≫ F))).mp hP

set_option backward.isDefEq.respectTransparency false in
/-- A comparison that is an equivalence on sections in every strict target
fibre implies that the original presheaf colimit cone is preserved. -/
theorem isColimitDiagram_of_printedArrowFamilySectionComparisons {A : SSet.{u}}
    {K C : SSet.{u+1}} [FunctorToTypes.Small.{u} K] [C.Quasicategory]
    (q : simplicialRightCone K ⟶ printedPresheaves A) (hq : IsColimitDiagram q)
    (F : printedPresheaves A ⟶ C)
    (h : ∀ y : C _⦋0⦌,
      let i := (printedYonedaRepresentables A).ι
      let π := arrowFamilyTarget i q
      let z := Over.mk (simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ C))
      let Z := (Over.pullback ((arrowFamily i q).hom ≫ i ≫ F)).obj z
      ∃ m : (Over.pullback (q ≫ F)).obj z ⟶ (dependentProduct π).obj Z,
        RightFibrationPointwiseEquivalence m) :
    IsColimitDiagram (q ≫ F) :=
  isColimitDiagram_of_arrowFamilySectionComparisons (printedYonedaRepresentables A).ι q F
    (contravariant_printedYonedaArrowFamilyRestriction A q hq) h


section Transport

variable {B R T C : SSet.{u}} (i : R ⟶ B) (q : T ⟶ B) (f : B ⟶ C) (z : Over C)

abbrev arrowComparisonSource : Over (arrowFamily i q).left :=
  (Over.pullback (arrowFamilyTarget i q)).obj ((Over.pullback (q ≫ f)).obj z)

abbrev arrowComparisonTarget : Over (arrowFamily i q).left :=
  (Over.pullback ((arrowFamily i q).hom ≫ i ≫ f)).obj z

abbrev arrowComparisonSourceProjection : (arrowComparisonSource i q f z).left ⟶ z.left :=
  pullback.fst _ (arrowFamilyTarget i q) ≫ pullback.fst z.hom (q ≫ f)

abbrev arrowComparisonBaseCylinder :
    (arrowComparisonSource i q f z).left ⊗ (Δ[1] : SSet.{u}) ⟶ C :=
  ((arrowComparisonSource i q f z).hom ▷ (Δ[1] : SSet.{u})) ≫ arrowFamilyCylinder i q ≫ f

/-- The chosen transport keeps the original arrow cylinder and its target
lift. Its other endpoint lies over the original representable source. -/
structure ArrowFamilyCylinderLift where
  lift : (arrowComparisonSource i q f z).left ⊗ (Δ[1] : SSet.{u}) ⟶ z.left
  target : SSet.ι₁ ≫ lift = arrowComparisonSourceProjection i q f z
  over : lift ≫ z.hom = arrowComparisonBaseCylinder i q f z

set_option backward.isDefEq.respectTransparency false in
/-- Transport exists by right anodyneness of the terminal cylinder endpoint. -/
theorem nonempty_arrowFamilyCylinderLift (hz : rightFibrations z.hom) :
    Nonempty (ArrowFamilyCylinderLift i q f z) := by
  let P := arrowComparisonSource i q f z
  let U := (Over.pullback (q ≫ f)).obj z
  let π := arrowFamilyTarget i q
  let α := arrowFamilyCylinder i q
  let l := arrowComparisonSourceProjection i q f z
  have h : l ≫ z.hom = SSet.ι₁ ≫ arrowComparisonBaseCylinder i q f z := by
    change (pullback.fst U.hom π ≫ pullback.fst z.hom (q ≫ f)) ≫ z.hom =
      SSet.ι₁ ≫ (P.hom ▷ Δ[1]) ≫ α ≫ f
    rw [SSet.ι₁_comp_assoc, arrowFamilyCylinder_target_assoc, Category.assoc, pullback.condition]
    change (pullback.fst U.hom π ≫ U.hom) ≫ q ≫ f = P.hom ≫ π ≫ q ≫ f
    rw [pullback.condition, Category.assoc]
    rfl
  let sq : CommSq l SSet.ι₁ z.hom (arrowComparisonBaseCylinder i q f z) := ⟨h⟩
  obtain ⟨b⟩ := ((rightAnodyneExtensions_terminalCylinderEndpoint P.left _ hz).sq_hasLift sq).exists_lift
  exact ⟨⟨b.l, b.fac_left, b.fac_right⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- The time-zero endpoint of a chosen lift is a map of the strict right
fibrations over the original total space. -/
def ArrowFamilyCylinderLift.endpoint (L : ArrowFamilyCylinderLift i q f z) :
    arrowComparisonSource i q f z ⟶ arrowComparisonTarget i q f z :=
  Over.homMk (pullback.lift (SSet.ι₀ ≫ L.lift) (arrowComparisonSource i q f z).hom
    (by
      rw [Category.assoc, L.over]
      change SSet.ι₀ ≫ ((_ ▷ (Δ[1] : SSet.{u})) ≫ arrowFamilyCylinder i q ≫ f) =
        _ ≫ ((arrowFamily i q).hom ≫ i ≫ f)
      rw [SSet.ι₀_comp_assoc, arrowFamilyCylinder_source_assoc]))
    (pullback.lift_snd _ _ _)

/-- The transported comparison over the target diagram is the dependent
product adjunct of the strict time-zero endpoint. -/
def ArrowFamilyCylinderLift.comparison (L : ArrowFamilyCylinderLift i q f z) :
    (Over.pullback (q ≫ f)).obj z ⟶
      (dependentProduct (arrowFamilyTarget i q)).obj (arrowComparisonTarget i q f z) :=
  (dependentProductAdjunction (arrowFamilyTarget i q)).homEquiv _ _ (L.endpoint i q f z)


open PointwiseKanExtension in
private def commaVertexProbe (v : (Δ[0] : SSet.{u}) ⟶ T) :
    relativeLink i (v ≫ q) ⟶ pullback v (arrowFamilyTarget i q) :=
  commaToArrowFamilyAtVertex i q v ≫ (isPullback_arrowFamilyRestriction i q v).flip.isoPullback.hom

open PointwiseKanExtension in
@[reassoc]
private theorem commaVertexProbe_snd (v : (Δ[0] : SSet.{u}) ⟶ T) :
    commaVertexProbe i q v ≫ pullback.snd v (arrowFamilyTarget i q) =
      commaToArrowFamilyAtVertex i q v ≫ (arrowFamilyRestriction i q v).left := by
  rw [commaVertexProbe, Category.assoc, IsPullback.isoPullback_hom_snd]

open PointwiseKanExtension in
private theorem isCofinal_commaVertexProbe [B.Quasicategory] (v : (Δ[0] : SSet.{u}) ⟶ T) :
    IsCofinal (commaVertexProbe i q v) :=
  (isCofinal_commaToArrowFamilyAtVertex i q v).comp (isCofinal_of_isIso _)

open PointwiseKanExtension in
set_option backward.isDefEq.respectTransparency false in
private theorem commaVertexProbe_cylinder (v : (Δ[0] : SSet.{u}) ⟶ T) :
    ((commaVertexProbe i q v ≫ pullback.snd v (arrowFamilyTarget i q)) ▷ Δ[1]) ≫
      arrowFamilyCylinder i q ≫ f =
    coneCylinderShape (relativeLink i (v ≫ q)) ≫ linkEvaluation i (v ≫ q) ≫ f := by
  rw [commaVertexProbe_snd, ← Category.assoc, commaToArrowFamilyAtVertex_cylinder]
  simp only [coneCylinderShape, Category.assoc]

private def swapCylinderParameter (K M : SSet.{u}) :
    (K ⊗ (Δ[1] : SSet.{u})) ⊗ M ⟶ (K ⊗ M) ⊗ (Δ[1] : SSet.{u}) :=
  lift (lift (fst _ _ ≫ fst K Δ[1]) (snd _ _)) (fst _ _ ≫ snd K Δ[1])

set_option backward.isDefEq.respectTransparency false in
private theorem swapCylinderParameter_endpoint (K M : SSet.{u}) (j : Fin 2) :
    (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ▷ M) ≫
      swapCylinderParameter K M =
      lift (𝟙 (K ⊗ M)) (SSet.const (stdSimplex.obj₀Equiv.symm j)) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp [swapCylinderParameter]
  · simp [swapCylinderParameter, SSet.comp_const]

set_option backward.isDefEq.respectTransparency false in
private theorem swapCylinderParameter_forget (K M E : SSet.{u}) (g : K ⟶ E) :
    swapCylinderParameter K M ≫ ((fst K M ≫ g) ▷ (Δ[1] : SSet.{u})) =
      fst (K ⊗ Δ[1]) M ≫ (g ▷ Δ[1]) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [swapCylinderParameter, Category.assoc]


open PointwiseKanExtension in
set_option backward.isDefEq.respectTransparency false in
private theorem geometric_vertexSections_of_commaColimit [B.Quasicategory] [C.Quasicategory]
    (L : ArrowFamilyCylinderLift i q f
      (Over.mk (simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ C))))
    (v : (Δ[0] : SSet.{u}) ⟶ T)
    (hcol : IsColimitDiagram (linkEvaluation i (v ≫ q) ≫ f)) :
    let z := Over.mk (simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ C))
    let W := (Over.pullback (q ≫ f)).obj z
    let V := (dependentProduct (arrowFamilyTarget i q)).obj (arrowComparisonTarget i q f z)
    let m := L.comparison i q f z
    simplicialGeometricWeakEquivalences (sectionSpacePostcompose W.hom V.hom m.left m.w v) := by
  intro z W V m
  let p := z.hom
  let π := arrowFamilyTarget i q
  let P := arrowComparisonSource i q f z
  let Z := arrowComparisonTarget i q f z
  let g := (arrowFamily i q).hom ≫ i ≫ f
  let K := relativeLink i (v ≫ q)
  let c : simplicialRightCone K ⟶ C := linkEvaluation i (v ≫ q) ≫ f
  let d := commaVertexProbe i q v
  let a := simplicialRightConePoint.app K ≫ c
  let b := simplicialRightConeDiagram.app K ≫ c
  let H := coneCylinderShape K ≫ c
  let G := sectionSpaceFunctor p
  let M := sectionSpace W.hom v
  let e := pullback.snd v π
  let σ := probeSectionInPullback π v d W (𝟙 M)
  have hv : a = v ≫ q ≫ f := by
    change simplicialJoinInr K Δ[0] ≫ linkEvaluation i (v ≫ q) ≫ f = _
    rw [linkEvaluation_inr_assoc, Category.assoc]
  have hCyl : ((d ≫ e) ▷ Δ[1]) ≫ arrowFamilyCylinder i q ≫ f = H := by
    simpa only [H, c, Category.assoc] using commaVertexProbe_cylinder i q f v
  have hBase : d ≫ e ≫ g = b := by
    have hh := congrArg (SSet.ι₀ ≫ ·) hCyl
    rw [SSet.ι₀_comp_assoc, arrowFamilyCylinder_source_assoc, coneCylinderShape_source_assoc] at hh
    simpa only [g, Category.assoc] using hh
  let γ := swapCylinderParameter K M ≫ (σ ▷ Δ[1]) ≫ L.lift
  have hγ : γ ≫ p = fst (K ⊗ Δ[1]) M ≫ H := by
    change (swapCylinderParameter K M ≫ (σ ▷ Δ[1]) ≫ L.lift) ≫ z.hom = _
    rw [Category.assoc, Category.assoc, L.over]
    change swapCylinderParameter K M ≫ (σ ▷ Δ[1]) ≫ (P.hom ▷ Δ[1]) ≫ arrowFamilyCylinder i q ≫ f = _
    rw [← comp_whiskerRight_assoc, probeSectionInPullback_base,
      ← Category.assoc (swapCylinderParameter K M), swapCylinderParameter_forget, Category.assoc, hCyl]
  let a' : M ⟶ sectionSpace p H := (sectionSpaceHomEquiv p H M).symm ⟨γ, hγ⟩
  let η := baseChangeSectionIso (q ≫ f) v z ≪≫ eqToIso
    (congrArg (sectionSpace p) hv.symm)
  let τ := SSet.stdSimplex.isTerminalObj₀.from K
  let r : Over.mk (τ ≫ a) ⟶ Over.mk H := Over.homMk SSet.ι₁ (coneCylinderShape_target_assoc K c)
  let s : Over.mk b ⟶ Over.mk H := Over.homMk SSet.ι₀ (coneCylinderShape_source_assoc K c)
  let t : Over.mk (τ ≫ a) ⟶ Over.mk a := Over.homMk τ rfl
  have hη : (sectionSpaceHomEquiv p a M η.hom).val =
      (sectionSpaceHomEquiv W.hom v M (𝟙 M)).val ≫ pullback.fst _ _ := by
    have h₀ := baseChangeSectionIso_probe (q ≫ f) v z (𝟙 M)
    dsimp only [η, Iso.trans_hom]
    rw [Category.id_comp] at h₀
    have eq : ∀ (x : (Δ[0] : SSet.{u}) ⟶ C) (h : (v ≫ q ≫ f) = x),
        (sectionSpaceHomEquiv p x M ((baseChangeSectionIso (q ≫ f) v z).hom ≫
            eqToHom (congrArg (sectionSpace p) h))).val =
          (sectionSpaceHomEquiv W.hom v M (𝟙 M)).val ≫ pullback.fst _ _ := by
      intro x hx
      subst x
      simpa only [eqToHom_refl, Category.comp_id] using h₀
    exact eq a hv.symm
  have hRight : a' ≫ G.map r.op = η.hom ≫ G.map t.op := by
    apply (sectionSpaceHomEquiv p (τ ≫ a) M).injective
    apply Subtype.ext
    have hr := sectionSpaceHomEquiv_comp_map p r a'
    have ht := sectionSpaceHomEquiv_comp_map p t η.hom
    change (sectionSpaceHomEquiv p (τ ≫ a) M (a' ≫ G.map r.op)).val =
      r.left ▷ M ≫ (sectionSpaceHomEquiv p H M a').val at hr
    change (sectionSpaceHomEquiv p (τ ≫ a) M (η.hom ≫ G.map t.op)).val =
      t.left ▷ M ≫ (sectionSpaceHomEquiv p a M η.hom).val at ht
    rw [hr, ht, hη, show (sectionSpaceHomEquiv p H M a').val = γ from congrArg Subtype.val
        ((sectionSpaceHomEquiv p H M).apply_symm_apply _)]
    change (SSet.ι₁ ▷ M) ≫ swapCylinderParameter K M ≫ (σ ▷ Δ[1]) ≫ L.lift = _
    have he : (SSet.ι₁ (X := K) ▷ M) ≫ swapCylinderParameter K M = SSet.ι₁ :=
      swapCylinderParameter_endpoint K M 1
    rw [← Category.assoc, he, SSet.ι₁_comp_assoc, L.target]
    change σ ≫ pullback.fst W.hom π ≫ pullback.fst p (q ≫ f) = _
    rw [← Category.assoc, probeSectionInPullback_section, Category.assoc]
    congr 1
    exact congrArg (fun h : K ⟶ (Δ[0] : SSet.{u}) ↦ h ▷ M)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hEndpoint : (η.inv ≫ a') ≫ G.map r.op = G.map t.op := by
    rw [Category.assoc, hRight, Iso.inv_hom_id_assoc]
  have hLiftGeom := geometric_leftRestriction_of_colimitConeCylinder c hcol y
    (η.inv ≫ a') r t s rfl rfl hEndpoint
  have hL : simplicialGeometricWeakEquivalences (a' ≫ G.map s.op) := by
    have hGeom : simplicialGeometricWeakEquivalences ((η.inv ≫ a') ≫ G.map s.op) := hLiftGeom
    rw [Category.assoc, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso] at hGeom
    exact hGeom
  let u : Over.mk b ⟶ Over.mk (e ≫ g) := Over.homMk d hBase
  let m₁ := sectionSpacePostcompose W.hom V.hom m.left m.w v
  let m₂ := (dependentSectionIso π v Z).hom
  let m₃ := (baseChangeSectionIso g e z).hom
  have hLeft : a' ≫ G.map s.op = m₁ ≫ m₂ ≫ m₃ ≫ G.map u.op := by
    apply (sectionSpaceHomEquiv p b M).injective
    apply Subtype.ext
    let m₀ := (m₁ ≫ m₂) ≫ m₃
    have hs := sectionSpaceHomEquiv_comp_map p s a'
    have hu := sectionSpaceHomEquiv_comp_map p u m₀
    change (sectionSpaceHomEquiv p b M (a' ≫ G.map s.op)).val =
      s.left ▷ M ≫ (sectionSpaceHomEquiv p H M a').val at hs
    change (sectionSpaceHomEquiv p b M (m₀ ≫ G.map u.op)).val =
      u.left ▷ M ≫ (sectionSpaceHomEquiv p (e ≫ g) M m₀).val at hu
    have hAssoc : m₀ ≫ G.map u.op = m₁ ≫ m₂ ≫ m₃ ≫ G.map u.op := by
      change ((m₁ ≫ m₂) ≫ m₃) ≫ G.map u.op = _
      simp only [Category.assoc]
    rw [hAssoc] at hu
    rw [hs, hu, show (sectionSpaceHomEquiv p H M a').val = γ from congrArg Subtype.val
      ((sectionSpaceHomEquiv p H M).apply_symm_apply _)]
    change (s.left ▷ M) ≫ γ = (d ▷ M) ≫
      (sectionSpaceHomEquiv p (e ≫ g) M ((m₁ ≫ m₂) ≫ (baseChangeSectionIso g e z).hom)).val
    rw [baseChangeSectionIso_probe]
    have hEnd := congrArg Over.Hom.left (dependentSectionIso_adjunctSections π v
      (L.endpoint i q f z) (𝟙 M))
    change (sectionSpaceHomEquiv Z.hom e M (𝟙 M ≫ m₁ ≫ m₂)).val =
      (parameterSliceIso π v M).hom.left ≫
        ((Over.pullback π).map (sectionProbeEquiv v W M (𝟙 M))).left ≫
          (L.endpoint i q f z).left at hEnd
    rw [Category.id_comp] at hEnd
    rw [hEnd]
    change (SSet.ι₀ ▷ M) ≫ swapCylinderParameter K M ≫ (σ ▷ Δ[1]) ≫ L.lift = _
    have he : (SSet.ι₀ (X := K) ▷ M) ≫ swapCylinderParameter K M = SSet.ι₀ :=
      swapCylinderParameter_endpoint K M 0
    rw [← Category.assoc, he, Category.assoc, SSet.ι₀_comp_assoc]
    simp only [Category.assoc]
    change σ ≫ SSet.ι₀ ≫ L.lift = σ ≫ (L.endpoint i q f z).left ≫ pullback.fst p g
    rw [show (L.endpoint i q f z).left ≫ pullback.fst p g = SSet.ι₀ ≫ L.lift from
      pullback.lift_fst _ _ _]
  have hd : IsCofinal u.left := isCofinal_commaVertexProbe i q v
  have hu := geometric_sectionSpace_map_of_cofinal p
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
    u hd
  rw [hLeft] at hL
  let W' := simplicialGeometricWeakEquivalences.{u}
  let : W'.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hComp : W' (m₂ ≫ m₃ ≫ G.map u.op) :=
    W'.comp_mem _ _ (W'.of_isIso _) (W'.comp_mem _ _ (W'.of_isIso _) hu)
  exact W'.of_postcomp m₁ _ hComp hL


open PointwiseKanExtension in
set_option backward.isDefEq.respectTransparency false in
/-- If the actual comma cone on each target vertex is colimiting, the
dependent product comparison is a pointwise equivalence of right fibrations. -/
theorem ArrowFamilyCylinderLift.pointwiseEquivalence [B.Quasicategory] [C.Quasicategory]
    {y : C _⦋0⦌}
    (L : ArrowFamilyCylinderLift i q f
      (Over.mk (simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ C))))
    (h : ∀ v : (Δ[0] : SSet.{u}) ⟶ T, IsColimitDiagram (linkEvaluation i (v ≫ q) ≫ f)) :
    RightFibrationPointwiseEquivalence (L.comparison i q f _) := by
  let z := Over.mk (simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ C))
  let W := (Over.pullback (q ≫ f)).obj z
  let π := arrowFamilyTarget i q
  let Z := arrowComparisonTarget i q f z
  have hZ : rightFibrations z.hom := (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryProjection _)
  have hW : rightFibrations W.hom := rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hZ
  have hZZ : rightFibrations Z.hom := rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hZ
  have hDep := rightFibrations_dependentProduct_of_smooth π (isSmooth_arrowFamilyTarget i q) hZZ
  apply rightFibrationPointwiseEquivalence_of_vertexSectionComparisons _ hW hDep
  exact fun v ↦ geometric_vertexSections_of_commaColimit i q f L v (h v)

end Transport

end
end HigherToposTheory.PresheafArrowColimit
