module

public import HigherToposTheory.Chapter5.CompactObjectsHomotopyPullbacks
import all HigherToposTheory.Chapter5.CompactObjectsHomotopyPullbacks
public import HigherToposTheory.Chapter5.FilteredDiagramLimitComparison
import all HigherToposTheory.Chapter5.FilteredDiagramLimitComparison
import LeanFormalizations.Quasicategories.FilteredColimitKanHomotopyEquivalences
public import HigherToposTheory.Chapter5.KanEnrichedProducts
import HigherToposTheory.Chapter5.CompactCardinalBounds
import HigherToposTheory.Chapter1.GeometricKanComparison
public import HigherToposTheory.Chapter5.FilteredCofinalPoset.StageCompatibleMap
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
public import HigherToposTheory.Chapter5.ProductColimits

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

variable {I : Type u} (C : I → SSet.{u})
  (x y : (Δ[0] : SSet.{u}) ⟶ ∏ᶜ C)

abbrev pointProductFactors (i : I) : SSet.{u} :=
  (corepresentingLeftFibration (x ≫ Pi.π C i) (y ≫ Pi.π C i)).left

abbrev pointProductProjection (i : I) :
    (corepresentingLeftFibration x y).left ⟶ pointProductFactors C x y i :=
  (corepresentingLeftFibrationMap (Pi.π C i) rfl rfl).left

private abbrev projectedPointSlices (i : I) :=
  simplicialUndercategory (x ≫ Pi.π C i)

private theorem pointProductProjection_hom_ext {T : SSet.{u}}
    (a b : T ⟶ (corepresentingLeftFibration x y).left)
    (h : ∀ i, a ≫ pointProductProjection C x y i = b ≫ pointProductProjection C x y i) :
    a = b := by
  apply pullback.hom_ext
  · let e := simplicialUndercategoryPiIso x
    apply (cancel_mono e.hom).1
    apply Pi.hom_ext
    intro i
    simp only [Category.assoc, e, simplicialUndercategoryPiIso_hom_π]
    have he := congrArg (· ≫ pullback.fst (simplicialUndercategoryProjection (x ≫ Pi.π C i))
      (y ≫ Pi.π C i)) (h i)
    simpa only [Category.assoc, pointProductProjection, corepresentingLeftFibrationMap_fst,
      ] using he
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private def pointProductSliceLift : (∏ᶜ pointProductFactors C x y) ⟶ simplicialUndercategory x :=
  Pi.lift (fun i ↦ Pi.π (pointProductFactors C x y) i ≫ pullback.fst
      (simplicialUndercategoryProjection (x ≫ Pi.π C i)) (y ≫ Pi.π C i)) ≫
    (simplicialUndercategoryPiIso x).inv

@[reassoc]
private theorem pointProductSliceLift_π (i : I) :
    pointProductSliceLift C x y ≫ simplicialUndercategoryPostcomp x (Pi.π C i) =
      Pi.π (pointProductFactors C x y) i ≫ pullback.fst _ _ := by
  rw [← simplicialUndercategoryPiIso_hom_π, pointProductSliceLift, Category.assoc,
    Iso.inv_hom_id_assoc, Pi.lift_comp_π]

private theorem pointProductSliceLift_over :
    pointProductSliceLift C x y ≫ simplicialUndercategoryProjection x =
      stdSimplex.isTerminalObj₀.from (∏ᶜ pointProductFactors C x y) ≫ y := by
  apply Pi.hom_ext
  intro i
  rw [Category.assoc, ← simplicialUndercategoryPostcompTo_projection x (Pi.π C i) rfl,
    ← Category.assoc (pointProductSliceLift C x y), pointProductSliceLift_π, Category.assoc, pullback.condition,
    Category.assoc, ← Category.assoc (Pi.π (pointProductFactors C x y) i)]
  exact congrArg (· ≫ y ≫ Pi.π C i) (stdSimplex.isTerminalObj₀.hom_ext _ _)

private def pointProductLift :
    (∏ᶜ pointProductFactors C x y) ⟶ (corepresentingLeftFibration x y).left :=
  pullback.lift (pointProductSliceLift C x y) (stdSimplex.isTerminalObj₀.from _)
    (pointProductSliceLift_over C x y)

private theorem pointProductLift_projection (i : I) :
    pointProductLift C x y ≫ pointProductProjection C x y i =
      Pi.π (pointProductFactors C x y) i := by
  apply pullback.hom_ext
  · rw [Category.assoc, pointProductProjection, corepresentingLeftFibrationMap_fst,
      ← Category.assoc, pointProductLift, pullback.lift_fst]
    exact pointProductSliceLift_π C x y i
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The original point mapping fiber in a simplicial product is the strict
product of the original point mapping fibers in its factors. -/
def corepresentingPointPiIso :
    (corepresentingLeftFibration x y).left ≅ ∏ᶜ pointProductFactors C x y where
  hom := Pi.lift (pointProductProjection C x y)
  inv := pointProductLift C x y
  hom_inv_id := by
    apply pointProductProjection_hom_ext C x y
    intro i
    rw [Category.assoc, pointProductLift_projection, Pi.lift_comp_π, Category.id_comp]
  inv_hom_id := by
    apply Pi.hom_ext
    intro i
    rw [Category.assoc, Pi.lift_comp_π, pointProductLift_projection, Category.id_comp]

@[reassoc]
theorem corepresentingPointPiIso_hom_π (i : I) :
    (corepresentingPointPiIso C x y).hom ≫ Pi.π (pointProductFactors C x y) i =
      pointProductProjection C x y i := Pi.lift_comp_π _ _


section ProductComparison

open CompactDiagramComparison LeanFormalizations.Quasicategories

private theorem geometricWeakEquivalences_limMap_discrete {I : Type u}
    {A B : Discrete I ⥤ SSet.{u}} (f : A ⟶ B)
    (hA : ∀ i, (A.obj i).KanComplex) (hB : ∀ i, (B.obj i).KanComplex)
    (hf : ∀ i, simplicialGeometricWeakEquivalences (f.app i)) :
    simplicialGeometricWeakEquivalences (limMap f) := by
  let a := HasLimit.isoOfNatIso (Discrete.natIsoFunctor (F := A))
  let b := HasLimit.isoOfNatIso (Discrete.natIsoFunctor (F := B))
  let g : ∀ i : I, A.obj (Discrete.mk i) ⟶ B.obj (Discrete.mk i) :=
    fun i ↦ f.app (Discrete.mk i)
  have h : a.hom ≫ Limits.Pi.map g = limMap f ≫ b.hom := by
    apply Limits.Pi.hom_ext
    intro i
    rw [Category.assoc, Limits.Pi.map_π, ← Category.assoc]
    change (a.hom ≫ limit.π _ (Discrete.mk i)) ≫ g i =
      limMap f ≫ b.hom ≫ limit.π _ (Discrete.mk i)
    simp [a, b, g]
  have hπ := simplicialGeometricWeakEquivalences_piMap_of_kan (fun i ↦ hA (Discrete.mk i))
    (fun i ↦ hB (Discrete.mk i)) g (fun i ↦ hf (Discrete.mk i))
  rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso a.hom, h,
    simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso] at hπ
  exact hπ

/-- For a `κ`-small product of strict cones of Kan complexes the comparison
for the product is a weak equivalence if the comparisons of all factors
are weak equivalences. The cone projections are the original product
projections. -/
theorem withTerminalComparison_product_weak {J : Type u} [SmallCategory J]
    {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered J κ]
    {I : Type u} (hI : HasCardinalLT I κ)
    (F : I → WithTerminal J ⥤ SSet.{u})
    (hKan : ∀ i j, ((F i).obj j).KanComplex)
    (hCol : ∀ i, simplicialGeometricWeakEquivalences
      (CompactDiagramComparison.withTerminalComparison (F i))) :
    simplicialGeometricWeakEquivalences
      (CompactDiagramComparison.withTerminalComparison (∏ᶜ F)) := by
  let : CategoryTheory.IsFiltered J := isFiltered_of_isCardinalFiltered J κ
  let G := Discrete.functor F
  let η := diagramWithTerminalComparison G
  have h : simplicialGeometricWeakEquivalences (limMap η) :=
    geometricWeakEquivalences_limMap_discrete η
      (fun i ↦ kanComplex_colimit_of_filtered _ (fun j ↦ hKan i.as (.of j)))
      (fun i ↦ hKan i.as .star) (fun i ↦ hCol i.as)
  let hL := (hasCardinalLT_arrow_discrete_iff κ).2 hI
  rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso
      (terminalComparisonSourceIso hL G).hom,
    withTerminalComparison_limit_eq hL G,
    simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso] at h
  exact h

end ProductComparison

section Stages

open CorepresentingStages
open LeanFormalizations.Quasicategories
variable {J : Type u} [PartialOrder J] [CategoryTheory.IsFiltered J]
variable (c : simplicialRightCone (nerve J) ⟶ ∏ᶜ C)

private abbrev corepresentingProductFactorCone (i : I) : WithTerminal J ⥤ SSet.{u} :=
  strictKanCone (coneBase J) (corepresentingLeftFibration (x ≫ Pi.π C i) (c ≫ Pi.π C i))

private abbrev corepresentingProductCone :
    strictKanCone (coneBase J) (corepresentingLeftFibration x c) ⟶
    ∏ᶜ corepresentingProductFactorCone C x c :=
  Pi.lift fun i ↦ Functor.whiskerRight
    (strictConeMap (coneBase J) (corepresentingLeftFibrationMap (Pi.π C i) rfl rfl))
    filteredColimitKanReplacement

omit [CategoryTheory.IsFiltered J] in
private theorem corepresentingProductCone_weak_at [∀ i, (C i).Quasicategory] (j : WithTerminal J) :
    simplicialGeometricWeakEquivalences ((corepresentingProductCone C x c).app j) := by
  let : (∏ᶜ C).Quasicategory := quasicategory_pi_of_factors (C := C) inferInstance
  let U := (stages (coneBase J)).obj j
  let v := stageVertex j
  let t := v ≫ U.hom
  let E := corepresentingLeftFibration x c
  let R := filteredColimitKanReplacement
  let w := fiberToStage U v x c
  let a := w ≫ filteredColimitKanReplacementUnit.app _
  let b (i : I) :=
    fiberToStage U v (x ≫ Pi.π C i) (c ≫ Pi.π C i) ≫ filteredColimitKanReplacementUnit.app _
  let η := corepresentingProductCone C x c
  let P := fun i ↦ (corepresentingProductFactorCone C x c i).obj j
  let e := corepresentingPointPiIso C x (t ≫ c)
  let iso := PreservesProduct.iso ((evaluation (WithTerminal J) SSet.{u}).obj j)
    (corepresentingProductFactorCone C x c)
  let B : ∏ᶜ pointProductFactors C x (t ≫ c) ⟶ ∏ᶜ P  := Limits.Pi.map b
  have hSquare : a ≫ η.app j ≫ iso.hom = e.hom ≫ B := by
    apply Pi.hom_ext
    intro i
    let p := Pi.π C i
    let m := corepresentingLeftFibrationMap p (rfl : x ≫ p = x ≫ p) (rfl : c ≫ p = c ≫ p)
    let m₀ := corepresentingLeftFibrationMap p (rfl : x ≫ p = x ≫ p)
      (by rw [Category.assoc] : (t ≫ c) ≫ p = t ≫ (c ≫ p))
    have hpi : η ≫ Pi.π (corepresentingProductFactorCone C x c) i =
        Functor.whiskerRight (strictConeMap (coneBase J) m) R := Pi.lift_comp_π _ _
    have hIso : iso.hom ≫ Pi.π P i =
        (Pi.π (corepresentingProductFactorCone C x c) i).app j :=
      piComparison_comp_π _ _ _
    have hNat : filteredColimitKanReplacementUnit.app _ ≫
        (Functor.whiskerRight (strictConeMap (coneBase J) m) R).app j =
      stageMap U m ≫ filteredColimitKanReplacementUnit.app _ :=
      (filteredColimitKanReplacementUnit.naturality (stageMap U m)).symm
    have hw : m₀.left ≫ fiberToStage U v (x ≫ p) (c ≫ p) = w ≫ stageMap U m :=
      fiberToStage_naturality U v p (rfl : x ≫ p = x ≫ p) (rfl : c ≫ p = c ≫ p)
    have hm : pointProductProjection C x (t ≫ c) i = m₀.left := rfl
    let π := Pi.π P i
    let ρ := (Pi.π (corepresentingProductFactorCone C x c) i).app j
    let unit := filteredColimitKanReplacementUnit.app (stageTotal U E)
    let unit' := filteredColimitKanReplacementUnit.app
      (stageTotal U (corepresentingLeftFibration (x ≫ p) (c ≫ p)))
    let mi := (Functor.whiskerRight (strictConeMap (coneBase J) m) R).app j
    have hProj : B ≫ π = Pi.π (pointProductFactors C x (t ≫ c)) i ≫ b i :=
      Limits.Pi.map_π _ _
    calc
      _ = a ≫ η.app j ≫ (iso.hom ≫ π) :=
        (Category.assoc a (η.app j ≫ iso.hom) π).trans
          (congrArg (a ≫ ·) (Category.assoc (η.app j) iso.hom π))
      _ = a ≫ η.app j ≫ ρ := congrArg (fun r ↦ a ≫ η.app j ≫ r) hIso
      _ = a ≫ (η ≫ Pi.π (corepresentingProductFactorCone C x c) i).app j := rfl
      _ = a ≫ mi := congrArg (fun r ↦ a ≫ r.app j) hpi
      _ = w ≫ unit ≫ mi := Category.assoc w unit mi
      _ = w ≫ stageMap U m ≫ unit' := congrArg (w ≫ ·) hNat
      _ = (w ≫ stageMap U m) ≫ unit' := (Category.assoc w (stageMap U m) unit').symm
      _ = (m₀.left ≫ fiberToStage U v (x ≫ p) (c ≫ p)) ≫ unit' := congrArg (· ≫ unit') hw.symm
      _ = m₀.left ≫ b i := Category.assoc m₀.left (fiberToStage U v (x ≫ p) (c ≫ p)) unit'
      _ = pointProductProjection C x (t ≫ c) i ≫ b i := congrArg (· ≫ b i) hm.symm
      _ = (e.hom ≫ Pi.π _ i) ≫ b i :=
        congrArg (· ≫ b i) (corepresentingPointPiIso_hom_π C x (t ≫ c) i).symm
      _ = _ := by
        change (e.hom ≫ Pi.π _ i) ≫ b i = (e.hom ≫ B) ≫ π
        exact (Category.assoc e.hom (Pi.π _ i) (b i)).trans
          ((congrArg (e.hom ≫ ·) hProj.symm).trans (Category.assoc e.hom B π).symm)
  have ha : simplicialGeometricWeakEquivalences a :=
    simplicialGeometricWeakEquivalences.comp_mem _ _
      (fiberToStage_weak U v (stageVertex_cofinal j) x c) (kanUnit_weak _)
  have hb (i : I) : simplicialGeometricWeakEquivalences (b i) :=
    simplicialGeometricWeakEquivalences.comp_mem _ _
      (fiberToStage_weak U v (stageVertex_cofinal j) (x ≫ Pi.π C i) (c ≫ Pi.π C i))
      (kanUnit_weak _)
  have hK (i : I) : (pointProductFactors C x (t ≫ c) i).KanComplex := by
    let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    exact kanComplex_pullback_of_leftFibrations _
      ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)) _
  have hB : simplicialGeometricWeakEquivalences B :=
    simplicialGeometricWeakEquivalences_piMap_of_kan hK
      (fun i ↦ kanComplex_strictKanCone_obj (coneBase J) _ j) b hb
  have hIso : simplicialGeometricWeakEquivalences (a ≫ η.app j ≫ iso.hom) := by
    rw [hSquare]
    exact (simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso e.hom B).2 hB
  have : IsIso (toKanHomotopyCategory.map a) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 ha
  have hFinal := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hIso
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
  simpa only [Functor.map_comp, isIso_comp_left_iff, isIso_comp_right_iff] using hFinal

/-- The geometric compactness comparison on a product commutes with
restriction to a small ordinarily `κ`-filtered poset cone. -/
theorem geometric_corepresentingProduct_of_poset
    [∀ i, (C i).Quasicategory] {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered J κ]
    (hI : HasCardinalLT I κ)
    (h : ∀ i, simplicialGeometricWeakEquivalences
      (corepresentingConeComparison (x ≫ Pi.π C i) (c ≫ Pi.π C i)).left) :
    simplicialGeometricWeakEquivalences (corepresentingConeComparison x c).left := by
  let r := coneBase J
  let η := corepresentingProductCone C x c
  apply (strictKanComparison_iff r (corepresentingLeftFibration x c)).1
  apply (withTerminalComparison_weakEquivalence_iff η (corepresentingProductCone_weak_at C x c)).2
  exact withTerminalComparison_product_weak hI (corepresentingProductFactorCone C x c)
    (fun i j ↦ kanComplex_strictKanCone_obj _ _ j)
    (fun i ↦ (strictKanComparison_iff r _).2 (h i))

end Stages


/-- The comparison on the original product cone follows from the
coordinate comparisons after cofinal reindexing with the same apex. -/
theorem geometric_corepresentingProduct {K : SSet.{u}} [∀ i, (C i).Quasicategory]
    {κ : Cardinal.{v}} (hI : HasCardinalLT I κ) (hK : IsKappaFiltered K κ)
    (c : simplicialRightCone K ⟶ ∏ᶜ C)
    (h : ∀ i, simplicialGeometricWeakEquivalences
      (corepresentingConeComparison (x ≫ Pi.π C i) (c ≫ Pi.π C i)).left) :
    simplicialGeometricWeakEquivalences (corepresentingConeComparison x c).left := by
  let : (∏ᶜ C).Quasicategory := quasicategory_pi_of_factors (C := C) inferInstance
  obtain ⟨τ, hτ, hIτ, hτκ⟩ := exists_smallRegularProductBound hI hK.2.1
  have hKτ := hK.of_lift_le hτ hτκ
  let : Fact τ.IsRegular := ⟨hτ⟩
  obtain ⟨J, _, i, hJ, hi⟩ := exists_cofinal_filteredPoset hKτ
  let : IsCardinalFiltered J τ :=
    { nonempty_cocone := fun F hF ↦ by
        have hSize : HasCardinalLT (Set.range F.obj) τ :=
          (hasCardinalLT_of_hasCardinalLT_arrow hF).of_surjective
            (Set.rangeFactorization F.obj) Set.rangeFactorization_surjective
        obtain ⟨z, hz⟩ := hJ _ hSize
        exact ⟨{ pt := z, ι.app j := homOfLE (hz _ (Set.mem_range_self j)) }⟩ }
  let : CategoryTheory.IsFiltered J := isFiltered_of_isCardinalFiltered J τ
  let r := simplicialRightConeFunctor.map i
  apply (geometric_corepresentingConeComparison_iff_cofinal_restriction hi x c).2
  apply geometric_corepresentingProduct_of_poset C x (r ≫ c) hIτ
  intro j
  exact (congrArg (fun d ↦ simplicialGeometricWeakEquivalences
    (corepresentingConeComparison (x ≫ Pi.π C j) d).left)
    (Category.assoc r c (Pi.π C j))).mpr
    ((geometric_corepresentingConeComparison_iff_cofinal_restriction hi _ _).1 (h j))

/-- A point of a `κ`-small product is compact when each of its actual
coordinate projections is compact. -/
theorem isKappaCompact_productOfProjections [∀ i, (C i).Quasicategory]
    {κ : Cardinal.{v}} (hI : HasCardinalLT I κ)
    (hx : ∀ i, IsKappaCompact (x ≫ Pi.π C i) κ) :
    IsKappaCompact x κ := by
  intro K hK c hc
  exact geometric_corepresentingProduct C x hI hK c
    (fun i ↦ hx i hK _ ((isColimitDiagram_pi_iff c).1 hc i))

end

end HigherToposTheory
