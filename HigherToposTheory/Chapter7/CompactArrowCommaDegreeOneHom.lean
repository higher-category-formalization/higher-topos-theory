module

public import HigherToposTheory.Chapter7.CompactArrowCommaFixedEndpointFamily
public import HigherToposTheory.Chapter7.CompactArrowCommaProbeFiber
public import HigherToposTheory.Chapter4.RepresentableRightFibrations
import all HigherToposTheory.Chapter7.CompactArrowCommaFixedEndpointFamily
import all HigherToposTheory.Chapter7.CompactArrowCommaProbeFiber
import all HigherToposTheory.Chapter7.CompactArrowCommaProbeComparison
public import HigherToposTheory.Chapter7.CompactArrowCommaProbePrism
import all HigherToposTheory.Chapter7.CompactArrowCommaTargetChart
import all HigherToposTheory.Chapter7.CompactArrowPointComma
import all HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import all HigherToposTheory.Chapter7.CompactArrowCommaDegrees
import all HigherToposTheory.Chapter7.CompactArrowCommaCounitTransport
import all HigherToposTheory.Chapter6.NTopoi
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter5.SiftedColimitProducts
import HigherToposTheory.Chapter7.UniversalColimitProducts
import HigherToposTheory.Chapter3.RightFibrationEquivalenceTests
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts

/-!
# The native relative Hom of the original compact comma

The same-base comparison sends the original arrows with two prescribed
endpoints to the right fibration for the native product and pullback test.
The native counit determines a final arrow in the original family and
computes its canonical Kan comparison at every probe.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory SliceClassification
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem exists_compactProbeStrictChartFullyFaithful
    {Y : SSet.{u + 1}} [Y.Quasicategory]
    (F U : Y _⦋0⦌) (r : Y ⟶ sliceOver F)
    (J : compactArrowPointComma Y F ⟶ pullback (arrowEndpoint (sliceOver F) 1) r)
    (hJ : J ≫ pullback.snd (arrowEndpoint (sliceOver F) 1) r = compactArrowPointCommaBase Y F)
    (hFull : SimplicialMap.IsFullyFaithful (baseChangeMap hJ (SSet.const (X := Δ[0]) U))) :
    let T := (r ≫ sliceProj F).app (op ⦋0⦌) U
    let b := (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ Y)
    let C := pullback (compactArrowPointCommaBase Y F) b
    ∃ s : C ⟶ fixedTargetArrowFiber (SSet.const (X := Δ[0]) T),
      s ≫ pullback.fst (arrowEndpoint Y 1) (SSet.const T) =
        pullback.fst (compactArrowPointCommaBase Y F) b ≫ J ≫
          pullback.fst (arrowEndpoint (sliceOver F) 1) r ≫
            (ihom (Δ[1] : SSet.{u + 1})).map (sliceProj F) ∧
      SimplicialMap.IsFullyFaithful s := by
  intro T b C
  let Z := sliceOver F
  let L := sliceProj F
  let t := r.app (op ⦋0⦌) U
  let d := arrowEndpoint Z 1
  let b' : (Δ[0] : SSet.{u + 1}) ⟶ Z := SSet.const t
  let m := baseChangeMap hJ b
  let I := pullbackLeftPullbackSndIso d r b ≪≫ pullback.congrHom rfl (SSet.const_comp U r)
  let n := fixedTargetArrowFiberPostcomp L t
  let s := m ≫ I.hom ≫ n
  have hL := (isRightFibration_iff_rightFibrations L).1 (isRightFibration_simplicialOvercategoryProjection _)
  have hN : categoricalEquivalences n := by
    apply categoricalEquivalence_of_rlp_monomorphisms
    rw [SSet.rlp_monomorphisms]
    exact trivialKanFibrations_fixedTargetArrowFiberPostcomp L hL t
  have hNff : SimplicialMap.IsFullyFaithful n :=
    ((SimplicialMap.isGeometricEquivalence_iff n).1
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences n).2 hN)).1
  have hIff : SimplicialMap.IsFullyFaithful I.hom :=
    OrdinaryNerveAdjunction.isFullyFaithful_of_isIso I.hom
  have hS : SimplicialMap.IsFullyFaithful s :=
    AccessibleLocalization.isFullyFaithful_comp hFull
      (AccessibleLocalization.isFullyFaithful_comp hIff hNff)
  refine ⟨s, ?_, hS⟩
  have hn : n ≫ pullback.fst (arrowEndpoint Y 1) (SSet.const (X := Δ[0]) T) =
      pullback.fst d b' ≫ (ihom (Δ[1] : SSet.{u + 1})).map L := pullback.lift_fst _ _ _
  have hI : I.hom ≫ pullback.fst d b' = pullback.fst (pullback.snd d r) b ≫ pullback.fst d r := by
    have hK {c : (Δ[0] : SSet.{u + 1}) ⟶ Z} (h : b ≫ r = c) :
        (pullback.congrHom (f₁ := d) rfl h).hom ≫ pullback.fst d c =
          pullback.fst d (b ≫ r) := by
      subst c
      simp [pullback.congrHom]
    rw [Iso.trans_hom, Category.assoc, hK, pullbackLeftPullbackSndIso_hom_fst]
  change (m ≫ I.hom ≫ n) ≫ _ = _
  simp only [Category.assoc, hn]
  rw [← Category.assoc I.hom, hI, Category.assoc, ← Category.assoc m, baseChangeMap_fst hJ]
  rfl



/-- The initial side of the actual compact probe transport gives a
categorical equivalence on each strict original two-face fibre. -/
private theorem exists_originalCompactDegreeOneInitialChart
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    {F W : Y _⦋0⦌} (r : Y ⟶ sliceOver F)
    (J : compactArrowPointComma Y F ⟶ pullback (arrowEndpoint (sliceOver F) 1) r)
    (hJ : J ≫ pullback.snd (arrowEndpoint (sliceOver F) 1) r = compactArrowPointCommaBase Y F)
    (hFull : ∀ U : Y _⦋0⦌, SimplicialMap.IsFullyFaithful (baseChangeMap hJ (SSet.const (X := Δ[0]) U)))
    (s t : Over.mk (sliceProj W) ⟶ Over.mk (compactArrowCommaCoreBase F))
    (z : (sliceOver W) _⦋0⦌) :
    let I := (Δ[1] : SSet.{u + 1})
    let p := compactArrowPointCommaBase Y F
    let h := arrowEndpoint Y 1
    let ι := (cartesianEdgeSubcomplex p).ι
    let G := J ≫ pullback.fst (arrowEndpoint (sliceOver F) 1) r ≫ (ihom I).map (sliceProj F)
    let P := pointOvercategoryArrowPrism W ≫ r ≫ sliceProj F
    let D := originalFixedEndpointFamily hY F W s.left t.left
    let d : D.left ⟶ relativeDiagramCore p I := pullback.fst _ _
    let v := SSet.const (X := (Δ[0] : SSet.{u + 1})) z
    let A := pullback D.hom v
    let k := IntervalCorrespondence.intervalEdge z
    ∀ (S T : sliceOver W ⊗ I ⟶ (ihom I).obj Y),
      SSet.ι₀ ≫ S = s.left ≫ ι ≫ G →
      SSet.ι₀ ≫ T = t.left ≫ ι ≫ G →
      ∃ f : A ⟶ probeTransportArrowSpace h (k ≫ P) (k ≫ S) (k ≫ T) 0,
        categoricalEquivalences f ∧
        probeTransportArrowDiagram h (k ≫ P) (k ≫ S) (k ≫ T) 0 f =
          (pullback.fst D.hom v ▷ I) ≫ compactProbeArrowOfDiagram r J
            (d ≫ (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p I)).ι) := by
  intro I p h ι G P D d v A k S T hS hT
  let U := (sliceProj W).app (op ⦋0⦌) z
  let u := SSet.const (X := (Δ[0] : SSet.{u + 1})) U
  let C := pullback p u
  let c := pullback.fst p u
  let T₀ := (r ≫ sliceProj F).app (op ⦋0⦌) U
  let b := SSet.const (X := (Δ[0] : SSet.{u + 1})) T₀
  let V := pullback h b
  let n := pullback.fst h b
  let π := pullback.fst D.hom v
  let X := (s.left ≫ ι).app (op ⦋0⦌) z
  let Y' := (t.left ≫ ι).app (op ⦋0⦌) z
  have hx : p.app (op ⦋0⦌) X = U := congrArg (fun g : sliceOver W ⟶ Y ↦ g.app (op ⦋0⦌) z) s.w
  have hy : p.app (op ⦋0⦌) Y' = U := congrArg (fun g : sliceOver W ⟶ Y ↦ g.app (op ⦋0⦌) z) t.w
  let x := strictFiberVertex p X hx
  let y := strictFiberVertex p Y' hy
  have hx' : SSet.const (X := Δ[0]) x ≫ c = v ≫ s.left ≫ ι := by
    rw [SSet.const_comp, strictFiberVertex_fst, ← Category.assoc, SSet.const_comp, SSet.const_comp]
    rfl
  have hy' : SSet.const (X := Δ[0]) y ≫ c = v ≫ t.left ≫ ι := by
    rw [SSet.const_comp, strictFiberVertex_fst, ← Category.assoc, SSet.const_comp, SSet.const_comp]
    rfl
  obtain ⟨e, he⟩ := exists_originalCompactDegreeOneFiberIso hY s t z x y hx' hy'
  obtain ⟨j, hj, hjFF⟩ := exists_compactProbeStrictChartFullyFaithful F U r J hJ (hFull U)
  let j' : C ⟶ V := j
  have hj' : j' ≫ n = c ≫ G := hj
  let x' := j'.app (op ⦋0⦌) x
  let y' := j'.app (op ⦋0⦌) y
  have hk : stdSimplex.δ (1 : Fin 2) ≫ k = v ≫ SSet.ι₀ :=
    (edgeEndpointPoint_zero k).symm.trans (intervalEdge_endpoint z 0)
  have hB : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2).rev ≫ k ≫ P) = T₀ := by
    rw [show stdSimplex.δ (0 : Fin 2).rev = stdSimplex.δ (1 : Fin 2) from rfl,
      ← Category.assoc, hk, Category.assoc]
    have hP₀ : SSet.ι₀ ≫ P = sliceProj W ≫ r ≫ sliceProj F := by
      dsimp only [P]
      rw [← Category.assoc SSet.ι₀, pointOvercategoryArrowPrism_zero]
    rw [hP₀]
    simp [v, SSet.yonedaEquiv_const, T₀, U]
  have hEdge (l : sliceOver W ⊗ I ⟶ (ihom I).obj Y) :
      stdSimplex.δ (0 : Fin 2).rev ≫ k ≫ l = v ≫ SSet.ι₀ ≫ l := by
    rw [show stdSimplex.δ (0 : Fin 2).rev = stdSimplex.δ (1 : Fin 2) from rfl, ← Category.assoc, hk,
      Category.assoc]
  have hX : n.app (op ⦋0⦌) x' = SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2).rev ≫ k ≫ S) := by
    have hX' : stdSimplex.δ (0 : Fin 2).rev ≫ k ≫ S = SSet.const x' ≫ n := by
      calc
        _ = v ≫ s.left ≫ ι ≫ G := by rw [hEdge S, hS]
        _ = (SSet.const x ≫ c) ≫ G := by simp only [hx', Category.assoc]
        _ = SSet.const x' ≫ n := by
          rw [Category.assoc, ← hj', ← Category.assoc, SSet.const_comp]
    rw [hX', SSet.const_comp, SSet.yonedaEquiv_const]
  have hY' : n.app (op ⦋0⦌) y' = SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2).rev ≫ k ≫ T) := by
    have hY'' : stdSimplex.δ (0 : Fin 2).rev ≫ k ≫ T = SSet.const y' ≫ n := by
      calc
        _ = v ≫ t.left ≫ ι ≫ G := by rw [hEdge T, hT]
        _ = (SSet.const y ≫ c) ≫ G := by simp only [hy', Category.assoc]
        _ = SSet.const y' ≫ n := by
          rw [Category.assoc, ← hj', ← Category.assoc, SSet.const_comp]
    rw [hY'', SSet.const_comp, SSet.yonedaEquiv_const]
  have hCast (w : Y _⦋0⦌) (hw : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2).rev ≫ k ≫ P) = w)
      (x₁ y₁ : (pullback h (SSet.const (X := (Δ[0] : SSet.{u + 1})) w)) _⦋0⦌)
      (hx₁ : (pullback.fst h (SSet.const (X := Δ[0]) w)).app (op ⦋0⦌) x₁ =
        SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2).rev ≫ k ≫ S))
      (hy₁ : (pullback.fst h (SSet.const (X := Δ[0]) w)).app (op ⦋0⦌) y₁ =
        SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2).rev ≫ k ≫ T)) :
      ∃ I₁ : cylinderMappingFiber x₁ y₁ ≅ probeTransportArrowSpace h (k ≫ P) (k ≫ S) (k ≫ T) 0,
        ∀ (K : SSet.{u + 1}) (f : K ⟶ cylinderMappingFiber x₁ y₁),
          probeTransportArrowDiagram h (k ≫ P) (k ≫ S) (k ≫ T) 0 (f ≫ I₁.hom) =
            (strictFiberCylinderHomEquiv h w x₁ y₁ f).val := by
    subst w
    exact exists_probeTransportArrowSpaceIsoCylinder h (k ≫ P) (k ≫ S) (k ≫ T) 0 x₁ y₁ hx₁ hy₁
  obtain ⟨I₁, hI₁⟩ := hCast T₀ hB x' y' hX hY'
  let I₀ := compactCommaFixedEndpointIso hY F U x y
  let g := cylinderMappingFiberMap j' x y
  let f := e.hom ≫ I₀.inv ≫ g ≫ I₁.hom
  let : C.Quasicategory := quasicategory_compactCommaAt hY F U
  let : InnerFibration h := (EtaleSliceFibration.isCartesianFibration_targetEval hY).innerFibration
  let : V.Quasicategory := quasicategory_of_innerFibration (pullback.snd h b)
  let : (cylinderMappingFiber x y).KanComplex := cylinderMappingFiber_kanComplex x y
  let : (cylinderMappingFiber x' y').KanComplex := cylinderMappingFiber_kanComplex x' y'
  have hg : categoricalEquivalences g := (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2
    (hasSimplicialHomotopyInverse_cylinderMap_of_fullyFaithful j' hjFF x y)
  refine ⟨f, categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences.comp_mem _ _ hg (categoricalEquivalences.of_isIso _))), ?_⟩
  suffices hA : horizontalArrowDiagram (probeTransportArrowDiagram h (k ≫ P) (k ≫ S) (k ≫ T) 0 f) =
      horizontalArrowDiagram ((π ▷ I) ≫ compactProbeArrowOfDiagram r J
        (d ≫ (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p I)).ι)) by
    have h' := congrArg (fun φ ↦ (β_ A (Δ[1] : SSet.{u + 1})).hom ≫ uncurry φ) hA
    simpa only [uncurry_horizontalArrowDiagram] using h'
  let xy : (C ⊗ C) _⦋0⦌ := (x,y)
  have hC₀ : I₀.hom ≫ fixedEndpointArrowCoreArrow x y =
      pullback.fst (arrowEndpoints C) (SSet.const (X := Δ[0]) xy) :=
    compactCommaFixedEndpointIso_hom_arrow hY F U x y
  have hInv : I₀.inv ≫ pullback.fst (arrowEndpoints C) (SSet.const (X := Δ[0]) xy) =
      fixedEndpointArrowCoreArrow x y := by
    rw [← hC₀, Iso.inv_hom_id_assoc]
  rw [show f = (e.hom ≫ I₀.inv ≫ g) ≫ I₁.hom by simp only [f, Category.assoc], hI₁,
    strictFiberCylinderHomEquiv_arrow, horizontalArrowDiagram_comp]
  let xy' : (V ⊗ V) _⦋0⦌ := (x',y')
  change (e.hom ≫ I₀.inv ≫ g) ≫ pullback.fst (arrowEndpoints V) (SSet.const (X := Δ[0]) xy') ≫
    (ihom I).map n = _
  have hMap : g ≫ pullback.fst (arrowEndpoints V) (SSet.const (X := Δ[0]) xy') =
      pullback.fst (arrowEndpoints C) (SSet.const (X := Δ[0]) xy) ≫ (ihom I).map j' :=
    cylinderMappingFiberMap_comp_fst j' x y
  rw [Category.assoc e.hom, Category.assoc I₀.inv, reassoc_of% hMap,
    reassoc_of% hInv, ← Functor.map_comp, hj', Functor.map_comp, ← Category.assoc e.hom]
  have he' : e.hom ≫ fixedEndpointArrowCoreArrow x y ≫ (ihom I).map c =
      π ≫ d ≫ (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p I)).ι ≫ relativeDiagramForgetBase p I := he
  rw [Category.assoc e.hom, reassoc_of% he']
  apply congrArg (π ≫ ·)
  rw [compactProbeArrowOfDiagram, horizontalArrowDiagram,
    ← Category.assoc (β_ I D.left).hom, SymmetricCategory.symmetry, Category.id_comp, curry_uncurry]
  rfl

/-- The original fixed-endpoint family compares over the probe slice with the
actual product and pullback test. The witnesses specify the base counit, its
slice pullback, the chosen product, and both terminal compact endpoint charts. -/
theorem exists_compactProbeArrowNativeComparisonWithEndpoints
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    {F W : Y _⦋0⦌}
    (s t : Over.mk (sliceProj W) ⟶ Over.mk (compactArrowCommaCoreBase F)) :
    let D := originalFixedEndpointFamily hY F W s.left t.left
    rightFibrations D.hom →
    ∃ (r : Y ⟶ sliceOver F) (ε : SSet.Homotopy (r ≫ sliceProj F) (𝟙 Y))
      (J : compactArrowPointComma Y F ⟶ pullback (arrowEndpoint (sliceOver F) 1) r),
      let T := (r ≫ sliceProj F).app (op ⦋0⦌) W
      let v := SSet.const (X := (Δ[0] : SSet.{u + 1})) T
      let G := J ≫ pullback.fst (arrowEndpoint (sliceOver F) 1) r ≫ (ihom Δ[1]).map (sliceProj F)
      let i := (cartesianEdgeSubcomplex (compactArrowPointCommaBase Y F)).ι
      ∃ (P : SlicePullback v (SSet.const W) (SSet.yonedaEquiv.symm (homEdge ε W).edge))
        (B : sliceOver T ⊗ sliceOver T ⟶ (ihom (simplicialLeftCone binaryProductShape)).obj (sliceOver T))
        (a b : (sliceOver T) _⦋0⦌) (R : sliceOver T ⟶ sliceOver W),
        let test := lift (SSet.const (X := sliceOver W) a) P.functor ≫ productApex B
        J ≫ pullback.snd (arrowEndpoint (sliceOver F) 1) r = compactArrowPointCommaBase Y F ∧
        IsUniversalArrowTo (sliceProj F) (homEdge ε W) ∧
        IsBinaryProductFamily B ∧
        SSet.const (X := sliceOver W) a ≫ overcategoryArrow v =
          SSet.const ((s.left ≫ i ≫ G).app (op ⦋0⦌) (sliceOne W)) ∧
        (pullback.fst (arrowEndpoint Y 1) v).app (op ⦋0⦌)
          ((overcategoryToFixedTargetArrowFiber v).app (op ⦋0⦌) b) =
            (t.left ≫ i ≫ G).app (op ⦋0⦌) (sliceOne W) ∧
        IsQuasicategoryLeftAdjoint test R ∧
        ∃ m : D ⟶ Over.mk (arrowsIntoProjection test b), RightFibrationPointwiseEquivalence m := by
  intro D hD
  let E := compactArrowPointComma Y F
  let p := compactArrowPointCommaBase Y F
  let hp := isCartesianFibration_compactArrowPointCommaBase hY F
  let i := (cartesianEdgeSubcomplex p).ι
  let I := (Δ[1] : SSet.{u + 1})
  let j := (compactArrowCommaDegreeZeroIso hY F).hom.left
  let f := relativeDiagramCoreRestrict hp (stdSimplex.δ (1 : Fin 2)) ≫ j
  let g := relativeDiagramCoreRestrict hp (stdSimplex.δ (0 : Fin 2)) ≫ j
  let q : D.left ⟶ sliceOver W := D.hom
  let d : D.left ⟶ relativeDiagramCore p I := pullback.fst (lift f g) (lift s.left t.left)
  let a : D.left ⟶ (ihom I).obj E :=
    d ≫ (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p I)).ι ≫ relativeDiagramForgetBase p I
  have hBoth : d ≫ lift f g = q ≫ lift s.left t.left := pullback.condition
  have hf : d ≫ f = q ≫ s.left := by
    simpa only [Category.assoc, lift_fst] using congrArg (· ≫ fst _ _) hBoth
  have hg : d ≫ g = q ≫ t.left := by
    simpa only [Category.assoc, lift_snd] using congrArg (· ≫ snd _ _) hBoth
  have hd : d ≫ relativeDiagramCoreBase p I = q ≫ sliceProj W := by
    have hj : j ≫ compactArrowCommaCoreBase F = relativeDiagramCoreBase p Δ[0] :=
      Over.w (compactArrowCommaDegreeZeroIso hY F).hom
    have h := congrArg (· ≫ compactArrowCommaCoreBase F) hf
    have hs : s.left ≫ compactArrowCommaCoreBase F = sliceProj W := Over.w s
    simp only [f, Category.assoc, hj, hs] at h
    have hface := relativeDiagramCoreRestrict_base hp (stdSimplex.δ (1 : Fin 2))
    exact (congrArg (d ≫ ·) hface).symm.trans h
  have hCoord (δ : (Δ[0] : SSet.{u + 1}) ⟶ I) :
      d ≫ relativeDiagramCoreRestrict hp δ ≫ j ≫ i =
        a ≫ evalAtVertex (δ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) E := by
    dsimp only [j, i]
    rw [compactArrowCommaDegreeZeroIso_coordinates, relativeDiagramCoreRestrict_ι_assoc,
      leftFibrationCotensorMap_relativeDiagramForgetBase_assoc, SliceClassification.pre_evaluation]
    exact Category.assoc _ _ _ |>.symm
  have h₀ : a ≫ arrowEndpoint E 0 = q ≫ s.left ≫ i := by
    have h := hCoord (stdSimplex.δ (1 : Fin 2))
    change d ≫ relativeDiagramCoreRestrict hp (stdSimplex.δ (1 : Fin 2)) ≫ j ≫ i =
      a ≫ arrowEndpoint E 0 at h
    rw [← h]
    simpa only [f, Category.assoc] using congrArg (· ≫ i) hf
  have h₁ : a ≫ arrowEndpoint E 1 = q ≫ t.left ≫ i := by
    have h := hCoord (stdSimplex.δ (0 : Fin 2))
    change d ≫ relativeDiagramCoreRestrict hp (stdSimplex.δ (0 : Fin 2)) ≫ j ≫ i =
      a ≫ arrowEndpoint E 1 at h
    rw [← h]
    simpa only [g, Category.assoc] using congrArg (· ≫ i) hg
  obtain ⟨π, hπ, _⟩ := hY.exists_geometricMorphism_slice F
  let r := π.inverseImage
  obtain ⟨ε, hε, σ, hσ, hs, hb, hCσ⟩ := exists_cartesianTargetCounitSection hY F r hπ
  obtain ⟨J', hJ', _, hCJ, hFull⟩ := exists_compactArrowPointCommaTargetChart hY F r hπ
  let h := arrowEndpoint Y 1
  let P := pointOvercategoryArrowPrism W ≫ r ≫ sliceProj F
  let T := (r ≫ sliceProj F).app (op ⦋0⦌) W
  let u₀ := SSet.const (X := (Δ[0] : SSet.{u + 1})) T
  let Z := sliceOver T
  let : Z.Quasicategory := quasicategory_simplicialOvercategory _
  let : (sliceOver W).Quasicategory := quasicategory_simplicialOvercategory _
  let k := homEdge ε W
  obtain ⟨g', hg'⟩ := exists_slicePullbackFunctor (EtaleSliceFibration.isCartesianFibration_targetEval hY)
    (SSet.yonedaEquiv.symm k.edge)
  obtain ⟨P', _, hAdj⟩ := exists_rightAdjoint_compactProbeTest hY k hg'
  let hZ := isInfinityTopos_simplicialOvercategory hY T
  let B := binaryProductFamily hZ.exists_isLimitDiagram_binaryProduct
  have hB := isBinaryProductFamily_binaryProductFamily hZ.exists_isLimitDiagram_binaryProduct
  obtain ⟨S, a₀, Dtest, source, hS, hS₀, hSC, hA, haChart, hRead, hTest⟩ :=
    exists_compactProbeProductReadback hY F W r ε σ hσ hs hb (fun e ↦ (hCσ e).2) J' hJ' hCJ s P' hB
  let test := lift (SSet.const (X := sliceOver W) a₀) P'.functor ≫ productApex B
  obtain ⟨R, hR⟩ := hAdj a₀ hB
  obtain ⟨c, b, hc, hbc, H, hH, hHC, M, hM, hQ, m, _, hm⟩ :=
    exists_compactProbeArrowFamilyMapWithTriangles hY r J' hJ' hCJ s t q
      (d ≫ (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p I)).ι) hd h₀ h₁
      S hS hS₀ hSC source hA
  have hP₁ : SSet.ι₁ ≫ P = SSet.const T := by
    dsimp only [P]
    rw [← Category.assoc SSet.ι₁, pointOvercategoryArrowPrism_one, SSet.const_comp]
  have hRFM := rightFibrationPointwiseEquivalence_probeArrowMap_of_transportTriangles
    (EtaleSliceFibration.isCartesianFibration_targetEval hY)
    (isCocartesianFibration_arrowEndpoint_one Y) hD P S H.h hS hH hSC hHC M
    T source c hP₁ hA.symm (H.h₁.trans (congrArg SSet.const hc.symm)) hQ m hm (by
      intro x
      obtain ⟨f₀, hf₀, hf₀A⟩ := exists_originalCompactDegreeOneInitialChart
        hY r J' hJ' hFull s t x S H.h hS₀ H.h₀
      exact ⟨f₀, hf₀, hf₀A.trans (congrArg (fun w ↦ (pullback.fst q (SSet.const x) ▷ I) ≫ w) hM.symm)⟩)
  let jN := overcategoryToFixedTargetArrowFiber u₀
  have hSource : AreHomotopic source (test ≫ jN) :=
    hRead.trans (hTest.symm.comp_right jN)
  have hbChart := (congrArg (fun x ↦ (pullback.fst h u₀).app (op ⦋0⦌) x) hbc).trans hc
  subst c
  obtain ⟨mN, hmN⟩ := exists_nativeProbeArrowFamilyComparison
    (categoricalEquivalences_overcategoryToFixedTargetArrowFiber u₀) b test source hSource
  let hN := rightFibrations_arrowsIntoProjection test b
  refine ⟨r, ε, J', P', B, a₀, b, R, hJ', (hε W).1, hB, haChart, hbChart, hR, m ≫ mN, ?_⟩
  have hm₀ := ((rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence m hD hQ).1 hRFM).categoricalEquivalences
  have hm₁ := ((rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence mN hQ hN).1 hmN).categoricalEquivalences
  exact (rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence _ hD hN).2
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      (categoricalEquivalences.comp_mem _ _ hm₀ hm₁))

/-- The actual fixed-endpoint degree-one family over the original probe
slice is equivalent to the arrow family of a native product test with
a right adjoint. -/
theorem exists_compactProbeArrowNativeComparison
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    {F W : Y _⦋0⦌}
    (s t : Over.mk (sliceProj W) ⟶ Over.mk (compactArrowCommaCoreBase F)) :
    let D := originalFixedEndpointFamily hY F W s.left t.left
    rightFibrations D.hom →
    ∃ (T : Y _⦋0⦌) (test : sliceOver W ⟶ sliceOver T) (b : (sliceOver T) _⦋0⦌)
      (R : sliceOver T ⟶ sliceOver W),
      IsQuasicategoryLeftAdjoint test R ∧
      ∃ m : D ⟶ Over.mk (arrowsIntoProjection test b), RightFibrationPointwiseEquivalence m := by
  intro D hD
  obtain ⟨r, _, _, P, B, a, b, R, _, _, _, _, _, hR, m, hm⟩ :=
    exists_compactProbeArrowNativeComparisonWithEndpoints hY s t hD
  exact ⟨(r ≫ sliceProj F).app (op ⦋0⦌) W,
    lift (SSet.const (X := sliceOver W) a) P.functor ≫ productApex B, b, R, hR, m, hm⟩

/-- The native Hom counit determines a final point in the actual
fixed-endpoint family over the same representing vertex. The two
canonical probe restriction maps agree on the whole Kan fibre. -/
theorem exists_finalCompactProbeCounitAndComparison
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    {F W : Y _⦋0⦌}
    (s t : Over.mk (sliceProj W) ⟶ Over.mk (compactArrowCommaCoreBase F)) :
    let D := originalFixedEndpointFamily hY F W s.left t.left
    ∀ hD : rightFibrations D.hom,
    letI : (sliceOver W).Quasicategory := quasicategory_simplicialOvercategory _
    letI : InnerFibration D.hom := ((isRightFibration_iff_rightFibrations D.hom).2 hD).innerFibration
    letI : D.left.Quasicategory := quasicategory_of_innerFibration D.hom
    ∃ (T : Y _⦋0⦌) (test : sliceOver W ⟶ sliceOver T) (b : (sliceOver T) _⦋0⦌)
      (R : sliceOver T ⟶ sliceOver W) (ε : SSet.Homotopy (R ≫ test) (𝟙 (sliceOver T))),
      let Q := arrowsInto test b
      let q := arrowsIntoProjection test b
      letI : (sliceOver T).Quasicategory := quasicategory_simplicialOvercategory _
      let hQ := rightFibrations_arrowsIntoProjection test b
      letI : Q.Quasicategory := quasicategory_arrowsInto test b
      let z := arrowsIntoVertex test (homEdge ε b)
      IsUniversalArrowTo test (homEdge ε b) ∧
      ∃ (m : Over.mk q ⟶ D) (e : D.left _⦋0⦌)
        (h : (SSet.const (X := Δ[0]) e) ≫ D.hom = (SSet.const (X := Δ[0]) z) ≫ q),
        RightFibrationPointwiseEquivalence m ∧ m.left.app (op ⦋0⦌) z = e ∧ IsFinal D.left e ∧
        (∀ d : (sliceOver W) _⦋0⦌,
          ∃ k : rightFibrationFiberToKan D.hom hD d ≅ rightFibrationFiberToKan q hQ d,
            rightFibrationSliceComparison D.hom hD e d ≫ k.hom =
              (rightFibrationBaseSliceToKanIsoOfEq D.hom q e z d h).hom ≫
                rightFibrationSliceComparison q hQ z d) := by
  intro D hD
  let : (sliceOver W).Quasicategory := quasicategory_simplicialOvercategory _
  let : InnerFibration D.hom := ((isRightFibration_iff_rightFibrations D.hom).2 hD).innerFibration
  let : D.left.Quasicategory := quasicategory_of_innerFibration D.hom
  obtain ⟨T, test, b, R, hR, f, hf⟩ := exists_compactProbeArrowNativeComparison hY s t hD
  let : (sliceOver T).Quasicategory := quasicategory_simplicialOvercategory _
  let q := arrowsIntoProjection test b
  let hQ := rightFibrations_arrowsIntoProjection test b
  let : (arrowsInto test b).Quasicategory := quasicategory_arrowsInto test b
  obtain ⟨ε, hε⟩ := hR.exists_isUniversalArrowTo
  let z := arrowsIntoVertex test (homEdge ε b)
  have hz : IsFinal (arrowsInto test b) z := (isUniversalArrowTo_iff_isFinal test _).1 (hε b)
  obtain ⟨m, hm₀, hm₁⟩ := ((rightFibrationPointwiseEquivalence_tfae f hD hQ).out 1 2).1 hf
  have hm : RightFibrationPointwiseEquivalence m :=
    ((rightFibrationPointwiseEquivalence_tfae m hQ hD).out 2 1).1
      (show HasSimplicialHomotopyInverseOver m from ⟨f, hm₁, hm₀⟩)
  let e := m.left.app (op ⦋0⦌) z
  let : (Over.mk (arrowsIntoProjection test b)).left.Quasicategory := quasicategory_arrowsInto test b
  have he : IsFinal D.left e := (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences
    ((rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence m hQ hD).1 hm).categoricalEquivalences z).1 hz
  have hb : SSet.const (X := Δ[0]) z ≫ q = SSet.const (X := Δ[0]) e ≫ D.hom := by
    change SSet.const z ≫ q = SSet.const (m.left.app (op ⦋0⦌) z) ≫ D.hom
    exact (congrArg (SSet.const z ≫ ·) m.w.symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ D.hom) (SSet.const_comp z m.left)))
  refine ⟨T,test,b,R,ε,hε b,m,e,hb.symm,hm,rfl,he,?_⟩
  intro d
  let h : rightFibrationFiberToKan q hQ d ⟶ rightFibrationFiberToKan D.hom hD d :=
    KanHomotopyCategory.classOf (vertexFiberMap q D.hom m.left m.w (SSet.const d))
  let : IsIso h := (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 (hm (SSet.const d))
  let I := rightFibrationBaseSliceToKanIsoOfEq q D.hom z e d hb
  let I' := rightFibrationBaseSliceToKanIsoOfEq D.hom q e z d hb.symm
  have hI : I'.hom = I.inv := by
    rfl
  have hNat : rightFibrationSliceComparison q hQ z d ≫ h =
      I.hom ≫ rightFibrationSliceComparison D.hom hD e d :=
    rightFibrationSliceComparison_naturality q D.hom hQ hD m.left m.w z d
  let k := (asIso h).symm
  refine ⟨k, ?_⟩
  change rightFibrationSliceComparison D.hom hD e d ≫ (asIso h).inv =
    I'.hom ≫ rightFibrationSliceComparison q hQ z d
  rw [hI, ← Iso.inv_hom_id_assoc I (rightFibrationSliceComparison D.hom hD e d), ← hNat]
  calc
    _ = I.inv ≫ rightFibrationSliceComparison q hQ z d ≫ (h ≫ (asIso h).inv) := by
      simp only [Category.assoc]
    _ = _ := by rw [show h ≫ (asIso h).inv = 𝟙 _ from (asIso h).hom_inv_id, Category.comp_id]

end
end HigherToposTheory
