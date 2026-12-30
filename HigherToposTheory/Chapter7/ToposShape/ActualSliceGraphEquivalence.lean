module

public import HigherToposTheory.Chapter7.ToposShape.ActualSliceCartesianCounit
import all HigherToposTheory.Chapter4.WeakExponentialLimit.CylinderPostcomposition
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ParameterizedTranspose
import HigherToposTheory.Chapter3.CartesianExponentials
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceCoefficientSection
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability

/-!
# The graph equivalence on a fixed mapping fiber

For the literal coefficient cylinder, its source projection is universal.
The exact graph triangle identifies the graph map as the inverse of the
associated mapping-space equivalence.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories HigherToposTheory.IntervalCorrespondence
open scoped Simplicial

universe u
namespace HigherToposTheory.ToposShape

noncomputable section

private abbrev I := (Δ[1] : SSet.{u})

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem hasSimplicialHomotopyInverse_of_graphTriangle
    {F C : SSet.{u}} [F.Quasicategory] [C.Quasicategory]
    (m : F ⟶ C) {x y : F _⦋0⦌} {L : C _⦋0⦌}
    (ε : Edge (m.app (op ⦋0⦌) y) L) (hu : IsUniversalArrowTo m ε) :
    let T := cylinderMappingFiber (m.app (op ⦋0⦌) x) L
    let W := cylinderMappingFiber x y
    ∀ (g : T ⟶ W),
      WeakExponentialLimit.ComposesOver (cylinderFamilyPrism g ≫ m)
        (snd T I ≫ SSet.yonedaEquiv.symm ε.edge) (cylinderFamilyPrism (𝟙 T)) →
      HasSimplicialHomotopyInverse g := by
  intro T W g hg
  have hStart : intervalFace W 0 ≫ cylinderFamilyPrism (𝟙 W) = SSet.const x :=
    WeakExponentialLimit.prism_start (𝟙 W)
  have hEnd : intervalFace W 1 ≫ cylinderFamilyPrism (𝟙 W) = SSet.const y :=
    WeakExponentialLimit.prism_end (𝟙 W)
  open WeakExponentialLimit in
  obtain ⟨r, hr⟩ := exists_cylinder_composite (cylinderFamilyPrism (𝟙 W) ≫ m)
    (snd W I ≫ SSet.yonedaEquiv.symm ε.edge) (a := m.app (op ⦋0⦌) x) (c := L)
    (by rw [← Category.assoc, hStart, SSet.const_comp])
    (by rw [← Category.assoc, hEnd, SSet.const_comp, intervalFace, lift_snd_assoc,
          ← SSet.comp_const (stdSimplex.isTerminalObj₀.from W) (stdSimplex.obj₀Equiv.symm 0), Category.assoc,
          ← stdSimplex.δ_one_eq_const, ε.δ_one_yonedaEquiv_symm,
          SSet.yonedaEquiv_symm_zero, SSet.comp_const])
    (by rw [intervalFace, lift_snd_assoc, ← SSet.comp_const (stdSimplex.isTerminalObj₀.from W),
          Category.assoc, ← stdSimplex.δ_zero_eq_const, ε.δ_zero_yonedaEquiv_symm,
          SSet.yonedaEquiv_symm_zero, SSet.comp_const])
  let : W.KanComplex := cylinderMappingFiber_kanComplex _ _
  let : T.KanComplex := cylinderMappingFiber_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace (m.app (op ⦋0⦌) x) L).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  have hIso : IsIso (toKanHomotopyCategory.map r) :=
    (hr.postcompose_iso_iff m ε (𝟙 W) r (by rw [toKanHomotopyCategory.map_id]; infer_instance)).2
      ((isIso_toKanHomotopyCategory_map_iff_of_kan _).2 (hu x))
  have hr' : WeakExponentialLimit.ComposesOver (cylinderFamilyPrism (𝟙 W) ≫ m)
      (snd W I ≫ SSet.yonedaEquiv.symm ε.edge) (cylinderFamilyPrism r) := hr
  have h := hr'.whisker g (𝟙 C)
  have h₁ : (g ▷ I) ≫ (cylinderFamilyPrism (𝟙 W) ≫ m) ≫ 𝟙 C =
      cylinderFamilyPrism g ≫ m := by
    have hp : (g ▷ I) ≫ cylinderFamilyPrism (𝟙 W) = cylinderFamilyPrism g :=
      (WeakExponentialLimit.prism_pre _ g).trans (congrArg cylinderFamilyPrism (Category.comp_id g))
    rw [Category.comp_id, ← Category.assoc (g ▷ I), hp]
  have h₂ : (g ▷ I) ≫ (snd W I ≫ SSet.yonedaEquiv.symm ε.edge) ≫ 𝟙 C =
      snd T I ≫ SSet.yonedaEquiv.symm ε.edge := by
    simp only [Category.comp_id, whiskerRight_snd_assoc]
  have h₃ : (g ▷ I) ≫ cylinderFamilyPrism r ≫ 𝟙 C = cylinderFamilyPrism (g ≫ r) := by
    rw [Category.comp_id]
    exact WeakExponentialLimit.prism_pre r g
  rw [h₁, h₂, h₃] at h
  have heq : toKanHomotopyCategory.map (𝟙 T) = toKanHomotopyCategory.map (g ≫ r) := by
    apply WeakExponentialLimit.post_eq (e := ε) (f := g ≫ cylinderMappingFiberMap m x y)
    · rw [cylinderMappingFiberMap_homEquiv, ← Category.assoc]
      exact hg
    · rw [cylinderMappingFiberMap_homEquiv, ← Category.assoc]
      exact h
  rw [Functor.map_comp, toKanHomotopyCategory.map_id] at heq
  have hgIsIso : IsIso (toKanHomotopyCategory.map g ≫ toKanHomotopyCategory.map r) := by
    rw [← heq]
    infer_instance
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    (IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map r))


private theorem isUniversalArrowTo_of_target_eq {F C : SSet.{u}} [C.Quasicategory]
    {m : F ⟶ C} {y : F _⦋0⦌} {L L' : C _⦋0⦌}
    {ε : Edge (m.app (op ⦋0⦌) y) L}
    (h : L = L') (hε : IsUniversalArrowTo m ε) :
    IsUniversalArrowTo m (ε.ofEq rfl h) := by
  subst L'
  exact hε

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The source projection of the specific coefficient cylinder is a universal
arrow from the literal slice. -/
theorem exists_universalArrow_actualSliceCoefficient (K L : spaces.{u} _⦋0⦌) :
    let C := spaces.{u}
    let I := (Δ[1] : SSet.{u + 1})
    let A := (Δ[0] : SSet.{u + 1})
    let E := (ihom I).obj C
    let p := targetEval C
    let a := arrowEndpoint C 0
    let F := fixedTargetArrowFiber (SSet.const K : A ⟶ C)
    let i : F ⟶ E := pullback.fst _ _
    ∀ (j : C ⟶ E) (l : I ⟶ (ihom (C ⊗ C)).obj E)
      (hj : j ≫ a = 𝟙 C) (_hJ : j ≫ p = SSet.const (spaces.ofKan onePointSpace.{u}))
      (_hEnd : stdSimplex.δ 0 ≫ l = functionSpaceDiagramPoint (snd C C ≫ j))
      (hl : l ≫ (ihom (C ⊗ C)).map p = SliceClassification.swapFamily (fst C C ≫ j))
      (_hCL : HigherToposTheory.IsCartesianEdge ((ihom (C ⊗ C)).map p) l),
      let y := (actualSliceCoefficientFiberFunctor j l hl K 0 ≫
        (pullback.congrHom rfl (actualSliceCoefficientBaseEdge_zero_of_source j hj K)).hom).app _ L
      ∃ ε : Edge ((i ≫ a).app (op ⦋0⦌) y) L,
        SSet.yonedaEquiv.symm ε.edge = lift (SSet.const (K, L)) (𝟙 I) ≫ uncurry l ≫ a ∧
        IsUniversalArrowTo (i ≫ a) ε := by
  intro C I A E p a F i j l hj hJ hEnd hl hCL y
  let k : A ⟶ C ⊗ C := SSet.const (K, L)
  let d : I ⟶ E := lift (SSet.const (K, L)) (𝟙 I) ≫ uncurry l
  have hpair : (SSet.const L : A ⟶ C) ≫ lift (SSet.const K) (𝟙 C) = k := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [k, SSet.comp_const] <;> rfl
  have hzero : stdSimplex.δ (1 : Fin 2) ≫ d = k ≫ SSet.ι₀ ≫ uncurry l := by
    have h : stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const (K, L)) (𝟙 I) = k ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, SSet.comp_const, SSet.ι₀, Category.assoc, lift_fst, Category.comp_id]
      · rw [Category.assoc, lift_snd, Category.comp_id, SSet.ι₀, Category.assoc, lift_snd,
          SSet.comp_const, stdSimplex.δ_one_eq_const]
    rw [show d = lift (SSet.const (K, L)) (𝟙 I) ≫ uncurry l from rfl, ← Category.assoc, h, Category.assoc]
  have hy : (SSet.const y : A ⟶ F) ≫ i = stdSimplex.δ (1 : Fin 2) ≫ d := by
    let J := actualSliceCoefficientFiberFunctor j l hl K 0
    let e := pullback.congrHom (rfl : p = p) (actualSliceCoefficientBaseEdge_zero_of_source j hj K)
    have hv : (SSet.const y : A ⟶ F) = SSet.const L ≫ J ≫ e.hom := (SSet.const_comp L _).symm
    have he : e.hom ≫ i = pullback.fst p (edgeEndpointPoint (actualSliceCoefficientBaseEdge j K) 0) := by
      dsimp only [e]
      rw [pullback.congrHom_hom, pullback.lift_fst, Category.comp_id]
    rw [hzero, hv, Category.assoc, Category.assoc, he, actualSliceCoefficientFiberFunctor_zero_fst,
      ← Category.assoc (SSet.const L : A ⟶ C), hpair]
  have hOne : stdSimplex.δ (0 : Fin 2) ≫ d = SSet.const L ≫ j := by
    have h : stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const (K, L)) (𝟙 I) = k ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, SSet.comp_const, SSet.ι₁, Category.assoc, lift_fst, Category.comp_id]
      · rw [Category.assoc, lift_snd, Category.comp_id, SSet.ι₁, Category.assoc, lift_snd,
          SSet.comp_const, stdSimplex.δ_zero_eq_const]
    rw [show d = lift (SSet.const (K, L)) (𝟙 I) ≫ uncurry l from rfl, ← Category.assoc, h,
      Category.assoc, uncurry_endpoint _ _ hEnd]
    have hK : k ≫ snd C C = (SSet.const L : A ⟶ C) := by rw [SSet.const_comp]; rfl
    rw [← Category.assoc, hK]
  let v := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ d)
  let γ : Edge (i.app (op ⦋0⦌) y) v := Edge.mk (SSet.yonedaEquiv d)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← hy, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]) (by
      rw [← stdSimplex.yonedaEquiv_δ_comp])
  have hγ : SSet.yonedaEquiv.symm γ.edge = d := Equiv.symm_apply_apply _ _
  have hp : HigherToposTheory.IsCartesianFibration p :=
    isCartesianFibration_targetEval isInfinityTopos_spaces
  have hCart : HigherToposTheory.IsCartesianEdge p (SSet.yonedaEquiv.symm γ.edge) := by
    rw [hγ]
    let kl : (C ⊗ C) _⦋0⦌ := (K, L)
    have hEval : l ≫ evalAtVertex kl E = d := comp_evalAtVertex kl l
    rw [← hEval]
    exact (isCartesianEdge_ihom_map_iff hp (C ⊗ C) l).1 hCL kl
  have hV₁ : p.app (op ⦋0⦌) v = spaces.ofKan onePointSpace.{u} := by
    change p.app (op ⦋0⦌) (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ d)) = _
    rw [← SSet.yonedaEquiv_comp, hOne, Category.assoc, hJ, SSet.comp_const, SSet.yonedaEquiv_const]
  have hV₀ : a.app (op ⦋0⦌) v = L := by
    change a.app (op ⦋0⦌) (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ d)) = _
    rw [← SSet.yonedaEquiv_comp, hOne, Category.assoc, hj, Category.comp_id, SSet.yonedaEquiv_const]
  let ε : Edge ((i ≫ a).app (op ⦋0⦌) y) L := (γ.map a).ofEq rfl hV₀
  have hε : SSet.yonedaEquiv.symm ε.edge = d ≫ a := by
    change SSet.yonedaEquiv.symm (a.app (op ⦋1⦌) γ.edge) = d ≫ a
    rw [← SSet.yonedaEquiv_symm_comp, hγ]
  refine ⟨ε, hε.trans (Category.assoc _ _ _), ?_⟩
  exact isUniversalArrowTo_of_target_eq hV₀
    (isUniversalArrowTo_strictSource_of_cartesian_toFinal hp K γ (hV₁.symm ▸ isFinal_onePointSpace) hCart)


private theorem hasSimplicialHomotopyInverse_of_graphTriangle_of_source_eq
    {F C : SSet.{u}} [F.Quasicategory] [C.Quasicategory]
    (m : F ⟶ C) {x y : F _⦋0⦌} {K L : C _⦋0⦌}
    (hx : m.app (op ⦋0⦌) x = K)
    (ε : Edge (m.app (op ⦋0⦌) y) L) (hu : IsUniversalArrowTo m ε)
    (g : cylinderMappingFiber K L ⟶ cylinderMappingFiber x y)
    (hg : WeakExponentialLimit.ComposesOver (cylinderFamilyPrism g ≫ m)
      (snd _ (Δ[1] : SSet.{u}) ≫ SSet.yonedaEquiv.symm ε.edge) (cylinderFamilyPrism (𝟙 _))) :
    HasSimplicialHomotopyInverse g := by
  subst K
  exact hasSimplicialHomotopyInverse_of_graphTriangle m ε hu g hg

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The graph map on the whole fixed-pair mapping object is an equivalence,
with the same underlying graph and exact coefficient endpoint. -/
theorem exists_actualSliceFixedPair_mappingFiber_equivalence (K L : spaces.{u} _⦋0⦌) :
    let C := spaces.{u}
    let I := (Δ[1] : SSet.{u + 1})
    let E := (ihom I).obj C
    let p := targetEval C
    let a := arrowEndpoint C 0
    let r := lift a p
    let T := cylinderMappingFiber K L
    let m : T ⟶ E := pullback.fst _ _
    let F := fixedTargetArrowFiber (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ C)
    let i : F ⟶ E := pullback.fst _ _
    ∀ (j : C ⟶ E) (l : I ⟶ (ihom (C ⊗ C)).obj E)
      (hj : j ≫ a = 𝟙 C)
      (_hJ : j ≫ p = SSet.const (spaces.ofKan onePointSpace.{u}))
      (_hEnd : stdSimplex.δ 0 ≫ l = functionSpaceDiagramPoint (snd C C ≫ j))
      (hl : l ≫ (ihom (C ⊗ C)).map p = SliceClassification.swapFamily (fst C C ≫ j))
      (_hCL : HigherToposTheory.IsCartesianEdge ((ihom (C ⊗ C)).map p) l)
      (t : (Δ[2] : SSet.{u + 1}) ⟶ (ihom E).obj E),
      stdSimplex.δ 0 ≫ t = l ≫ (pre r).app E →
      stdSimplex.δ 2 ≫ t ≫ (ihom E).map p = stdSimplex.σ 0 ≫ functionSpaceDiagramPoint a →
      SSet.ι₀ ≫ uncurry (stdSimplex.δ 2 ≫ t) = a ≫ curry (snd I C) →
      (stdSimplex.δ 1 ≫ t) ≫ (ihom E).map a = SliceClassification.swapFamily (𝟙 E) →
      let y := (actualSliceCoefficientFiberFunctor j l hl K 0 ≫
        (pullback.congrHom rfl (actualSliceCoefficientBaseEdge_zero_of_source j hj K)).hom).app _ L
      ∃ (x : F _⦋0⦌) (g : T ⟶ cylinderMappingFiber x y),
        (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ F) ≫ i = SSet.const K ≫ curry (snd I C) ∧
        cylinderFamilyPrism g ≫ i = (m ▷ I) ≫ uncurry (stdSimplex.δ 2 ≫ t) ∧
        HasSimplicialHomotopyInverse g := by
  intro C I E p a r T m F i j l hj hJ hEnd hl hCL t ht₀ ht hStart hInput y
  obtain ⟨x, g, hx, hg, hTri⟩ :=
    exists_actualSliceFixedPair_mappingFiber K L j l hj hl t ht₀ ht hStart hInput
  obtain ⟨ε, hε, hU⟩ := exists_universalArrow_actualSliceCoefficient K L j l hj hJ hEnd hl hCL
  have hx' : (i ≫ a).app (op ⦋0⦌) x = K := by
    let A := (Δ[0] : SSet.{u + 1})
    have hId : curry (snd I C) ≫ a = 𝟙 C := by
      change curry (snd I C) ≫ arrowEndpoint C 0 = _
      rw [curry_arrowEndpoint, leftCylinderEndpoint, lift_snd]
    have hX : (SSet.const x : A ⟶ F) ≫ i ≫ a = SSet.const K := by
      rw [← Category.assoc, hx, Category.assoc, hId, Category.comp_id]
    have h := congrArg SSet.yonedaEquiv hX
    rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
  let : F.Quasicategory := (isInfinityTopos_targetEvalFiber isInfinityTopos_spaces K).quasicategory
  refine ⟨x, g, hx, hg, hasSimplicialHomotopyInverse_of_graphTriangle_of_source_eq (i ≫ a) hx' ε hU g ?_⟩
  rw [hε]
  exact hTri

end
end HigherToposTheory.ToposShape
