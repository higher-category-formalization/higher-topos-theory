module

public import HigherToposTheory.Chapter7.ToposShape.ActualSliceMarkedGraph
public import HigherToposTheory.Chapter7.ToposShape.ActualSliceCoefficientInverseImage
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceMarkedGraph
import HigherToposTheory.Chapter6.GeometricMorphismDuality
import HigherToposTheory.Chapter4.PointedYonedaTriangles
public import HigherToposTheory.Chapter4.WeakExponentialLimit.ParameterizedTranspose

/-!
# Mapping fibers of the actual slice graph

Restricting the actual graph triangle to fixed source and target retains a map
of whole mapping simplicial sets into the literal slice and its specified
triangle with the coefficient projection.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.ToposShape
open HigherToposTheory.ProperGeometricMorphisms
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u
namespace HigherToposTheory.ToposShape

noncomputable section

private def reverseCylinderParam (A : SSet.{u}) :
    A.op ⊗ (Δ[1] : SSet.{u}) ⟶ (A ⊗ (Δ[1] : SSet.{u})).op :=
  (A.op ◁ (stdSimplex.opIso ⦋1⦌).inv) ≫ (opTensorIso A (Δ[1] : SSet.{u})).inv

private theorem reverseCylinderParam_ι₀ (A : SSet.{u}) :
    SSet.ι₀ ≫ reverseCylinderParam A = SSet.opFunctor.map (SSet.ι₁ : A ⟶ A ⊗ Δ[1]) := by
  ext n a; rfl

private theorem reverseCylinderParam_ι₁ (A : SSet.{u}) :
    SSet.ι₁ ≫ reverseCylinderParam A = SSet.opFunctor.map (SSet.ι₀ : A ⟶ A ⊗ Δ[1]) := by
  ext n a; rfl

/-- A vertical cylinder over one base vertex reverses inside its actual strict
fibre. Its two evaluated endpoints are the original endpoints in reverse order. -/
theorem exists_oppositeVerticalCylinder {A X S : SSet.{u}} (p : X ⟶ S)
    (k : S _⦋0⦌) (g : A ⊗ (Δ[1] : SSet.{u}) ⟶ X) (hg : g ≫ p = SSet.const k) :
    let F := pullback p (SSet.const k : (Δ[0] : SSet.{u}) ⟶ S)
    let j : F ⟶ X := pullback.fst _ _
    ∃ g' : A.op ⊗ (Δ[1] : SSet.{u}) ⟶ F.op,
      SSet.ι₀ ≫ g' ≫ SSet.opFunctor.map j = SSet.opFunctor.map (SSet.ι₁ ≫ g) ∧
      SSet.ι₁ ≫ g' ≫ SSet.opFunctor.map j = SSet.opFunctor.map (SSet.ι₀ ≫ g) := by
  intro F j
  let g₀ : A ⊗ (Δ[1] : SSet.{u}) ⟶ F := pullback.lift g (stdSimplex.isTerminalObj₀.from _)
    (by rw [hg, SSet.comp_const])
  have h₀ : g₀ ≫ j = g := pullback.lift_fst _ _ _
  let g' := reverseCylinderParam A ≫ SSet.opFunctor.map g₀
  refine ⟨g', ?_, ?_⟩
  · change SSet.ι₀ ≫ (reverseCylinderParam A ≫ SSet.opFunctor.map g₀) ≫ SSet.opFunctor.map j = _
    rw [Category.assoc, ← Functor.map_comp, h₀, ← Category.assoc, reverseCylinderParam_ι₀,
      ← Functor.map_comp]
  · change SSet.ι₁ ≫ (reverseCylinderParam A ≫ SSet.opFunctor.map g₀) ≫ SSet.opFunctor.map j = _
    rw [Category.assoc, ← Functor.map_comp, h₀, ← Category.assoc, reverseCylinderParam_ι₁,
      ← Functor.map_comp]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The entire graph family for a fixed source and target reverses in the
opposite of the literal strict slice. Its endpoints are the exact coefficient
and the identity arrow at the fixed source, with the coefficient first. -/
theorem exists_actualSliceFixedPairOppositeGraph (K L : spaces.{u} _⦋0⦌) :
    let C := spaces.{u}
    let I := (Δ[1] : SSet.{u + 1})
    let E := (ihom I).obj C
    let p := targetEval C
    let a := arrowEndpoint C 0
    let r := lift a p
    let T := pullback r (SSet.const (K, L) : (Δ[0] : SSet.{u + 1}) ⟶ C ⊗ C)
    let F := fixedTargetArrowFiber (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ C)
    let j : F ⟶ E := pullback.fst _ _
    ∀ (f : C ⟶ E) (l : I ⟶ (ihom (C ⊗ C)).obj E)
      (_hf₀ : f ≫ a = 𝟙 C) (_hf₁ : f ≫ p = SSet.const (spaces.ofKan onePointSpace.{u}))
      (_hl₀ : stdSimplex.δ 0 ≫ l = functionSpaceDiagramPoint (snd C C ≫ f))
      (_hlp : l ≫ (ihom (C ⊗ C)).map p = SliceClassification.swapFamily (fst C C ≫ f))
      (_hl : IsCartesianEdge ((ihom (C ⊗ C)).map p) l)
      (_hc : ∀ (k : C _⦋0⦌) (v : I ⟶ C),
        IsCartesianEdge p (lift v (SSet.const k) ≫ SSet.ι₀ ≫ uncurry l)),
    ∃ g : T.op ⊗ I ⟶ F.op,
      SSet.ι₀ ≫ g ≫ SSet.opFunctor.map j =
        SSet.opFunctor.map ((SSet.const (K, L) : T ⟶ C ⊗ C) ≫ SSet.ι₀ ≫ uncurry l) ∧
      SSet.ι₁ ≫ g ≫ SSet.opFunctor.map j =
        SSet.opFunctor.map (SSet.const K ≫ curry (snd I C)) := by
  intro C I E p a r T F j f l hf₀ hf₁ hl₀ hlp hl hc
  obtain ⟨t, ht₀, _, _, ht, hStart, _, _⟩ := exists_actualSliceGraphTriangle.{u} f l hf₀ hf₁ hl₀ hlp hl hc
  let i : T ⟶ E := pullback.fst _ _
  have hi : i ≫ r = SSet.const (K, L) := by
    change pullback.fst r (SSet.const (K, L)) ≫ r = _
    rw [pullback.condition, SSet.comp_const]
  have hia : i ≫ a = SSet.const K := by
    calc
      i ≫ a = i ≫ r ≫ fst C C := by rw [show r = lift a p from rfl, lift_fst]
      _ = SSet.const K := by rw [← Category.assoc, hi, SSet.const_comp]; rfl
  let G : T ⊗ I ⟶ E := (i ▷ I) ≫ uncurry (stdSimplex.δ 2 ≫ t)
  have hVertical : G ≫ p = SSet.const K := by
    change ((i ▷ I) ≫ uncurry (stdSimplex.δ 2 ≫ t)) ≫ p = _
    rw [Category.assoc, uncurry_vertical _ _ ht, whiskerRight_fst_assoc, hia, SSet.comp_const]
  obtain ⟨g, hg₀, hg₁⟩ := exists_oppositeVerticalCylinder p K G hVertical
  have hι₀ : SSet.ι₀ ≫ G = SSet.const K ≫ curry (snd I C) := by
    change SSet.ι₀ ≫ (i ▷ I) ≫ uncurry (stdSimplex.δ 2 ≫ t) = _
    rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, hStart, ← Category.assoc, hia]
  have hι₁ : SSet.ι₁ ≫ G = SSet.const (K, L) ≫ SSet.ι₀ ≫ uncurry l := by
    change SSet.ι₁ ≫ (i ▷ I) ≫ uncurry (stdSimplex.δ 2 ≫ t) = _
    rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, actualSliceGraphTriangle_target l r t ht₀,
      ← Category.assoc i r, hi]
  exact ⟨g, hg₀.trans (congrArg SSet.opFunctor.map hι₁), hg₁.trans (congrArg SSet.opFunctor.map hι₀)⟩

private theorem exists_cylinderFamilyPrism_of_endpoints {A X : SSet.{u}} {x y : X _⦋0⦌}
    (g : A ⊗ (Δ[1] : SSet.{u}) ⟶ X) (hx : SSet.ι₀ ≫ g = SSet.const x)
    (hy : SSet.ι₁ ≫ g = SSet.const y) :
    ∃ f : A ⟶ cylinderMappingFiber x y, cylinderFamilyPrism f = g := by
  let e := cylinderMappingFiberHomEquiv (T := A) x y
  let I := (Δ[1] : SSet.{u})
  let t := (β_ I A).hom ≫ g
  have h₀ : leftCylinderEndpoint 0 A ≫ t = SSet.const x := by
    change leftCylinderEndpoint 0 A ≫ (β_ I A).hom ≫ g = _
    rw [← ι₀_braiding_eq_leftCylinderEndpoint, Category.assoc, SymmetricCategory.symmetry_assoc, hx]
  have h₁ : leftCylinderEndpoint 1 A ≫ t = SSet.const y := by
    change leftCylinderEndpoint 1 A ≫ (β_ I A).hom ≫ g = _
    rw [← ι₁_braiding_eq_leftCylinderEndpoint, Category.assoc, SymmetricCategory.symmetry_assoc, hy]
  refine ⟨e.symm ⟨t, h₀, h₁⟩, ?_⟩
  rw [cylinderFamilyPrism]
  change (β_ A I).hom ≫ (e (e.symm ⟨t, h₀, h₁⟩)).val = g
  rw [Equiv.apply_symm_apply]
  exact SymmetricCategory.symmetry_assoc _ _ _

/-- The source of the chosen base edge is the original space. -/
theorem actualSliceCoefficientBaseEdge_zero_of_source
    (j : spaces.{u} ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u})
    (hj : j ≫ arrowEndpoint spaces.{u} 0 = 𝟙 _) (K : spaces.{u} _⦋0⦌) :
    edgeEndpointPoint (actualSliceCoefficientBaseEdge j K) 0 = SSet.const K := by
  rw [actualSliceCoefficientBaseEdge_endpoint, hj]
  rfl

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The fixed-source and fixed-target graph gives one map of strict
mapping objects into the literal slice. Its endpoint is the coefficient
vertex of the same Cartesian pullback cylinder. -/
theorem exists_actualSliceFixedPair_mappingFiber (K L : spaces.{u} _⦋0⦌) :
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
      (hl : l ≫ (ihom (C ⊗ C)).map p = SliceClassification.swapFamily (fst C C ≫ j))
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
        WeakExponentialLimit.ComposesOver (cylinderFamilyPrism g ≫ i ≫ a)
          (snd T I ≫ lift (SSet.const (K, L)) (𝟙 I) ≫ uncurry l ≫ a)
          (cylinderFamilyPrism (𝟙 T)) := by
  intro C I E p a r T m F i j l hj hl t ht₀ ht hStart hInput y
  have hm : m ≫ r = SSet.const (K, L) := by
    change pullback.fst r (SSet.const (K, L)) ≫ r = _
    rw [pullback.condition, SSet.comp_const]
  have hma : m ≫ a = SSet.const K := by
    calc
      m ≫ a = m ≫ r ≫ fst C C := by rw [show r = lift a p from rfl, lift_fst]
      _ = SSet.const K := by rw [← Category.assoc, hm, SSet.const_comp]; rfl
  let G : T ⊗ I ⟶ E := (m ▷ I) ≫ uncurry (stdSimplex.δ 2 ≫ t)
  have hVertical : G ≫ p = SSet.const K := by
    change ((m ▷ I) ≫ uncurry (stdSimplex.δ 2 ≫ t)) ≫ p = _
    rw [Category.assoc, uncurry_vertical _ _ ht, whiskerRight_fst_assoc, hma, SSet.comp_const]
  let H : T ⊗ I ⟶ F := pullback.lift G (stdSimplex.isTerminalObj₀.from _) (by
    rw [hVertical, SSet.comp_const])
  have hH : H ≫ i = G := pullback.lift_fst _ _ _
  have hι₀ : SSet.ι₀ ≫ G = SSet.const K ≫ curry (snd I C) := by
    change SSet.ι₀ ≫ (m ▷ I) ≫ uncurry (stdSimplex.δ 2 ≫ t) = _
    rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, hStart, ← Category.assoc, hma]
  have hι₁ : SSet.ι₁ ≫ G = SSet.const (K, L) ≫ SSet.ι₀ ≫ uncurry l := by
    change SSet.ι₁ ≫ (m ▷ I) ≫ uncurry (stdSimplex.δ 2 ≫ t) = _
    rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, actualSliceGraphTriangle_target l r t ht₀,
      ← Category.assoc m r, hm]
  let z₀ : (Δ[0] : SSet.{u + 1}) ⟶ F :=
    pullback.lift (SSet.const K ≫ curry (snd I C)) (𝟙 _) (by
      rw [Category.assoc]
      have hp' : curry (snd I C) ≫ p = 𝟙 C := by
        change curry (snd I C) ≫ arrowEndpoint C 1 = _
        rw [curry_arrowEndpoint, leftCylinderEndpoint, lift_snd]
      rw [hp', Category.id_comp, Category.comp_id])
  let x := SSet.yonedaEquiv z₀
  have hx (A : SSet.{u + 1}) : (SSet.const x : A ⟶ F) ≫ i = SSet.const K ≫ curry (snd I C) := by
    have hz : (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ F) = z₀ := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
    have hzi : z₀ ≫ i = SSet.const K ≫ curry (snd I C) := pullback.lift_fst _ _ _
    let d := stdSimplex.isTerminalObj₀.from A
    rw [← SSet.comp_const (f := d), Category.assoc, hz, hzi, ← Category.assoc, SSet.comp_const]
  have hL : (SSet.const y : T ⟶ F) ≫ i = SSet.const (K, L) ≫ SSet.ι₀ ≫ uncurry l := by
    let J := actualSliceCoefficientFiberFunctor j l hl K 0
    let e := pullback.congrHom (rfl : p = p) (actualSliceCoefficientBaseEdge_zero_of_source j hj K)
    let v : T ⟶ C := SSet.const L
    have hv : SSet.const y = v ≫ J ≫ e.hom := (SSet.const_comp L _).symm
    have he : e.hom ≫ i = pullback.fst p (edgeEndpointPoint (actualSliceCoefficientBaseEdge j K) 0) := by
      dsimp only [e]
      rw [pullback.congrHom_hom, pullback.lift_fst, Category.comp_id]
    have hPair : v ≫ lift (SSet.const K) (𝟙 C) = SSet.const (K, L) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [v, SSet.comp_const] <;> rfl
    rw [hv, Category.assoc, Category.assoc, he, actualSliceCoefficientFiberFunctor_zero_fst,
      ← Category.assoc v (lift _ _), hPair]
  have hH₀ : SSet.ι₀ ≫ H = SSet.const x := by
    apply pullback.hom_ext
    · rw [Category.assoc, hH, hι₀, hx]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hH₁ : SSet.ι₁ ≫ H = SSet.const y := by
    apply pullback.hom_ext
    · rw [Category.assoc, hH, hι₁, hL]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  obtain ⟨g, hg⟩ := exists_cylinderFamilyPrism_of_endpoints H hH₀ hH₁
  have hgE : cylinderFamilyPrism g ≫ i = G := by rw [hg, hH]
  let S := (m ▷ (Δ[2] : SSet.{u + 1})) ≫ uncurry t ≫ a
  have hface (n : Fin 3) : (T ◁ stdSimplex.δ n) ≫ S = (m ▷ I) ≫ uncurry (stdSimplex.δ n ≫ t) ≫ a := by
    change (T ◁ stdSimplex.δ n) ≫ (m ▷ Δ[2]) ≫ uncurry t ≫ a = _
    rw [← Category.assoc, whisker_exchange, Category.assoc, ← uncurry_natural_left_assoc]
  refine ⟨x, g, hx _, hgE, S, ?_, ?_, ?_⟩
  · rw [hface, ← Category.assoc (cylinderFamilyPrism g), hgE]
    rfl
  · have hConst : ((SSet.const (K, L) : T ⟶ C ⊗ C) ▷ I) =
        snd T I ≫ lift (SSet.const (K, L)) (𝟙 I) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    have hWhisk : (m ▷ I) ≫ (r ▷ I) = snd T I ≫ lift (SSet.const (K, L)) (𝟙 I) := calc
      _ = (m ≫ r) ▷ I := (comp_whiskerRight m r I).symm
      _ = _ := by rw [hm]; exact hConst
    rw [hface, ht₀, uncurry_pre_app]
    calc
      _ = ((m ▷ I) ≫ (r ▷ I)) ≫ (uncurry l ≫ a) := by simp only [Category.assoc]
      _ = _ := by rw [hWhisk]; simp only [Category.assoc]
  · rw [hface, ← uncurry_natural_right, hInput, SliceClassification.swapFamily, uncurry_curry,
      ← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc,
      ← uncurry_natural_left, Category.comp_id, cylinderFamilyPrism,
      cylinderMappingFiberHomEquiv_uncurry, Category.id_comp]

end
end HigherToposTheory.ToposShape
