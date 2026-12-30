module

public import HigherToposTheory.Chapter7.ToposShape.ActualSliceGraphEquivalence
public import HigherToposTheory.Chapter7.ToposShape.ActualSliceRawRepresentedGraph
public import HigherToposTheory.Chapter7.ToposShape.RepresentableSliceShape
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceCartesianCounit
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceClassifiedInverseImage
import HigherToposTheory.Chapter7.ToposShape.ActualSliceStrictClassifierMap
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceRawRepresentedGraph
import all HigherToposTheory.Chapter7.ToposShape.RepresentableSliceMapping
import all HigherToposTheory.Chapter6.SliceClassifyingTopos
import HigherToposTheory.Chapter6.ConnectivityInvariance
import LeanFormalizations.Quasicategories.HomotopyPullbackFullness

/-!
# The actual identity graph in the canonical and marked slices

The actual graph's diagonal composes with its universal counit to
the identity. Comparing with the canonical unit and its counit gives
a vertical equivalence of the coefficient endpoints. The comparison
also holds for the graph evaluated in its marked Cartesian chart.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.SliceClassification
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v

namespace HigherToposTheory.ToposShape

noncomputable section

/-- The canonical slice unit at the terminal object of the join-model
slice, adjoint to the identity of the space. -/
def actualSliceCanonicalUnitEdge (K : spaces.{u} _⦋0⦌) :
    (spaceSliceTopos K).Edge (overcategoryVertex (Edge.id K))
      ((spaceSliceMorphism K).inverseImage.app (op ⦋0⦌) K) :=
  spaceSliceUnitEdge K

set_option backward.isDefEq.respectTransparency false in
private theorem exists_diagonalComparison_of_universalArrows
    {P C : SSet.{u}} [P.Quasicategory] [C.Quasicategory] (m : P ⟶ C)
    {x y y' : P _⦋0⦌} {K : C _⦋0⦌}
    (ε : Edge (m.app (op ⦋0⦌) y) K) (ε' : Edge (m.app (op ⦋0⦌) y') K)
    (hε : IsUniversalArrowTo m ε) (hε' : IsUniversalArrowTo m ε')
    (d : Edge x y) (d' : Edge x y')
    (h : homMk (d.map m) ≫ homMk ε = homMk (d'.map m) ≫ homMk ε') :
    ∃ θ : Edge y' y, IsIso (homMk θ) ∧
      homMk (θ.map m) ≫ homMk ε = homMk ε' ∧ homMk d = homMk d' ≫ homMk θ := by
  obtain ⟨θ, hθ⟩ := hε.exists_edge ε'
  refine ⟨θ, (hε.iff_isIso hθ).1 hε', hθ, ?_⟩
  obtain ⟨a, ha⟩ := exists_edge_of_homotopyCategory_hom (homMk d' ≫ homMk θ)
  rw [← ha]
  apply hε.homMk_eq
  have hm : homMk (a.map m) = homMk (d'.map m) ≫ homMk (θ.map m) := by
    exact (congrArg (mapHomotopyCategory m).map ha).trans (Functor.map_comp _ _ _)
  rw [hm, Category.assoc, hθ]
  exact h

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Any actual diagonal that cancels its chosen universal counit is the
canonical slice unit up to a vertical equivalence of the coefficient
endpoint. The comparison is in the literal strict slice. -/
theorem exists_actualSliceDiagonalComparison_toCanonicalUnit
    (K : spaces.{u} _⦋0⦌) :
    let C := spaces.{u}
    let I := (Δ[1] : SSet.{u + 1})
    let A := (Δ[0] : SSet.{u + 1})
    let J := spaceSliceTopos K
    let P := fixedTargetArrowFiber (SSet.const K : A ⟶ C)
    let i : P ⟶ (ihom I).obj C := pullback.fst _ _
    let m := i ≫ arrowEndpoint C 0
    let q := overcategoryToFixedTargetArrowFiber (SSet.const K : A ⟶ C)
    let q₀ : J _⦋0⦌ := overcategoryVertex (Edge.id K)
    let x : P _⦋0⦌ := q.app (op ⦋0⦌) q₀
    let y' := q.app (op ⦋0⦌) ((spaceSliceMorphism K).inverseImage.app (op ⦋0⦌) K)
    ∀ {y : P _⦋0⦌} (ε : Edge (m.app (op ⦋0⦌) y) K) (_hε : IsUniversalArrowTo m ε)
      (d : Edge x y),
      let e : Edge (m.app (op ⦋0⦌) x) K := (Edge.id K).ofEq
        (by rw [← simplicialOvercategoryProjection_overcategoryVertex (Edge.id K),
          ← overcategoryToFixedTargetArrowFiber_source (SSet.const K : A ⟶ C)]; rfl) rfl
      homMk (d.map m) ≫ homMk ε = homMk e →
      ∃ θ : Edge y' y, IsIso (homMk θ) ∧
        homMk d = homMk ((actualSliceCanonicalUnitEdge K).map q) ≫ homMk θ := by
  intro C I A J P i m q q₀ x y' y ε hε d e hd
  let v := simplicialOvercategoryProjection (SSet.const K : A ⟶ C)
  let r := (spaceSliceMorphism K).inverseImage
  let η := spaceSliceUnit K
  have hη := spaceSliceUnit_isUnit K
  let : J.Quasicategory := quasicategory_simplicialOvercategory _
  let hCart := isCartesianFibration_targetEval isInfinityTopos_spaces.{u}
  let : InnerFibration (pullback.snd (targetEval C) (SSet.const K : A ⟶ C)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hCart).innerFibration
  let : P.Quasicategory := quasicategory_of_innerFibration (pullback.snd (targetEval C) (SSet.const K : A ⟶ C))
  obtain ⟨ε₀, hTriangle, hε₀⟩ := SliceClassification.exists_counit η hη
  let εJ : Edge (v.app (op ⦋0⦌) (r.app (op ⦋0⦌) K)) K := SliceClassification.homEdge ε₀ K
  obtain ⟨εU, hεU⟩ := (isQuasicategoryLeftAdjoint_spaceSliceProjection K).exists_isUniversalArrowTo
  let γ : Edge (v.app (op ⦋0⦌) (r.app (op ⦋0⦌) K)) K := SliceClassification.homEdge εU K
  have hγ : IsUniversalArrowTo v γ := hεU K
  let z := r.app (op ⦋0⦌) K
  obtain ⟨a, ha⟩ := hγ.exists_edge εJ
  obtain ⟨s, hs⟩ := (hε₀ z K).2 (homMk γ)
  have ha' : (mapHomotopyCategory v).map (homMk a) ≫ homMk γ = homMk εJ := ha
  have hs' : (mapHomotopyCategory v).map s ≫ homMk εJ = homMk γ := hs
  have h_inj : Function.Injective (fun b : HomotopyCategory.mk z ⟶ HomotopyCategory.mk z ↦
      (mapHomotopyCategory v).map b ≫ homMk γ) := by
    intro b c h
    obtain ⟨b, rfl⟩ := exists_edge_of_homotopyCategory_hom b
    obtain ⟨c, rfl⟩ := exists_edge_of_homotopyCategory_hom c
    exact hγ.homMk_eq h
  have hIdentity := (mapHomotopyCategory v).map_id (HomotopyCategory.mk z)
  have hIso : IsIso (homMk a) := by
    refine ⟨s, ?_, ?_⟩
    · apply (hε₀ z K).1
      change (mapHomotopyCategory v).map (homMk a ≫ s) ≫ homMk εJ =
        (mapHomotopyCategory v).map (𝟙 (HomotopyCategory.mk z)) ≫ homMk εJ
      rw [Functor.map_comp, Category.assoc, hs', ha', hIdentity, Category.id_comp]
    · apply h_inj
      change (mapHomotopyCategory v).map (s ≫ homMk a) ≫ homMk γ =
        (mapHomotopyCategory v).map (𝟙 (HomotopyCategory.mk z)) ≫ homMk γ
      rw [Functor.map_comp, Category.assoc, ha', hs', hIdentity, Category.id_comp]
  have hUniv : IsUniversalArrowTo v εJ := (hγ.iff_isIso ha).2 hIso
  have hSource : q ≫ m = v :=
    overcategoryToFixedTargetArrowFiber_source (SSet.const K : A ⟶ C)
  have hCounit {m' : J ⟶ C} (h' : m' = v) :
      ∃ (ε' : Edge (m'.app (op ⦋0⦌) (r.app (op ⦋0⦌) K)) K),
        ε'.edge = εJ.edge ∧ IsUniversalArrowTo m' ε' := by
    subst m'
    exact ⟨εJ, rfl, hUniv⟩
  obtain ⟨ε', hEdge, hε'⟩ := hCounit hSource
  have hSurj : Function.Surjective (q.app (op ⦋0⦌)) := by
    change Function.Surjective ((overcategoryToFixedTargetArrowFiber (SSet.const K)).app (op ⦋0⦌))
    rw [← SSet.yonedaEquiv_symm_zero]
    exact overcategoryToFixedTargetArrowFiber_surjective_vertices K
  have hStrict : IsUniversalArrowTo m ε' := isUniversalArrowTo_of_surjectiveFullSourceComparison q m
    (categoricalEquivalences_overcategoryToFixedTargetArrowFiber _) hSurj ε' hε'
  have hUnit : homMk (((actualSliceCanonicalUnitEdge K).map q).map m) ≫ homMk ε' = homMk e := by
    have hId : v.app (op ⦋0⦌) q₀ = K := simplicialOvercategoryProjection_overcategoryVertex (Edge.id K)
    have hAux {v' : J ⟶ C} (hv' : v' = v)
        (γ : Edge (v'.app (op ⦋0⦌) (r.app (op ⦋0⦌) K)) K)
        (hγ : γ.edge = εJ.edge) (w : Edge (v'.app (op ⦋0⦌) q₀) K)
        (hw : w.edge = (Edge.id K).edge) :
        homMk ((actualSliceCanonicalUnitEdge K).map v') ≫ homMk γ = homMk w := by
      subst v'
      have hγ' : γ = εJ := Edge.ext hγ
      subst γ
      let l := v.app (op ⦋0⦌) q₀
      let u₀ : Edge l (v.app (op ⦋0⦌) (r.app (op ⦋0⦌) l)) :=
        (SliceClassification.homEdge η q₀).map v
      let c₀ : Edge (v.app (op ⦋0⦌) (r.app (op ⦋0⦌) l)) l := SliceClassification.homEdge ε₀ l
      have hTri : homMk u₀ ≫ homMk c₀ = 𝟙 _ := hTriangle q₀
      let hEnd := congrArg (fun k ↦ v.app (op ⦋0⦌) (r.app (op ⦋0⦌) k)) hId
      have eU : (actualSliceCanonicalUnitEdge K).map v = u₀.ofEq rfl hEnd := by
        apply Edge.ext
        dsimp only [actualSliceCanonicalUnitEdge, spaceSliceUnitEdge, HigherToposTheory.sliceUnitSection, u₀]
        rfl
      have eC : εJ = c₀.ofEq hEnd hId := by
        apply Edge.ext
        exact congrArg (fun a ↦ (SliceClassification.homEdge ε₀ a).edge) hId.symm
      have eW : w = (Edge.id l).ofEq rfl hId := by
        apply Edge.ext
        exact hw.trans (congrArg (fun a ↦ (Edge.id a).edge) hId.symm)
      have hU := LeanFormalizations.Quasicategories.homMk_ofEq u₀ rfl hEnd
      have hC := LeanFormalizations.Quasicategories.homMk_ofEq c₀ hEnd hId
      have hW := LeanFormalizations.Quasicategories.homMk_ofEq (Edge.id l) rfl hId
      rw [eqToHom_refl, Category.id_comp] at hU hW
      rw [eU, eC, eW, hU, hW, Category.assoc, hC, ← Category.assoc, hTri,
        SSet.HomotopyCategory.homMk_id]
    have hh : ((actualSliceCanonicalUnitEdge K).map q).map m = (actualSliceCanonicalUnitEdge K).map (q ≫ m) := by
      apply Edge.ext
      rfl
    rw [hh]
    exact hAux hSource ε' hEdge e rfl
  obtain ⟨θ, hθ, _, hD⟩ := exists_diagonalComparison_of_universalArrows m ε ε' hε hStrict d
    ((actualSliceCanonicalUnitEdge K).map q) (hd.trans hUnit.symm)
  exact ⟨θ, hθ, hD⟩


set_option backward.isDefEq.respectTransparency false in
private theorem homMk_comp_of_compatibleFamilyAtPoint
    {T C : SSet.{u}} {f g k : T ⊗ (Δ[1] : SSet.{u}) ⟶ C}
    (h : WeakExponentialLimit.ComposesOver f g k) (v : T _⦋0⦌)
    {x y z : C _⦋0⦌} (e : Edge x y) (b : Edge y z) (a : Edge x z)
    (he : lift (SSet.const v) (𝟙 _) ≫ f = SSet.yonedaEquiv.symm e.edge)
    (hb : lift (SSet.const v) (𝟙 _) ≫ g = SSet.yonedaEquiv.symm b.edge)
    (ha : lift (SSet.const v) (𝟙 _) ≫ k = SSet.yonedaEquiv.symm a.edge) :
    homMk e ≫ homMk b = homMk a := by
  obtain ⟨t, ht₂, ht₀, ht₁⟩ := h
  let t₀ : (Δ[2] : SSet.{u}) ⟶ C := lift (SSet.const v) (𝟙 _) ≫ t
  have hFace (n : Fin 3) : stdSimplex.δ n ≫ t₀ =
      lift (SSet.const v) (𝟙 _) ≫ (T ◁ stdSimplex.δ n) ≫ t := by
    unfold t₀
    rw [← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const,
      ← Category.assoc, lift_whiskerLeft, Category.id_comp]
  apply SSet.HomotopyCategory.homMk_comp_homMk
  refine Edge.CompStruct.mk (SSet.yonedaEquiv t₀) ?_ ?_ ?_
  · rw [← stdSimplex.yonedaEquiv_δ_comp, hFace, ht₂, he, Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, hFace, ht₀, hb, Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, hFace, ht₁, ha, Equiv.apply_symm_apply]

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_actualSliceIdentityGraph_counit
    (K : spaces.{u} _⦋0⦌) :
    let C := spaces.{u}
    let I := (Δ[1] : SSet.{u + 1})
    let A := (Δ[0] : SSet.{u + 1})
    let E := (ihom I).obj C
    let p := targetEval C
    let a := arrowEndpoint C 0
    let P := fixedTargetArrowFiber (SSet.const K : A ⟶ C)
    let i : P ⟶ E := pullback.fst _ _
    let q := overcategoryToFixedTargetArrowFiber (SSet.const K : A ⟶ C)
    let x := q.app (op ⦋0⦌) (overcategoryVertex (Edge.id K))
    ∀ (j : C ⟶ E) (l : I ⟶ (ihom (C ⊗ C)).obj E)
      (hj : j ≫ a = 𝟙 C) (_hJ : j ≫ p = SSet.const (spaces.ofKan onePointSpace.{u}))
      (_hEnd : stdSimplex.δ 0 ≫ l = functionSpaceDiagramPoint (snd C C ≫ j))
      (hl : l ≫ (ihom (C ⊗ C)).map p = SliceClassification.swapFamily (fst C C ≫ j))
      (_hCL : HigherToposTheory.IsCartesianEdge ((ihom (C ⊗ C)).map p) l)
      (t : (Δ[2] : SSet.{u + 1}) ⟶ (ihom E).obj E),
      stdSimplex.δ 0 ≫ t = l ≫ (pre (lift a p)).app E →
      stdSimplex.δ 2 ≫ t ≫ (ihom E).map p = stdSimplex.σ 0 ≫ functionSpaceDiagramPoint a →
      SSet.ι₀ ≫ uncurry (stdSimplex.δ 2 ≫ t) = a ≫ curry (snd I C) →
      (stdSimplex.δ 1 ≫ t) ≫ (ihom E).map a = SliceClassification.swapFamily (𝟙 E) →
      let y := (actualSliceCoefficientFiberFunctor j l hl K 0 ≫
        (pullback.congrHom rfl (actualSliceCoefficientBaseEdge_zero_of_source j hj K)).hom).app _ K
      let m := i ≫ a
      let hx : m.app (op ⦋0⦌) x = K := by
        change (q ≫ m).app (op ⦋0⦌) (overcategoryVertex (Edge.id K)) = K
        rw [overcategoryToFixedTargetArrowFiber_source]
        exact simplicialOvercategoryProjection_overcategoryVertex _
      ∃ (d : Edge x y) (ε : Edge (m.app (op ⦋0⦌) y) K),
        SSet.yonedaEquiv.symm d.edge ≫ i =
          lift (SSet.const K ≫ curry (snd I C)) (𝟙 I) ≫ uncurry (stdSimplex.δ 2 ≫ t) ∧
        SSet.yonedaEquiv.symm ε.edge = lift (SSet.const (K, K)) (𝟙 I) ≫ uncurry l ≫ a ∧
        IsUniversalArrowTo m ε ∧
        homMk (d.map m) ≫ homMk ε = homMk ((Edge.id K).ofEq hx.symm rfl) := by
  intro C I A E p a P i q x j l hj hJ hEnd hl hCL t ht₀ ht hStart hInput y m hm
  let T := cylinderMappingFiber K K
  let r := pullback.fst (lift a p) (SSet.const (K, K) : A ⟶ C ⊗ C)
  let z : A ⟶ E := SSet.const K ≫ curry (snd I C)
  have hza : z ≫ a = SSet.const K := by
    change (SSet.const K ≫ curry (snd I C)) ≫ arrowEndpoint C 0 = _
    rw [Category.assoc, curry_arrowEndpoint, leftCylinderEndpoint, lift_snd, Category.comp_id]
  have hzp : z ≫ p = SSet.const K := by
    change (SSet.const K ≫ curry (snd I C)) ≫ arrowEndpoint C 1 = _
    rw [Category.assoc, curry_arrowEndpoint, leftCylinderEndpoint, lift_snd, Category.comp_id]
  have hz : z ≫ lift a p = SSet.const (K, K) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, SSet.const_comp, hza]; rfl
    · rw [Category.assoc, lift_snd, SSet.const_comp, hzp]; rfl
  let v₀ : A ⟶ T := pullback.lift z (𝟙 A) (by
    change z ≫ lift a p = (𝟙 A) ≫ SSet.const (K, K)
    rw [hz, Category.id_comp])
  let v := SSet.yonedaEquiv v₀
  have hv : (SSet.const v : A ⟶ T) ≫ r = z := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    exact pullback.lift_fst _ _ _
  obtain ⟨x₀, g, hx₀, hg, hT⟩ :=
    exists_actualSliceFixedPair_mappingFiber K K j l hj hl t ht₀ ht hStart hInput
  have hId : x₀ = x := (overcategoryToFixedTargetArrowFiber_identity K x₀ hx₀).symm
  change x₀ = q.app (op ⦋0⦌) (overcategoryVertex (Edge.id K)) at hId
  subst x₀
  obtain ⟨ε, hε, hU⟩ := exists_universalArrow_actualSliceCoefficient K K j l hj hJ hEnd hl hCL
  let δ : I ⟶ P := lift (SSet.const v) (𝟙 I) ≫ cylinderFamilyPrism g
  have hδ₀ : stdSimplex.δ 1 ≫ lift (SSet.const v) (𝟙 I) = (SSet.const v : A ⟶ T) ≫ SSet.ι₀ := by
    rw [comp_lift, Category.comp_id, SSet.comp_const, SSet.ι₀, comp_lift, Category.comp_id,
      SSet.comp_const, stdSimplex.δ_one_eq_const]
  have hδ₁ : stdSimplex.δ 0 ≫ lift (SSet.const v) (𝟙 I) = (SSet.const v : A ⟶ T) ≫ SSet.ι₁ := by
    rw [comp_lift, Category.comp_id, SSet.comp_const, SSet.ι₁, comp_lift, Category.comp_id,
      SSet.comp_const, stdSimplex.δ_zero_eq_const]
  let d : Edge x y := Edge.mk (SSet.yonedaEquiv δ)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, show δ = _ from rfl, ← Category.assoc, hδ₀,
      Category.assoc, cylinderFamilyPrism_zero, SSet.comp_const, SSet.yonedaEquiv_const])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, show δ = _ from rfl, ← Category.assoc, hδ₁,
      Category.assoc, cylinderFamilyPrism_one, SSet.comp_const, SSet.yonedaEquiv_const])
  have hD : SSet.yonedaEquiv.symm d.edge = δ := Equiv.symm_apply_apply _ _
  let e : Edge (m.app (op ⦋0⦌) x) K := (Edge.id K).ofEq hm.symm rfl
  have hP : lift (SSet.const v) (𝟙 I) ≫ cylinderFamilyPrism (𝟙 T) =
      SSet.yonedaEquiv.symm e.edge := by
    have hL : lift (SSet.const v) (𝟙 I) =
        lift (stdSimplex.isTerminalObj₀.from I) (𝟙 I) ≫ ((SSet.const v : A ⟶ T) ▷ I) := by
      rw [lift_whiskerRight, SSet.comp_const]
    have hP' : cylinderFamilyPrism (SSet.const v : A ⟶ T) = snd A I ≫ SSet.const K := by
      rw [cylinderFamilyPrism, cylinderMappingFiberHomEquiv_uncurry]
      change (β_ A I).hom ≫ uncurry ((SSet.const v : A ⟶ T) ≫ r) = _
      rw [hv, show z = SSet.const K ≫ curry (snd I C) from rfl, ← curry_natural_left,
        uncurry_curry, whiskerLeft_snd, braiding_hom_snd_assoc, SSet.comp_const, SSet.comp_const]
    rw [hL, Category.assoc, ← cylinderFamilyPrism_precomp, Category.comp_id, hP',
      lift_snd_assoc, Category.id_comp]
    change (SSet.const K : I ⟶ C) = SSet.yonedaEquiv.symm (Edge.id K).edge
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) K,
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  rw [← hε] at hT
  have hComp : homMk (d.map m) ≫ homMk ε = homMk e := by
    apply homMk_comp_of_compatibleFamilyAtPoint hT v
    · change lift (SSet.const v) (𝟙 I) ≫ cylinderFamilyPrism g ≫ m = _
      rw [← Category.assoc]
      change δ ≫ m = _
      rw [← hD]
      exact SSet.yonedaEquiv_symm_comp d.edge m
    · rw [lift_snd_assoc, Category.id_comp]
    · exact hP
  refine ⟨d, ε, ?_, hε, hU, hComp⟩
  rw [hD, show δ = _ from rfl, Category.assoc, hg, ← Category.assoc, lift_whiskerRight]
  change lift ((SSet.const v : I ⟶ T) ≫ r) (𝟙 I) ≫ _ = _
  have hVI : (SSet.const v : I ⟶ T) ≫ r = SSet.const K ≫ curry (snd I C) := by
    have hConst := congrArg (stdSimplex.isTerminalObj₀.from I ≫ ·) hv
    change stdSimplex.isTerminalObj₀.from I ≫ ((SSet.const v : A ⟶ T) ≫ r) =
      stdSimplex.isTerminalObj₀.from I ≫ (SSet.const K ≫ curry (snd I C)) at hConst
    rw [← Category.assoc, ← Category.assoc, SSet.comp_const, SSet.comp_const] at hConst
    exact hConst
  rw [hVI]

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual graph triangle restricted to the literal identity yields
a diagonal homotopic to the canonical slice unit in the whole strict
coefficient fiber. -/
theorem exists_actualSliceIdentityGraph_comparesCanonicalUnit
    (K : spaces.{u} _⦋0⦌) :
    let C := spaces.{u}
    let I := (Δ[1] : SSet.{u + 1})
    let A := (Δ[0] : SSet.{u + 1})
    let E := (ihom I).obj C
    let p := targetEval C
    let a := arrowEndpoint C 0
    let P := fixedTargetArrowFiber (SSet.const K : A ⟶ C)
    let i : P ⟶ E := pullback.fst _ _
    let q := overcategoryToFixedTargetArrowFiber (SSet.const K : A ⟶ C)
    let x := q.app (op ⦋0⦌) (overcategoryVertex (Edge.id K))
    let y' := q.app (op ⦋0⦌) ((spaceSliceMorphism K).inverseImage.app (op ⦋0⦌) K)
    ∀ (j : C ⟶ E) (l : I ⟶ (ihom (C ⊗ C)).obj E)
      (hj : j ≫ a = 𝟙 C) (_hJ : j ≫ p = SSet.const (spaces.ofKan onePointSpace.{u}))
      (_hEnd : stdSimplex.δ 0 ≫ l = functionSpaceDiagramPoint (snd C C ≫ j))
      (hl : l ≫ (ihom (C ⊗ C)).map p = SliceClassification.swapFamily (fst C C ≫ j))
      (_hCL : HigherToposTheory.IsCartesianEdge ((ihom (C ⊗ C)).map p) l)
      (t : (Δ[2] : SSet.{u + 1}) ⟶ (ihom E).obj E),
      stdSimplex.δ 0 ≫ t = l ≫ (pre (lift a p)).app E →
      stdSimplex.δ 2 ≫ t ≫ (ihom E).map p = stdSimplex.σ 0 ≫ functionSpaceDiagramPoint a →
      SSet.ι₀ ≫ uncurry (stdSimplex.δ 2 ≫ t) = a ≫ curry (snd I C) →
      (stdSimplex.δ 1 ≫ t) ≫ (ihom E).map a = SliceClassification.swapFamily (𝟙 E) →
      let y := (actualSliceCoefficientFiberFunctor j l hl K 0 ≫
        (pullback.congrHom rfl (actualSliceCoefficientBaseEdge_zero_of_source j hj K)).hom).app _ K
      ∃ (d : Edge x y) (θ : Edge y' y),
        SSet.yonedaEquiv.symm d.edge ≫ i =
          lift (SSet.const K ≫ curry (snd I C)) (𝟙 I) ≫ uncurry (stdSimplex.δ 2 ≫ t) ∧
        IsIso (homMk θ) ∧ homMk d = homMk ((actualSliceCanonicalUnitEdge K).map q) ≫ homMk θ ∧
        AreHomotopic (SSet.yonedaEquiv.symm ((actualSliceCanonicalUnitEdge K).map q).edge)
          (SSet.yonedaEquiv.symm d.edge) := by
  intro C I A E p a P i q x y' j l hj hJ hEnd hl hCL t ht₀ ht hStart hInput y
  obtain ⟨d, ε, hD, _, hU, hComp⟩ := exists_actualSliceIdentityGraph_counit K j l hj hJ hEnd hl hCL
    t ht₀ ht hStart hInput
  obtain ⟨θ, hθ, hEq⟩ := exists_actualSliceDiagonalComparison_toCanonicalUnit K ε hU d hComp
  let : P.Quasicategory := (isInfinityTopos_targetEvalFiber isInfinityTopos_spaces K).quasicategory
  have hHom := areHomotopic_of_commSq (f := (actualSliceCanonicalUnitEdge K).map q) (g := d)
    (Iso.refl _) (asIso (homMk θ)) (by rw [Iso.refl_hom, Category.id_comp]; exact hEq.symm)
  exact ⟨d, θ, hD, hθ, hEq, hHom⟩

set_option backward.isDefEq.respectTransparency false in
private theorem uliftLiftConstFirst {P I : SSet.{v}} (x : P _⦋0⦌) :
    let U := SSet.uliftFunctor.{v + 1, v}
    lift (SSet.const (ULift.up x)) (𝟙 (U.obj I)) ≫ (Functor.Monoidal.μIso U P I).hom =
      U.map (lift (SSet.const x) (𝟙 I)) := by
  intro U
  let μ := Functor.Monoidal.μIso U P I
  have h₁ : μ.hom ≫ U.map (fst P I) = fst (U.obj P) (U.obj I) := Functor.Monoidal.μ_fst U P I
  have h₂ : μ.hom ≫ U.map (snd P I) = snd (U.obj P) (U.obj I) := Functor.Monoidal.μ_snd U P I
  have e₁ : μ.inv ≫ fst (U.obj P) (U.obj I) = U.map (fst P I) := by rw [← h₁, Iso.inv_hom_id_assoc]
  have e₂ : μ.inv ≫ snd (U.obj P) (U.obj I) = U.map (snd P I) := by rw [← h₂, Iso.inv_hom_id_assoc]
  apply (cancel_mono μ.inv).1
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, Category.assoc, e₁, ← Functor.map_comp, lift_fst]
    rfl
  · rw [lift_snd, Category.assoc, e₂, ← Functor.map_comp, lift_snd]
    exact (U.map_id I).symm

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_actualSliceMarkedFamilyIdentity
    {Z : MarkedSSetOver sliceClassifierSpaces.{u}}
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (K : spaces.{u} _⦋0⦌) :
    let C := spaces.{u}
    let I := (Δ[1] : SSet.{u + 1})
    let E := (ihom I).obj C
    let p := targetEval C
    let A := (Δ[0] : SSet.{u + 1})
    let P := fixedTargetArrowFiber (SSet.const K : A ⟶ C)
    let i : P ⟶ E := pullback.fst _ _
    let a := arrowEndpoint C 0
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    let B := sliceClassifierSpaces.{u}
    let q := overcategoryToFixedTargetArrowFiber (SSet.const K : A ⟶ C)
    let x := q.app (op ⦋0⦌) (overcategoryVertex (Edge.id K))
    let S := Over.mk (U.map (i ≫ a))
    ∀ (D : SSet.{u + 1}) (H : P ⊗ D ⟶ E) (R : D ⟶ P),
    let G := MarkedSSet.diagramParameter ((MarkedSSet.sharpOver B).obj S) (MarkedSSet.flat.obj (U.obj D))
    ∀ (c : U.obj E ⟶ Z.left.obj) (g : G ⟶ Z),
      c ≫ Z.hom.hom = U.map p →
      g.left.hom = (Functor.Monoidal.μIso U P D).hom ≫ U.map H ≫ c →
      lift (SSet.const x) (𝟙 D) ≫ H = R ≫ i →
      let n := actualSliceMarkedGraphTranspose (U.obj D) S Z g
      let w := n.left.app (op ⦋0⦌) (ULift.up x)
      let s : (Δ[0] : SSet.{u + 2}) ⟶ B :=
        SSet.const ((MarkedSSet.coefficientProjection (U.obj D) Z).app (op ⦋0⦌) w)
      ∃ (b : s = SSet.const (ULift.up K)) (e : U.obj P ⟶ pullback Z.hom.hom (SSet.const (ULift.up K))),
        e ≫ pullback.fst _ _ = U.map i ≫ c ∧
        coefficientVertexFunctor hZ w ≫ (pullback.congrHom rfl b).hom = U.map R ≫ e := by
  intro C I E p A P i a U B q x S D H R G c g hc hg hD n w s
  let b : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const (ULift.up K)
  let k := Z.hom.hom
  have hP : i ≫ p = SSet.const K := by
    change pullback.fst p (SSet.const K) ≫ p = _
    rw [pullback.condition, SSet.comp_const]
  have hx : (i ≫ a).app (op ⦋0⦌) x = K := by
    change (q ≫ i ≫ a).app (op ⦋0⦌) (overcategoryVertex (Edge.id K)) = K
    rw [overcategoryToFixedTargetArrowFiber_source]
    exact simplicialOvercategoryProjection_overcategoryVertex _
  have hB : s = b := by
    apply congrArg SSet.const
    have hN := congrArg (fun f : U.obj P ⟶ B ↦ f.app (op ⦋0⦌) (ULift.up x)) (Over.w n)
    change ((MarkedSSet.coefficientProjection (U.obj D) Z).app (op ⦋0⦌) w) =
      (U.map (i ≫ a)).app (op ⦋0⦌) (ULift.up x) at hN
    exact hN.trans (congrArg ULift.up hx)
  have hOver : (U.map i ≫ c) ≫ k = stdSimplex.isTerminalObj₀.from _ ≫ b := by
    rw [Category.assoc, hc, ← Functor.map_comp, hP, SSet.comp_const]
    rfl
  let e : U.obj P ⟶ pullback k b := pullback.lift (U.map i ≫ c) (stdSimplex.isTerminalObj₀.from _) hOver
  have he : e ≫ pullback.fst k b = U.map i ≫ c := pullback.lift_fst _ _ _
  let e₀ := pullback.congrHom (rfl : k = k) hB
  have hEval : ((MarkedSSet.coefficientOverHomEquiv (U.obj D) S Z).symm n).left.hom = g.left.hom :=
    congrArg (fun z ↦ z.left.hom) ((MarkedSSet.coefficientOverHomEquiv (U.obj D) S Z).symm_apply_apply g)
  have hF : (coefficientVertexFunctor hZ w ≫ e₀.hom) ≫ pullback.fst k b =
      U.map R ≫ (U.map i ≫ c) := by
    rw [Category.assoc, pullback.congrHom_hom, pullback.lift_fst]
    have hFst := coefficientVertexFunctor_fst_eq_family_slice hZ (U.map (i ≫ a)) n (ULift.up x)
    change coefficientVertexFunctor hZ w ≫ pullback.fst k s = _
    rw [hFst, hEval, hg, ← Category.assoc, uliftLiftConstFirst, ← Category.assoc,
      ← Functor.map_comp, hD, Functor.map_comp, Category.assoc]
  refine ⟨hB, e, he, ?_⟩
  apply pullback.hom_ext
  · rw [hF, Category.assoc, he]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the same certified chart, evaluation of the actual marked graph at
the literal identity compares to the canonical slice unit in the strict
coefficient fiber. The fiber is identified over its literal space point. -/
theorem exists_actualSliceMarkedGraphIdentity_compatibleWithCanonicalUnit
    {Z : MarkedSSetOver sliceClassifierSpaces.{u}}
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (K : spaces.{u} _⦋0⦌) :
    let C := spaces.{u}
    let I := (Δ[1] : SSet.{u + 1})
    let E := (ihom I).obj C
    let p := targetEval C
    let A := (Δ[0] : SSet.{u + 1})
    let P := fixedTargetArrowFiber (SSet.const K : A ⟶ C)
    let i : P ⟶ E := pullback.fst _ _
    let a := arrowEndpoint C 0
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    let B := sliceClassifierSpaces.{u}
    let q := overcategoryToFixedTargetArrowFiber (SSet.const K : A ⟶ C)
    let x := q.app (op ⦋0⦌) (overcategoryVertex (Edge.id K))
    let S := Over.mk (U.map (i ≫ a))
    let G := MarkedSSet.diagramParameter ((MarkedSSet.sharpOver B).obj S) (MarkedSSet.flat.obj (U.obj I))
    ∀ (t : I ⟶ (ihom E).obj E) (c : U.obj E ⟶ Z.left.obj) (g : G ⟶ Z),
      c ≫ Z.hom.hom = U.map p →
      g.left.hom = (Functor.Monoidal.μIso U P I).hom ≫ U.map ((i ▷ I) ≫ uncurry t) ≫ c →
      ∀ (_hd : (SSet.const x : A ⟶ P) ≫ i = SSet.const K ≫ curry (snd I C))
        {y : P _⦋0⦌} (d : Edge x y),
        SSet.yonedaEquiv.symm d.edge ≫ i =
          lift (SSet.const K ≫ curry (snd I C)) (𝟙 I) ≫ uncurry t →
        AreHomotopic (SSet.yonedaEquiv.symm ((actualSliceCanonicalUnitEdge K).map q).edge)
          (SSet.yonedaEquiv.symm d.edge) →
        let n := actualSliceMarkedGraphTranspose (U.obj I) S Z g
        let w := n.left.app (op ⦋0⦌) (ULift.up x)
        let s : (Δ[0] : SSet.{u + 2}) ⟶ B :=
          SSet.const ((MarkedSSet.coefficientProjection (U.obj I) Z).app (op ⦋0⦌) w)
        ∃ (b : s = SSet.const (ULift.up K)) (e : U.obj P ⟶ pullback Z.hom.hom (SSet.const (ULift.up K))),
          e ≫ pullback.fst _ _ = U.map i ≫ c ∧
          AreHomotopic (coefficientVertexFunctor hZ w ≫ (pullback.congrHom rfl b).hom)
            (U.map (SSet.yonedaEquiv.symm ((actualSliceCanonicalUnitEdge K).map q).edge) ≫ e) := by
  intro C I E p A P i a U B q x S G t c g hc hg hd y d hD hHom n w s
  have hId : lift (SSet.const x) (𝟙 I) ≫ (i ▷ I) ≫ uncurry t = SSet.yonedaEquiv.symm d.edge ≫ i := by
    have hdI : (SSet.const x : I ⟶ P) ≫ i = SSet.const K ≫ curry (snd I C) := by
      have h := congrArg (stdSimplex.isTerminalObj₀.from I ≫ ·) hd
      change stdSimplex.isTerminalObj₀.from I ≫ ((SSet.const x : A ⟶ P) ≫ i) =
        stdSimplex.isTerminalObj₀.from I ≫ ((SSet.const K : A ⟶ C) ≫ curry (snd I C)) at h
      rw [← Category.assoc, ← Category.assoc, SSet.comp_const, SSet.comp_const] at h
      exact h
    rw [← Category.assoc, lift_whiskerRight, hdI, hD]
  obtain ⟨hB, e, he, hEq⟩ := exists_actualSliceMarkedFamilyIdentity hZ K I
    ((i ▷ I) ≫ uncurry t) (SSet.yonedaEquiv.symm d.edge) c g hc hg hId
  let k := Z.hom.hom
  let b : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const (ULift.up K)
  let : P.Quasicategory := (isInfinityTopos_targetEvalFiber isInfinityTopos_spaces K).quasicategory
  have hCart := ((MarkedSSet.rlp_markedAnodyne_toSharp_iff _ _).1 hZ).1
  let : InnerFibration k := hCart.innerFibration
  let : (pullback k b).Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  refine ⟨hB, e, he, ?_⟩
  rw [hEq]
  exact ((areHomotopic_uliftFunctor_map hHom).comp_right e).symm

end
end HigherToposTheory.ToposShape
