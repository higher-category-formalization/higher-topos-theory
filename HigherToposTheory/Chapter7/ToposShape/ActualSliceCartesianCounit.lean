module

public import HigherToposTheory.Chapter7.ToposShape.ActualSliceFixedFiberGraph
import HigherToposTheory.Chapter6.SliceCounitSquares
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.SliceProjectionAdjoint
import HigherToposTheory.Chapter6.ClassifyingObjectCharacterization.Core
public import HigherToposTheory.Chapter6.UniversalArrows
import HigherToposTheory.Chapter5.AccessiblePresheafLocalization
import HigherToposTheory.Chapter4.WeakExponentialLimit.CylinderPostcomposition

/-!
# The actual Cartesian counit of a strict slice

The source projection of a prescribed Cartesian lift over an arrow to a
final object is universal on the strict fiber of target evaluation.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u
namespace HigherToposTheory.ToposShape

noncomputable section

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem isUniversalArrowTo_of_surjectiveFullSourceComparison
    {A B C : SSet.{u}} [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    (q : A ⟶ B) (f : B ⟶ C)
    (hq : categoricalEquivalences q) (hs : Function.Surjective (q.app (op ⦋0⦌)))
    {a : A _⦋0⦌} {k : C _⦋0⦌} (e : C.Edge (f.app (op ⦋0⦌) (q.app (op ⦋0⦌) a)) k)
    (he : IsUniversalArrowTo (q ≫ f) e) : IsUniversalArrowTo f e := by
  intro b
  obtain ⟨z, rfl⟩ := hs b
  have h₀ := ((LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse q).1 hq).2 z a
  have h₁ := he z
  let : (LeanFormalizations.Quasicategories.rightMappingSpace z a).KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace (q.app (op ⦋0⦌) z) (q.app (op ⦋0⦌) a)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace (f.app (op ⦋0⦌) (q.app (op ⦋0⦌) z)) k).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace ((q ≫ f).app (op ⦋0⦌) z) k).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let qz : B _⦋0⦌ := q.app (op ⦋0⦌) z
  let qMap := LeanFormalizations.Quasicategories.rightMappingSpaceMap q z a
  let : IsIso (toKanHomotopyCategory.map qMap) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 h₀
  have hcomp : qMap ≫ universalArrowComparison f e qz =
      universalArrowComparison (q ≫ f) e z := by
    rw [universalArrowComparison, universalArrowComparison, rightMappingSpaceMap_comp,
      Category.assoc]
    rfl
  have i₁ : IsIso (toKanHomotopyCategory.map (universalArrowComparison (q ≫ f) e z)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 h₁
  rw [← hcomp, Functor.map_comp] at i₁
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    (IsIso.of_isIso_comp_left (toKanHomotopyCategory.map qMap) _)

open SSet.HomotopyCategory (homMk homMk_comp_homMk)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_cartesianUniversalProjection_toFinal
    {C : SSet.{u}} [C.Quasicategory]
    (hp : HigherToposTheory.IsCartesianFibration (arrowEndpoint C 1))
    (K : C _⦋0⦌) {P : C _⦋0⦌} (hP : IsFinal C P)
    (ut : Edge K P)
    (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
    (hv : (arrowEndpoint C 1).app (op ⦋0⦌) v = P) :
    let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const K
    let F := fixedTargetArrowFiber p
    let i : F ⟶ (ihom (Δ[1] : SSet.{u})).obj C := pullback.fst _ _
    let m := i ≫ arrowEndpoint C 0
    ∃ (y : F _⦋0⦌) (c : Edge (i.app (op ⦋0⦌) y) v),
      HigherToposTheory.IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm c.edge) ∧
      SSet.yonedaEquiv.symm (c.map (arrowEndpoint C 1)).edge = SSet.yonedaEquiv.symm ut.edge ∧
      IsUniversalArrowTo m (c.map (arrowEndpoint C 0)) := by
  intro p F i m
  let L := (arrowEndpoint C 0).app (op ⦋0⦌) v
  let J := simplicialOvercategory p
  let Pj := simplicialOvercategoryProjection p
  let q := overcategoryToFixedTargetArrowFiber p
  let : J.Quasicategory := quasicategory_simplicialOvercategory p
  let : InnerFibration (pullback.snd (arrowEndpoint C 1) p) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hp).innerFibration
  let : F.Quasicategory := quasicategory_of_innerFibration (pullback.snd (arrowEndpoint C 1) p)
  obtain ⟨r, hr, -⟩ := exists_rightAdjoint_simplicialOvercategoryProjection hp ⟨P, hP⟩ K
  obtain ⟨ε, hε⟩ := hr.exists_isUniversalArrowTo
  have hBij (z : J _⦋0⦌) (x : C _⦋0⦌) :
      Function.Bijective fun f : HomotopyCategory.mk z ⟶ HomotopyCategory.mk (r.app (op ⦋0⦌) x) ↦
        (mapHomotopyCategory Pj).map f ≫ homMk (SliceClassification.homEdge ε x) := by
    constructor
    · intro f g h
      obtain ⟨f, rfl⟩ := exists_edge_of_homotopyCategory_hom f
      obtain ⟨g, rfl⟩ := exists_edge_of_homotopyCategory_hom g
      exact (hε x).homMk_eq h
    · intro f
      obtain ⟨f, rfl⟩ := exists_edge_of_homotopyCategory_hom f
      obtain ⟨a, ha⟩ := (hε x).exists_edge f
      exact ⟨homMk a, ha⟩
  let xt : Edge L P := (arrowVertexEdge v).ofEq rfl hv
  obtain ⟨sq, hsq, hSides⟩ := SliceClassification.isPullbackSquare_counit K ε hp hBij hP L ut xt
  obtain ⟨v₀, v₁, c, hC, hLeft, hTop, hBottom, hRight⟩ :=
    exists_edge_of_square hSides.left hSides.top hSides.bottom hSides.right
  let y := q.app (op ⦋0⦌) (r.app (op ⦋0⦌) L)
  have hy : v₀ = i.app (op ⦋0⦌) y := by
    apply (arrowVertexEquiv C).injective
    apply SSet.yonedaEquiv.injective
    rw [← arrowVertexEdge_edge_eq, ← arrowVertexEdge_edge_eq, ← hLeft,
      ← arrowVertexEdge_overcategoryArrow]
    rfl
  have hv₁ : v₁ = v := by
    apply (arrowVertexEquiv C).injective
    apply SSet.yonedaEquiv.injective
    rw [← arrowVertexEdge_edge_eq, ← arrowVertexEdge_edge_eq, ← hRight]
    rfl
  subst v₀ v₁
  refine ⟨y, c, ?_, ?_, ?_⟩
  · rw [hC, isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]
    exact hsq
  · exact congrArg SSet.yonedaEquiv.symm hBottom.symm
  · have hq := categoricalEquivalences_overcategoryToFixedTargetArrowFiber p
    have hSurj : Function.Surjective (q.app (op ⦋0⦌)) := by
      change Function.Surjective ((overcategoryToFixedTargetArrowFiber (SSet.const K)).app (op ⦋0⦌))
      rw [← SSet.yonedaEquiv_symm_zero]
      exact overcategoryToFixedTargetArrowFiber_surjective_vertices K
    have hqm : q ≫ m = Pj := overcategoryToFixedTargetArrowFiber_source p
    let w := r.app (op ⦋0⦌) L
    have move {h : J ⟶ C} (η : q ≫ m = h)
        (e : Edge (h.app (op ⦋0⦌) w) L)
        (hh : e.edge = (c.map (arrowEndpoint C 0)).edge)
        (he : IsUniversalArrowTo h e) :
        IsUniversalArrowTo (q ≫ m) (c.map (arrowEndpoint C 0)) := by
      subst h
      have key : e = c.map (arrowEndpoint C 0) := Edge.ext hh
      exact key ▸ he
    exact isUniversalArrowTo_of_surjectiveFullSourceComparison q m hq hSurj _
      (move hqm (SliceClassification.homEdge ε L) hTop (hε L))

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
/-- Source projection sends the given Cartesian lift over a map to a final
vertex to a universal arrow from the literal strict slice. -/
theorem isUniversalArrowTo_strictSource_of_cartesian_toFinal
    {C : SSet.{u}} [C.Quasicategory]
    (hp : HigherToposTheory.IsCartesianFibration (arrowEndpoint C 1))
    (K : C _⦋0⦌) :
    let I := (Δ[1] : SSet.{u})
    let E := (ihom I).obj C
    let d := (SSet.const K : (Δ[0] : SSet.{u}) ⟶ C)
    let p := arrowEndpoint C 1
    let F := fixedTargetArrowFiber d
    let i : F ⟶ E := pullback.fst _ _
    ∀ {y : F _⦋0⦌} {v : E _⦋0⦌} (γ : Edge (i.app (op ⦋0⦌) y) v),
      IsFinal C (p.app (op ⦋0⦌) v) →
      HigherToposTheory.IsCartesianEdge p (SSet.yonedaEquiv.symm γ.edge) →
      IsUniversalArrowTo (i ≫ arrowEndpoint C 0) (γ.map (arrowEndpoint C 0)) := by
  intro I E d p F i y v γ hP hγ
  let A := (Δ[0] : SSet.{u})
  let n : F ⟶ A := pullback.snd p d
  have hy : p.app (op ⦋0⦌) (i.app (op ⦋0⦌) y) = K := by
    have h : (i ≫ p).app (op ⦋0⦌) y = (n ≫ d).app (op ⦋0⦌) y :=
      ConcreteCategory.congr_hom (congr_app (pullback.condition (f := p) (g := d)) _) y
    refine h.trans ?_
    change C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op K = K
    have hId : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := SimplexCategory.Hom.ext_zero_left _ _ rfl
    rw [hId, op_id, C.map_id]
    rfl
  let ut := (γ.map p).ofEq hy rfl
  obtain ⟨y₀, c, hc, hcbase, hcounit⟩ := exists_cartesianUniversalProjection_toFinal hp K hP ut v rfl
  let q : I ⟶ E := SSet.yonedaEquiv.symm γ.edge
  let c₀ : I ⟶ E := SSet.yonedaEquiv.symm c.edge
  have hbase : c₀ ≫ p = q ≫ p := by
    change SSet.yonedaEquiv.symm c.edge ≫ p = SSet.yonedaEquiv.symm γ.edge ≫ p
    have hu : ut.edge = (γ.map p).edge := rfl
    exact (SSet.yonedaEquiv_symm_comp c.edge p).trans
      (hcbase.trans ((congrArg SSet.yonedaEquiv.symm hu).trans
        (SSet.yonedaEquiv_symm_comp γ.edge p).symm))
  obtain ⟨T, hLast, hLong, hπ⟩ := exists_triangle_of_isCartesianEdge p hc
    (c.δ_zero_yonedaEquiv_symm.trans γ.δ_zero_yonedaEquiv_symm.symm) hbase
  let b : I ⟶ E := stdSimplex.δ (2 : Fin 3) ≫ T
  have hB : b ≫ p = SSet.const K := by
    rw [show b = stdSimplex.δ (2 : Fin 3) ≫ T from rfl, Category.assoc, hπ, ← Category.assoc,
      stdSimplex_δ_two_comp_σ_zero, Category.assoc]
    rw [← Category.assoc (stdSimplex.δ (1 : Fin 2)), γ.δ_one_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero, SSet.const_comp, hy, SSet.comp_const]
  let f : I ⟶ F := pullback.lift b (stdSimplex.isTerminalObj₀.from _) (by rw [hB, SSet.comp_const])
  have hf : f ≫ i = b := pullback.lift_fst _ _ _
  have hSource : stdSimplex.δ (1 : Fin 2) ≫ f = SSet.const y := by
    apply pullback.hom_ext
    · have heq : stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
          stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by decide
      rw [Category.assoc, hf, show b = stdSimplex.δ (2 : Fin 3) ≫ T from rfl,
        ← Category.assoc, heq, Category.assoc, hLong, γ.δ_one_yonedaEquiv_symm, SSet.const_comp, SSet.yonedaEquiv_symm_zero]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hTarget : stdSimplex.δ (0 : Fin 2) ≫ f = SSet.const y₀ := by
    apply pullback.hom_ext
    · have heq : stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
          stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by decide
      rw [Category.assoc, hf, show b = stdSimplex.δ (2 : Fin 3) ≫ T from rfl,
        ← Category.assoc, heq, Category.assoc, hLast, c.δ_one_yonedaEquiv_symm, SSet.const_comp, SSet.yonedaEquiv_symm_zero]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let k : Edge y y₀ := Edge.mk (SSet.yonedaEquiv f)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hSource, SSet.yonedaEquiv_const])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hTarget, SSet.yonedaEquiv_const])
  have hk : SSet.yonedaEquiv.symm k.edge = f := Equiv.symm_apply_apply _ _
  let : InnerFibration n := (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hp).innerFibration
  let : F.Quasicategory := quasicategory_of_innerFibration n
  have hBcart := (hp.isCartesianEdge_first_iff_long T (hLast.symm ▸ hc)).2 (hLong.symm ▸ hγ)
  have hKcart : HigherToposTheory.IsCartesianEdge n (SSet.yonedaEquiv.symm k.edge) := by
    rw [hk]
    exact (hp.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p d) f).2 (hf.symm ▸ hBcart)
  have hIso := (isCartesianEdge_iff_isIso_homMk_of_isTerminal n stdSimplex.isTerminalObj₀ k).1 hKcart
  let a := arrowEndpoint C 0
  let m := i ≫ a
  have hComp : Edge.CompStruct (k.map m) (c.map a) (γ.map a) := by
    refine Edge.CompStruct.mk (SSet.yonedaEquiv (T ≫ a)) ?_ ?_ ?_
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      change SSet.yonedaEquiv (b ≫ a) = (k.map m).edge
      have hk' : SSet.yonedaEquiv.symm (k.map m).edge = b ≫ a := by
        change SSet.yonedaEquiv.symm (m.app (op ⦋1⦌) k.edge) = b ≫ a
        rw [← (SSet.yonedaEquiv_symm_comp k.edge m), hk, show m = i ≫ a from rfl, ← Category.assoc f, hf]
      rw [← hk', Equiv.apply_symm_apply]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hLast, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]
      rfl
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hLong, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]
      rfl
  exact (hcounit.iff_isIso (homMk_comp_homMk hComp)).2 hIso

end
end HigherToposTheory.ToposShape
