module

public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Hypercover
public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.NestedAdjunction
public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.UnitNormalization
import all HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Induction
import all HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Hypercover
import all HigherToposTheory.Chapter6.SimplicialCoskeleton
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.LowerDegree

/-!
# The predecessor coskeleton is a hypercover

For an original hypercover `U`, the coskeleton `cosk_n U` is again a hypercover for the
same chosen matching adjunctions (HTT 6.5.3.9: `V• = cosk_{n-1} U•` is a hypercovering).
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet LeanFormalizations.Quasicategories
open HigherToposTheory HigherToposTheory.SimplicialCoskeleton
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem effectiveEpimorphism_of_edge_eq {X : SSet.{u}} [X.Quasicategory]
    {a b a' b' : X _⦋0⦌} (f : X.Edge a b) (g : X.Edge a' b') (h : f.edge = g.edge)
    (hEffective : IsEffectiveEpimorphism f) : IsEffectiveEpimorphism g := by
  have ha : a = a' := by rw [← f.src_eq, ← g.src_eq, h]
  have hb : b = b' := by rw [← f.tgt_eq, ← g.tgt_eq, h]
  subst a' b'
  have he : f = g := by cases f; cases g; cases h; rfl
  exact he ▸ hEffective

private theorem effectiveEpimorphism_of_equivalence_square {X : SSet.{u}} [X.Quasicategory]
    {a b a' b' : X _⦋0⦌} {f : X.Edge a b} {g : X.Edge a' b'}
    (u : X.Edge a a') (v : X.Edge b b')
    (h : HomotopyCategory.homMk f ≫ HomotopyCategory.homMk v =
      HomotopyCategory.homMk u ≫ HomotopyCategory.homMk g)
    (hu : IsIso (HomotopyCategory.homMk u)) (hv : IsIso (HomotopyCategory.homMk v))
    (hf : IsEffectiveEpimorphism f) : IsEffectiveEpimorphism g := by
  obtain ⟨c, hc⟩ := exists_edge_of_homotopyCategory_hom
    (HomotopyCategory.homMk u ≫ HomotopyCategory.homMk g)
  exact (effectiveEpimorphism_iff_of_precomp_equivalence u hc.symm hu).1
    ((effectiveEpimorphism_iff_of_unitNormalization v (h.trans hc.symm) hv).1 hf)

private theorem matchingCutoff_le_of_le {m n : ℕ} (h : m ≤ n) :
    matchingCutoff m ≤ (n : WithBot ℕ) := by
  cases m with
  | zero => exact bot_le
  | succ k =>
    change (k : WithBot ℕ) ≤ (n : WithBot ℕ)
    exact WithBot.coe_le_coe.mpr (Nat.le_of_succ_le h)

private theorem degreeAtMost_mono {k l : WithBot ℕ} (h : k ≤ l) :
    diagramDegreeAtMost.{u} k ≤ diagramDegreeAtMost l :=
  fun _ q ↦ q.trans h

/-- Postcomposing an edge with a map preserves invertibility in the homotopy category. -/
private theorem isIso_homMk_map {A B : SSet.{u}} {a b : A _⦋0⦌} (e : A.Edge a b) (r : A ⟶ B)
    (h : IsIso (HomotopyCategory.homMk e)) : IsIso (HomotopyCategory.homMk (e.map r)) := by
  rw [← mapHomotopyCategory_map_homMk]
  infer_instance

/-- Invertibility of `e.map r` gives invertibility of `e.map (r ≫ s)`. -/
private theorem isIso_homMk_map_comp {A B C : SSet.{u}} {a b : A _⦋0⦌} (e : A.Edge a b)
    (r : A ⟶ B) (s : B ⟶ C) (h : IsIso (HomotopyCategory.homMk (e.map r))) :
    IsIso (HomotopyCategory.homMk (e.map (r ≫ s))) :=
  isIso_homMk_map (e.map r) s h

/-- The square argument of HTT 6.5.3.9, stated for an abstract unit transformation so that
no concrete vertices have to be compared definitionally. -/
private theorem effectiveEpimorphism_unit_transport {H T X : SSet.{u}} [H.Quasicategory]
    [T.Quasicategory] [X.Quasicategory] {p : H ⟶ T} {g : T ⟶ H}
    (η : AdjunctionUnitTransformation p g) (hη : η.IsUnit) (E : H ⟶ X)
    {a b : H _⦋0⦌} (f : H.Edge a b)
    (hE : IsIso (HomotopyCategory.homMk (f.map E)))
    (hp : IsIso (HomotopyCategory.homMk (f.map p)))
    (h₀ : IsEffectiveEpimorphism ((η.component a).map E)) :
    IsEffectiveEpimorphism ((η.component b).map E) := by
  have hv : IsIso (HomotopyCategory.homMk (((f.map p).map g).map E)) :=
    isIso_homMk_map _ E (isIso_homMk_map _ g hp)
  let adj := ordinaryAdjunction η hη
  have h := adj.unit.naturality (HomotopyCategory.homMk f)
  change HomotopyCategory.homMk f ≫ adj.unit.app (HomotopyCategory.mk b) =
    adj.unit.app (HomotopyCategory.mk a) ≫
      HomotopyCategory.homMk ((f.map p).map g) at h
  dsimp only [adj] at h
  rw [ordinaryAdjunction_unit_app, ordinaryAdjunction_unit_app] at h
  have hSquare : HomotopyCategory.homMk ((η.component a).map E) ≫
      HomotopyCategory.homMk (((f.map p).map g).map E) =
      HomotopyCategory.homMk (f.map E) ≫ HomotopyCategory.homMk ((η.component b).map E) := by
    change (mapHomotopyCategory E).map (HomotopyCategory.homMk (η.component a)) ≫
      (mapHomotopyCategory E).map (HomotopyCategory.homMk ((f.map p).map g)) =
      (mapHomotopyCategory E).map (HomotopyCategory.homMk f) ≫
        (mapHomotopyCategory E).map (HomotopyCategory.homMk (η.component b))
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, h]
  exact effectiveEpimorphism_of_equivalence_square _ _ hSquare hE hv h₀

/-- The predecessor coskeleton of the original hypercover is again an
original hypercover with the same chosen adjunctions. -/
theorem predecessor_isHypercover {X : SSet.{u}} [X.Quasicategory] (hX : AdmitsCountableLimits X)
    (R : ∀ k, MatchingAdjunction k X) (n : ℕ) (U : SimplicialObjectIn X)
    (hCover : IsHypercover R U) : IsHypercover R ((R (n : ℕ)).cosk U) := by
  intro m
  by_cases hm : m ≤ n
  · let N := R (n : ℕ)
    let C := R (matchingCutoff m)
    let J := (simplexCategoryNerve.{u}).op
    let ux := functionSpaceVertexEquiv J X U
    let f := N.unitAt U
    let x := simplexDegreeVertex.{u} m
    let E := evalAtVertex x X
    let r := restriction (n : ℕ) X
    let : ((ihom J).obj X).Quasicategory := functorSimplicialSet_quasicategory J X
    let : ((ihom (truncatedIndex (matchingCutoff m))).obj X).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
    have hfe : (N.unit.component ux).edge = f.edge := rfl
    let j := inclusion (n : ℕ)
    let y : (truncatedIndex (n : ℕ)) _⦋0⦌ := ⟨x, (mem_fullSubcategory_obj_zero _ _).2 (by
      rw [diagramDegreeAtMost, oppositeObjectProperty_mk]
      change (↑m : WithBot ℕ) ≤ (n : ℕ)
      exact WithBot.coe_le_coe.mpr hm)⟩
    have hE : IsIso (HomotopyCategory.homMk (f.map E)) := by
      have hz := FiniteMatchingComparison.isIso_unitComponent_at_retainedDegree j
        N.right.restriction_eq N.unit N.isUnit ux y
      exact isIso_homMk_of_edge_eq
        ((N.unit.component ux).map (evalAtVertex (j.app (op ⦋0⦌) y) X)) (f.map E) rfl hz
    have hr : IsIso (HomotopyCategory.homMk (f.map r)) := by
      have hz := FiniteMatchingComparison.isIso_restrictionUnitComponent
        N.right.restriction_eq N.unit N.isUnit ux
      exact isIso_homMk_of_edge_eq ((N.unit.component ux).map r) (f.map r)
        ((Edge.map_edge _ _).trans ((congrArg (r.app (op ⦋1⦌)) hfe).trans
          (Edge.map_edge _ _).symm)) hz
    let k := Subcomplex.homOfLE (show fullSubcategory J (diagramDegreeAtMost (matchingCutoff m)) ≤
        fullSubcategory J (diagramDegreeAtMost (n : ℕ)) from fun d s hs v ↦
      degreeAtMost_mono (matchingCutoff_le_of_le hm) _ (hs v))
    have hp : restriction (n : ℕ) X ≫ (pre k).app X = restriction (matchingCutoff m) X := by
      rw [← NatTrans.comp_app, ← pre_map, Subcomplex.homOfLE_ι]
    have hfp : IsIso (HomotopyCategory.homMk (f.map (restriction (matchingCutoff m) X))) := by
      have h' := isIso_homMk_map_comp f r ((pre k).app X) hr
      rwa [hp] at h'
    have hEdge (D : SimplicialObjectIn X) :
        ((C.unit.component (functionSpaceVertexEquiv J X D)).map E).edge =
          (matchingMap R D m).edge := by
      change E.app (op ⦋1⦌) (C.unitAt D).edge =
        (diagramEvaluation (SSet.const x) X).app (op ⦋1⦌) (C.unitAt D).edge
      rw [diagramEvaluation_const_eq_evalAtVertex]
    have h₀ := effectiveEpimorphism_of_edge_eq _ _ (hEdge U).symm (hCover m)
    have h₁ := effectiveEpimorphism_unit_transport C.unit C.isUnit E f hE hfp h₀
    exact effectiveEpimorphism_of_edge_eq _ _ (hEdge (N.cosk U)) h₁
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact isEffectiveEpimorphism_matchingMap_cosk_high hX R U (by omega)

end

end HigherToposTheory.CoskeletalHypercoverEffectivity
