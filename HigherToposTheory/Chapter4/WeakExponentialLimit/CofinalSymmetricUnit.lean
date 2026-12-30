module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.GeneralCoherentMateAssembly
public import HigherToposTheory.Chapter4.FunctorialCofinalPoset
import all HigherToposTheory.Chapter4.WeakExponentialLimit.GeneralCoherentMateAssembly
import all HigherToposTheory.Chapter4.WeakExponentialLimit.SymmetricExponentialAdjunction
import all HigherToposTheory.Chapter4.WeakExponentialLimit.CoherentMate
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter5.FilteredContractible
import all HigherToposTheory.Chapter5.AdjunctionNaturalEquivalence
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# Descent of the symmetric unit end

Use the functorial cofinal poset of the actual twisted arrow simplicial set.
Both product transpositions use the given paired family. The homotopies in
inversion and descent are over the endpoint labels, so the two transposition
triangles survive at every vertex, in particular at each original identity.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.AdjointFunctorCategories
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The functorial chart covers every vertex, not just its equivalence class. -/
theorem cofinalPosetToSSet_surjective_zero (K : SSet.{u}) :
    Function.Surjective ((cofinalPosetToSSet K).app (op ⦋0⦌)) := by
  let D : SSet.{u} := Δ[0]
  let q := cofinalPosetToSSet D
  let : D.Quasicategory := inferInstanceAs (Δ[0] : SSet.{u}).Quasicategory
  obtain ⟨w⟩ := HigherToposTheory.IsWeaklyContractible.nonempty
    ((isCofinal_iff_isWeaklyContractible_pullback q).1
      (isCofinal_cofinalPosetToSSet D) (stdSimplex.obj₀Equiv.symm 0))
  let v := (pullback.fst q _).app (op ⦋0⦌) w
  intro a
  let f : D ⟶ K := SSet.const a
  refine ⟨(cofinalPosetNerveFunctor.map f).app (op ⦋0⦌) v, ?_⟩
  change (cofinalPosetNerveFunctor.map f ≫ cofinalPosetToSSet K).app (op ⦋0⦌) v = _
  rw [cofinalPosetToSSet_naturality, show q ≫ f = SSet.const a from SSet.comp_const _ _]
  rw [SSet.const_app, show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ by decide, op_id, K.map_id]
  rfl

variable {C B : SSet.{u}} [C.Quasicategory] {mul : C ⊗ C ⟶ C}
  {F : ProductAdjointFamily mul} {x : C _⦋0⦌} {Z Y : B ⟶ C}

private theorem transposes_congr {y z : C _⦋0⦌} {e : C _⦋1⦌}
    {f g : C.Edge z ((rightAt (F.paired ≫ rightEndpoint C C)
      (SSet.yonedaEquiv.symm y)).app (op ⦋0⦌) x)}
    (h : HomotopyCategory.homMk f = HomotopyCategory.homMk g)
    (hf : F.Transposes x y z e f.edge) : F.Transposes x y z e g.edge := by
  obtain ⟨η, hη, hu, a, b, ha, hb, ⟨c⟩⟩ := hf
  have he : b = f := SSet.Edge.ext hb
  subst b
  exact ⟨η, hη, hu, a, g, ha, rfl, ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    ((HomotopyCategory.homMk_comp_homMk c).trans h)⟩

private theorem transposes_cylinder_iff {s t : B ⟶ twistedArrow C}
    (H : B ⊗ Δ[1] ⟶ twistedArrow C) (h₀ : SSet.ι₀ ≫ H = s) (h₁ : SSet.ι₁ ≫ H = t)
    (hp : H ≫ twistedArrowProjection C = fst _ _ ≫
      prod.lift Z (Y ≫ oppositeExponential (F.exponential x)))
    (b : B _⦋0⦌) (e : C _⦋1⦌) :
    F.Transposes x (Y.app (op ⦋0⦌) b) (Z.app (op ⦋0⦌) b) e (s.app (op ⦋0⦌) b) ↔
    F.Transposes x (Y.app (op ⦋0⦌) b) (Z.app (op ⦋0⦌) b) e (t.app (op ⦋0⦌) b) := by
  let y := Y.app (op ⦋0⦌) b
  let z := Z.app (op ⦋0⦌) b
  let w := (rightAt (F.paired ≫ rightEndpoint C C) (SSet.yonedaEquiv.symm y)).app (op ⦋0⦌) x
  let k : Δ[0] ⟶ B := SSet.const b
  let J := (k ▷ Δ[1]) ≫ H
  have hS : J ≫ twistedArrowSource C = SSet.const z := by
    dsimp only [J]
    rw [← twistedArrowProjection_fst, Category.assoc, ← Category.assoc H, hp,
      Category.assoc, prod.lift_fst, whiskerRight_fst_assoc,
      SSet.const_comp, SSet.comp_const]
  have ht : (Y ≫ oppositeExponential (F.exponential x)).app (op ⦋0⦌) b = opObjEquiv.symm w := by
    apply opObjEquiv.injective
    rw [opObjEquiv.apply_symm_apply]
    exact (oppositeExponential_vertex _ y).trans (F.exponential_app_vertex x y)
  have hT : J ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm w) := by
    dsimp only [J]
    rw [← twistedArrowProjection_snd, Category.assoc, ← Category.assoc H, hp,
      Category.assoc, prod.lift_snd, whiskerRight_fst_assoc,
      SSet.const_comp, ht, SSet.comp_const]
  let f := edgeOfTwistedPoint (SSet.ι₀ ≫ J) z w (by rw [Category.assoc, hS, SSet.comp_const])
    (by rw [Category.assoc, hT, SSet.comp_const])
  let g := edgeOfTwistedPoint (SSet.ι₁ ≫ J) z w (by rw [Category.assoc, hS, SSet.comp_const])
    (by rw [Category.assoc, hT, SSet.comp_const])
  obtain ⟨c⟩ := twistedPointCylinder_compStruct J (SSet.Edge.id z) g f
    (by rw [hS, ← const_yonedaEquiv_edge, Equiv.symm_apply_apply, SSet.comp_const]) hT
    (point_as_const _) (point_as_const _)
  have h : HomotopyCategory.homMk g = HomotopyCategory.homMk f := by
    simpa using HomotopyCategory.homMk_comp_homMk c
  have hf : f.edge = s.app (op ⦋0⦌) b := by
    change SSet.yonedaEquiv (SSet.ι₀ ≫ (k ▷ Δ[1]) ≫ H) = _
    rw [SSet.ι₀_comp_assoc, h₀, SSet.const_comp, SSet.yonedaEquiv_const]
  have hg : g.edge = t.app (op ⦋0⦌) b := by
    change SSet.yonedaEquiv (SSet.ι₁ ≫ (k ▷ Δ[1]) ≫ H) = _
    rw [SSet.ι₁_comp_assoc, h₁, SSet.const_comp, SSet.yonedaEquiv_const]
  rw [← hf, ← hg]
  exact ⟨transposes_congr h.symm, transposes_congr h⟩

/-- The inverse transpose still uses the chosen unit, even though its
right inverse equation holds only up to homotopy over the two labels. -/
theorem OriginalProductTransposition.exists_inverseLift_transposes
    (m : OriginalProductTransposition F x Z Y) (s : B ⟶ twistedArrow C)
    (hs : s ≫ twistedArrowSource C = Z)
    (ht : s ≫ twistedArrowTarget C = Y ≫ oppositeExponential (F.exponential x)) :
    ∃ t : B ⟶ twistedArrow C, t ≫ twistedArrowSource C = lift Z Y ≫ mul ∧
      t ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm x) ∧
      ∀ b : B _⦋0⦌, F.Transposes x (Y.app (op ⦋0⦌) b) (Z.app (op ⦋0⦌) b)
        (t.app (op ⦋0⦌) b) (s.app (op ⦋0⦌) b) := by
  obtain ⟨t, h₁, h₂, H, h₀, h₃, hp⟩ := m.exists_inverseLiftHomotopy s hs ht
  refine ⟨t, h₁, h₂, fun b ↦ (transposes_cylinder_iff H h₀ h₃ hp b _).mp ?_⟩
  have h := m.comparison.onEnds_transposes t h₁ h₂ b
  rwa [EndMate.onEnds_edgeAt] at h

/-- Descend the forward transpose, retaining the transposition equation at
all vertices of the chart. No strict section of the cofinal map is needed. -/
theorem FixedTargetCoherentMate.exists_descended_transpose {A : SSet.{u}}
    (q : A ⟶ B) (hq : IsCofinal q) (m : FixedTargetCoherentMate F x (q ≫ Z) (q ≫ Y))
    (s : A ⟶ twistedArrow C) (hs : s ≫ twistedArrowSource C = lift (q ≫ Z) (q ≫ Y) ≫ mul)
    (ht : s ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm x)) :
    ∃ t : B ⟶ twistedArrow C, t ≫ twistedArrowSource C = Z ∧
      t ≫ twistedArrowTarget C = Y ≫ oppositeExponential (F.exponential x) ∧
      ∀ b : A _⦋0⦌, F.Transposes x ((q ≫ Y).app (op ⦋0⦌) b) ((q ≫ Z).app (op ⦋0⦌) b)
        (s.app (op ⦋0⦌) b) ((q ≫ t).app (op ⦋0⦌) b) := by
  let label := prod.lift Z (Y ≫ oppositeExponential (F.exponential x))
  have hp : m.mate.applyLift s hs ht ≫ twistedArrowProjection C = q ≫ label := by
    apply prod.hom_ext
    · simp only [label, Category.assoc, twistedArrowProjection_fst, prod.lift_fst,
        EndMate.applyLift_source]
    · simp only [label, Category.assoc, twistedArrowProjection_snd, prod.lift_snd,
        EndMate.applyLift_target]
  obtain ⟨t, H, h, h₀, h₁, hH⟩ := exists_coherentLift_of_isCofinal (twistedArrowProjection C)
    (rightFibrations_twistedArrowProjection C) q hq label _ hp
  refine ⟨t, ?_, ?_, fun b ↦ ?_⟩
  · rw [← twistedArrowProjection_fst, ← Category.assoc, h, prod.lift_fst]
  · rw [← twistedArrowProjection_snd, ← Category.assoc, h, prod.lift_snd]
  obtain ⟨e₀, e₁⟩ := NaturalEquivalenceTransport.intervalFace_whiskerLeft_edge coherentIso.hom A
  have h₀' : SSet.ι₀ ≫ A ◁ coherentIsoForward ≫ H = q ≫ t := by
    rw [← Category.assoc, show SSet.ι₀ = IntervalCorrespondence.intervalFace A 0 by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [IntervalCorrespondence.intervalFace, SSet.ι₀],
      e₀, h₀]
  have h₁' : SSet.ι₁ ≫ A ◁ coherentIsoForward ≫ H = m.mate.applyLift s hs ht := by
    rw [← Category.assoc, show SSet.ι₁ = IntervalCorrespondence.intervalFace A 1 by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [IntervalCorrespondence.intervalFace, SSet.ι₁],
      e₁, h₁]
  apply (transposes_cylinder_iff (F := F) (x := x) (Z := q ≫ Z) (Y := q ≫ Y)
    _ h₀' h₁' (by rw [Category.assoc, hH, whiskerLeft_fst_assoc, prod.comp_lift,
      Category.assoc]) b _).mpr
  have hm := m.onEnds_transposes s hs ht b
  rwa [EndMate.onEnds_edgeAt] at hm

namespace ProductAdjointFamily

variable (F : ProductAdjointFamily mul) (x : C _⦋0⦌)

/-- On the functorial chart of the original twisted-arrow index, the two
triangles for the descended end are joined by the given interchange. -/
theorem exists_symmetricUnitEnd_chart (c : CartesianProductInterchange mul) :
    let A := nerve (cofinalPoset (twistedArrow C))
    let q := cofinalPosetToSSet (twistedArrow C)
    let Z := q ≫ twistedArrowSource C
    let Y := q ≫ twistedArrowTarget C ≫ F.exponential x
    ∃ (s : Δ[0] ⟶ comparisonEnd (𝟙 C)
        (oppositeExponential (F.exponential x) ≫ F.exponential x))
      (H : A ⊗ coherentIso ⟶ twistedArrow C),
      H ≫ twistedArrowSource C = (lift Y Z ▷ coherentIso) ≫ c.hom ∧
      H ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm x) ∧
      ∀ b : A _⦋0⦌,
        F.Transposes x (Z.app (op ⦋0⦌) b) (Y.app (op ⦋0⦌) b)
          ((lift (𝟙 A) (SSet.const coherentIso.x₀) ≫ H).app (op ⦋0⦌) b)
          ((q ≫ F.symmetricUnitInput x).app (op ⦋0⦌) b) ∧
        F.Transposes x (Y.app (op ⦋0⦌) b) (Z.app (op ⦋0⦌) b)
          ((lift (𝟙 A) (SSet.const coherentIso.x₁) ≫ H).app (op ⦋0⦌) b)
          (MappingEnd.edgeAt s (q.app (op ⦋0⦌) b)) := by
  intro A q Z Y
  have hi := exists_generalOriginalProductTransposition F (𝟙 A) Y Z x
  have hf := exists_generalFixedTargetCoherentMate F (𝟙 A) Z Y x
  rw [Category.id_comp] at hi hf
  obtain ⟨i⟩ := hi
  obtain ⟨f⟩ := hf
  obtain ⟨a, ha, ha', hia⟩ := i.exists_inverseLift_transposes (q ≫ F.symmetricUnitInput x)
    (by rw [Category.assoc, F.symmetricUnitInput_source])
    (by rw [Category.assoc, F.symmetricUnitInput_target, ← Category.assoc])
  obtain ⟨d, H, hd, hd', h₀, h₁, hS, hT⟩ := c.exists_swappedEvaluationCylinder Y Z x a ha ha'
  obtain ⟨t, ht, ht', hfd⟩ := FixedTargetCoherentMate.exists_descended_transpose
    (Z := twistedArrowSource C) (Y := twistedArrowTarget C ≫ F.exponential x)
    q (isCofinal_cofinalPosetToSSet _) f d hd hd'
  have hF : t ≫ twistedArrowSource C = twistedArrowSource C ≫ 𝟙 C := by
    rw [Category.comp_id, ht]
  have hG : t ≫ twistedArrowTarget C = twistedArrowTarget C ≫
      opFunctor.map (oppositeExponential (F.exponential x) ≫ F.exponential x) := by
    rw [ht', Functor.map_comp, op_oppositeExponential]
    rfl
  refine ⟨mappingEndPoint t hF hG, H, hS, hT, fun b ↦ ?_⟩
  rw [h₀, h₁, mappingEndPoint_edgeAt]
  exact ⟨hia b, hfd b⟩

/-- The input to inversion at an identity really is the identity of the
chosen exponential, not merely some endomorphism at that object. -/
theorem symmetricUnitInput_id (a : C _⦋0⦌) :
    (F.symmetricUnitInput x).app (op ⦋0⦌) (SSet.Edge.id a).edge =
      (SSet.Edge.id ((F.exponential x).app (op ⦋0⦌) (opObjEquiv.symm a))).edge := by
  change ((opEdge (SSet.Edge.id a)).map (F.exponential x)).edge = _
  rw [opEdge_id, SSet.Edge.map_id]

/-- At every original identity the end edge is the transpose of the
interchanged evaluation. The other endpoint of the *same* cylinder
transposes to the identity by the original paired unit. -/
theorem exists_symmetricUnitEnd_triangles (c : CartesianProductInterchange mul) :
    ∃ s : Δ[0] ⟶ comparisonEnd (𝟙 C)
        (oppositeExponential (F.exponential x) ≫ F.exponential x),
      ∀ a : C _⦋0⦌, let w := (F.exponential x).app (op ⦋0⦌) (opObjEquiv.symm a)
        ∃ H : Δ[0] ⊗ coherentIso ⟶ twistedArrow C,
          H ≫ twistedArrowSource C =
            (lift (SSet.const w) (SSet.const a) ▷ coherentIso) ≫ c.hom ∧
          H ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm x) ∧
          F.Transposes x a w
            (SSet.yonedaEquiv (X := twistedArrow C) (lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H))
            (SSet.Edge.id w).edge ∧
          F.Transposes x w a
            (SSet.yonedaEquiv (X := twistedArrow C) (lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H))
            (MappingEnd.edgeAt s (SSet.Edge.id a).edge) := by
  let A := nerve (cofinalPoset (twistedArrow C))
  let q := cofinalPosetToSSet (twistedArrow C)
  let Z := q ≫ twistedArrowSource C
  let Y := q ≫ twistedArrowTarget C ≫ F.exponential x
  obtain ⟨s, H, hS, hT, h⟩ := F.exists_symmetricUnitEnd_chart x c
  refine ⟨s, fun a ↦ ?_⟩
  intro w
  obtain ⟨b, hb⟩ := cofinalPosetToSSet_surjective_zero (twistedArrow C) (SSet.Edge.id a).edge
  let k : Δ[0] ⟶ A := SSet.const b
  have hz : Z.app (op ⦋0⦌) b = a := by
    simp only [Z, q, NatTrans.comp_app, ConcreteCategory.comp_apply, hb]
    exact (twistedArrow_endpoints (SSet.Edge.id a)).1
  have hy : Y.app (op ⦋0⦌) b = w := by
    simp only [Y, q, NatTrans.comp_app, ConcreteCategory.comp_apply, hb]
    exact congrArg ((F.exponential x).app (op ⦋0⦌) ·)
      (opObjEquiv.eq_symm_apply.mpr (twistedArrow_endpoints (SSet.Edge.id a)).2)
  have hpair : k ≫ lift Y Z = lift (SSet.const w) (SSet.const a) := by
    rw [comp_lift, SSet.const_comp, SSet.const_comp, hy, hz]
  refine ⟨(k ▷ coherentIso) ≫ H, ?_, ?_, ?_⟩
  · rw [Category.assoc, hS, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, hpair]
  · rw [Category.assoc, hT, SSet.comp_const]
  have he (i : coherentIso.{u} _⦋0⦌) :
      SSet.yonedaEquiv (lift (𝟙 _) (SSet.const i) ≫ (k ▷ coherentIso) ≫ H) =
        (lift (𝟙 _) (SSet.const i) ≫ H).app (op ⦋0⦌) b := by
    rw [← Category.assoc, endpoint_whisker, Category.assoc, SSet.const_comp,
      SSet.yonedaEquiv_const]
  rw [he, he]
  have hh := h b
  change F.Transposes x (Z.app _ b) (Y.app _ b) _
      ((F.symmetricUnitInput x).app _ (q.app _ b)) ∧
    F.Transposes x (Y.app _ b) (Z.app _ b) _ (MappingEnd.edgeAt s (q.app _ b)) at hh
  rw [hz, hy, hb, F.symmetricUnitInput_id] at hh
  exact hh

end ProductAdjointFamily

end

end HigherToposTheory.WeakExponentialLimit
