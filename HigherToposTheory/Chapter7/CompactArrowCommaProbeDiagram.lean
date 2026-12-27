module

public import HigherToposTheory.Chapter7.CompactArrowCommaProbeSquare
import LeanFormalizations.Quasicategories.SectionSpaceRestriction
import LeanFormalizations.Quasicategories.RightMappingSpaces
import all HigherToposTheory.Chapter7.CompactArrowCommaProbeSquare
import all HigherToposTheory.Chapter7.CompactArrowCommaProbeComparison
import all HigherToposTheory.Chapter6.ArrowPullbacks
import HigherToposTheory.Chapter3.RightFibrationEquivalenceTests

/-!
# Fixed-boundary diagrams for probe transport

The strict cotensor fibre represents families over the fixed base
diagram with the two prescribed sides. Shape restriction computes
precomposition of the represented families.
-/

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe v

namespace HigherToposTheory

noncomputable section

@[expose] def fixedProbeDiagramBoundary {L A E B : SSet.{v}} (p : E ⟶ B) (s t : A ⟶ L) :
    (ihom L).obj E ⟶ (ihom L).obj B ⊗ ((ihom A).obj E ⊗ (ihom A).obj E) :=
  lift ((ihom L).map p) (lift ((pre s).app E) ((pre t).app E))

@[expose] def fixedProbeDiagramVertex {L A E B : SSet.{v}}
    (g : L ⟶ B) (l r : A ⟶ E) :
    ((ihom L).obj B ⊗ ((ihom A).obj E ⊗ (ihom A).obj E)) _⦋0⦌ :=
  (functionSpaceVertexEquiv L B g, functionSpaceVertexEquiv A E l, functionSpaceVertexEquiv A E r)

/-- Space of diagrams with a fixed base and two fixed restrictions. -/
abbrev fixedProbeDiagramSpace {L A E B : SSet.{v}}
    (p : E ⟶ B) (g : L ⟶ B) (s t : A ⟶ L) (l r : A ⟶ E) :=
  pullback (fixedProbeDiagramBoundary p s t)
    (SSet.const (X := (Δ[0] : SSet.{v})) (fixedProbeDiagramVertex g l r))

private def probeDiagramUncurryEquiv {K L E : SSet.{v}} :
    (K ⟶ (ihom L).obj E) ≃ (K ⊗ L ⟶ E) where
  toFun f := (β_ K L).hom ≫ uncurry f
  invFun f := curry ((β_ L K).hom ≫ f)
  left_inv f := by
    dsimp only
    rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp, curry_uncurry]
  right_inv f := by
    dsimp only
    rw [uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]

private theorem probeDiagramUncurryEquiv_precomp {K K' L E : SSet.{v}}
    (i : K' ⟶ K) (f : K ⟶ (ihom L).obj E) :
    probeDiagramUncurryEquiv (i ≫ f) = (i ▷ L) ≫ probeDiagramUncurryEquiv f := by
  change (β_ K' L).hom ≫ uncurry (i ≫ f) = (i ▷ L) ≫ ((β_ K L).hom ≫ uncurry f)
  rw [uncurry_natural_left, ← BraidedCategory.braiding_naturality_left_assoc]

private theorem probeDiagramUncurryEquiv_pre {K L A E : SSet.{v}}
    (i : A ⟶ L) (f : K ⟶ (ihom L).obj E) :
    probeDiagramUncurryEquiv (f ≫ (pre i).app E) = K ◁ i ≫ probeDiagramUncurryEquiv f := by
  change (β_ K A).hom ≫ uncurry (f ≫ (pre i).app E) = K ◁ i ≫ ((β_ K L).hom ≫ uncurry f)
  rw [uncurry_pre_app, ← BraidedCategory.braiding_naturality_right_assoc]

private theorem probeDiagramUncurryEquiv_post {K L E B : SSet.{v}}
    (p : E ⟶ B) (f : K ⟶ (ihom L).obj E) :
    probeDiagramUncurryEquiv (f ≫ (ihom L).map p) = probeDiagramUncurryEquiv f ≫ p := by
  change (β_ K L).hom ≫ uncurry (f ≫ (ihom L).map p) = ((β_ K L).hom ≫ uncurry f) ≫ p
  rw [uncurry_natural_right, Category.assoc]

private theorem probeDiagramUncurryEquiv_const {K L E : SSet.{v}} (f : L ⟶ E) :
    probeDiagramUncurryEquiv (SSet.const (X := K) (functionSpaceVertexEquiv L E f)) = snd K L ≫ f := by
  have h : SSet.const (X := K) (functionSpaceVertexEquiv L E f) =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ functionSpaceDiagramPoint f := by
    have he : functionSpaceDiagramPoint f = SSet.const (functionSpaceVertexEquiv L E f) := by
      apply SSet.yonedaEquiv.injective
      simp only [functionSpaceDiagramPoint, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    rw [he, SSet.comp_const]
  change (β_ K L).hom ≫ uncurry _ = _
  rw [h, uncurry_functionSpaceDiagramPoint, braiding_hom_fst_assoc]

private theorem fixedProbeDiagramBoundary_iff {K L A E B : SSet.{v}}
    (p : E ⟶ B) (g : L ⟶ B) (s t : A ⟶ L) (l r : A ⟶ E)
    (f : K ⟶ (ihom L).obj E) :
    f ≫ fixedProbeDiagramBoundary p s t = SSet.const (fixedProbeDiagramVertex g l r) ↔
      probeDiagramUncurryEquiv f ≫ p = snd K L ≫ g ∧
      K ◁ s ≫ probeDiagramUncurryEquiv f = snd K A ≫ l ∧
      K ◁ t ≫ probeDiagramUncurryEquiv f = snd K A ≫ r := by
  let G := (ihom L).obj B
  let H := (ihom A).obj E
  have hG : (f ≫ fixedProbeDiagramBoundary p s t) ≫ fst G (H ⊗ H) = f ≫ (ihom L).map p := by
    rw [Category.assoc, fixedProbeDiagramBoundary, lift_fst]
  have hL : ((f ≫ fixedProbeDiagramBoundary p s t) ≫ snd G (H ⊗ H)) ≫ fst H H =
      f ≫ (pre s).app E := by
    rw [Category.assoc, Category.assoc, fixedProbeDiagramBoundary, lift_snd_assoc, lift_fst]
  have hR : ((f ≫ fixedProbeDiagramBoundary p s t) ≫ snd G (H ⊗ H)) ≫ snd H H =
      f ≫ (pre t).app E := by
    rw [Category.assoc, Category.assoc, fixedProbeDiagramBoundary, lift_snd_assoc, lift_snd]
  have h (m : K ⟶ G ⊗ (H ⊗ H)) :
      m = SSet.const (fixedProbeDiagramVertex g l r) ↔
        m ≫ fst G (H ⊗ H) = SSet.const (functionSpaceVertexEquiv L B g) ∧
        (m ≫ snd G (H ⊗ H)) ≫ fst H H = SSet.const (functionSpaceVertexEquiv A E l) ∧
        (m ≫ snd G (H ⊗ H)) ≫ snd H H = SSet.const (functionSpaceVertexEquiv A E r) := by
    constructor
    · rintro rfl
      simp only [SSet.const_comp]
      exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨h₀, h₁, h₂⟩
      apply CartesianMonoidalCategory.hom_ext
      · exact h₀
      · apply CartesianMonoidalCategory.hom_ext
        · exact h₁
        · exact h₂
  rw [h, hG, hL, hR]
  rw [← probeDiagramUncurryEquiv_post, ← probeDiagramUncurryEquiv_pre, ← probeDiagramUncurryEquiv_pre,
    ← probeDiagramUncurryEquiv_const, ← probeDiagramUncurryEquiv_const, ← probeDiagramUncurryEquiv_const]
  exact and_congr ((Equiv.apply_eq_iff_eq _).symm) (and_congr ((Equiv.apply_eq_iff_eq _).symm) ((Equiv.apply_eq_iff_eq _).symm))

/-- A map into the constraint fibre is a parametric diagram whose three
prescribed components are literal, with the parameter first. -/
def fixedProbeDiagramHomEquiv {K L A E B : SSet.{v}}
    (p : E ⟶ B) (g : L ⟶ B) (s t : A ⟶ L) (l r : A ⟶ E) :
    (K ⟶ fixedProbeDiagramSpace p g s t l r) ≃
      { d : K ⊗ L ⟶ E // d ≫ p = snd K L ≫ g ∧
        K ◁ s ≫ d = snd K A ≫ l ∧ K ◁ t ≫ d = snd K A ≫ r } :=
  (homFiberAtVertexEquiv (fixedProbeDiagramBoundary p s t) (fixedProbeDiagramVertex g l r)).trans
    (probeDiagramUncurryEquiv.subtypeEquiv (fixedProbeDiagramBoundary_iff p g s t l r))

theorem fixedProbeDiagramHomEquiv_precomp {K K' L A E B : SSet.{v}}
    (p : E ⟶ B) (g : L ⟶ B) (s t : A ⟶ L) (l r : A ⟶ E) (i : K' ⟶ K)
    (f : K ⟶ fixedProbeDiagramSpace p g s t l r) :
    (fixedProbeDiagramHomEquiv p g s t l r (i ≫ f)).val =
      (i ▷ L) ≫ (fixedProbeDiagramHomEquiv p g s t l r f).val := by
  change probeDiagramUncurryEquiv ((i ≫ f) ≫ pullback.fst _ _) =
    (i ▷ L) ≫ probeDiagramUncurryEquiv (f ≫ pullback.fst _ _)
  rw [Category.assoc, probeDiagramUncurryEquiv_precomp]

/-- Restrict a fixed-boundary diagram along a shape map with specified
restrictions on the two sides. -/
def fixedProbeDiagramRestriction {L L' A A' E B : SSet.{v}}
    (p : E ⟶ B) (g : L ⟶ B) (s t : A ⟶ L) (l r : A ⟶ E)
    (k : L' ⟶ L) (s' t' : A' ⟶ L') (u v' : A' ⟶ A)
    (hs : s' ≫ k = u ≫ s) (ht : t' ≫ k = v' ≫ t) :
    fixedProbeDiagramSpace p g s t l r ⟶ fixedProbeDiagramSpace p (k ≫ g) s' t' (u ≫ l) (v' ≫ r) := by
  let X := fixedProbeDiagramSpace p g s t l r
  let D := fixedProbeDiagramHomEquiv p g s t l r (𝟙 X)
  refine (fixedProbeDiagramHomEquiv (K := X) p (k ≫ g) s' t' (u ≫ l) (v' ≫ r)).symm ?_
  refine ⟨X ◁ k ≫ D.val, ?_, ?_, ?_⟩
  · rw [Category.assoc, D.property.1, whiskerLeft_snd_assoc]
  · rw [← Category.assoc, ← whiskerLeft_comp, hs, whiskerLeft_comp, Category.assoc,
      D.property.2.1, whiskerLeft_snd_assoc]
  · rw [← Category.assoc, ← whiskerLeft_comp, ht, whiskerLeft_comp, Category.assoc,
      D.property.2.2, whiskerLeft_snd_assoc]

theorem fixedProbeDiagramHomEquiv_restriction {K L L' A A' E B : SSet.{v}}
    (p : E ⟶ B) (g : L ⟶ B) (s t : A ⟶ L) (l r : A ⟶ E)
    (k : L' ⟶ L) (s' t' : A' ⟶ L') (u v' : A' ⟶ A)
    (hs : s' ≫ k = u ≫ s) (ht : t' ≫ k = v' ≫ t)
    (x : K ⟶ fixedProbeDiagramSpace p g s t l r) :
    (fixedProbeDiagramHomEquiv p (k ≫ g) s' t' (u ≫ l) (v' ≫ r)
      (x ≫ fixedProbeDiagramRestriction p g s t l r k s' t' u v' hs ht)).val =
        K ◁ k ≫ (fixedProbeDiagramHomEquiv p g s t l r x).val := by
  rw [fixedProbeDiagramHomEquiv_precomp]
  have h := fixedProbeDiagramHomEquiv_precomp p g s t l r x (𝟙 _)
  rw [Category.comp_id] at h
  rw [h, MonoidalCategory.whisker_exchange_assoc]
  congr 1
  unfold fixedProbeDiagramRestriction
  rw [Equiv.apply_symm_apply]


private def probeSquareVertex (i : Fin 2) : (Δ[0] : SSet.{v}) ⟶ (Δ[1] : SSet.{v}) := stdSimplex.δ i.rev

private def probeSquareSide (i : Fin 2) : (Δ[1] : SSet.{v}) ⟶ (Δ[1] : SSet.{v}) ⊗ (Δ[1] : SSet.{v}) :=
  lift (𝟙 (Δ[1] : SSet.{v})) (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{v}) ≫ probeSquareVertex i)

private def probeSquareEnd (i : Fin 2) : (Δ[1] : SSet.{v}) ⟶ (Δ[1] : SSet.{v}) ⊗ (Δ[1] : SSet.{v}) :=
  lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{v}) ≫ probeSquareVertex i) (𝟙 (Δ[1] : SSet.{v}))

private theorem probeSquareCorner (i j : Fin 2) :
    probeSquareVertex j ≫ probeSquareEnd i = probeSquareVertex i ≫ probeSquareSide j := by
  apply SSet.yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply DFunLike.ext
  intro k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

/-- Transport squares with the specified base and two side edges. -/
def probeTransportSquareSpace {E B : SSet.{v}} (p : E ⟶ B)
    (b : (Δ[1] : SSet.{v}) ⟶ B) (s t : (Δ[1] : SSet.{v}) ⟶ E) :=
  fixedProbeDiagramSpace p (fst (Δ[1] : SSet.{v}) (Δ[1] : SSet.{v}) ≫ b) (probeSquareSide 0) (probeSquareSide 1) s t

/-- The constrained arrow space at the specified end of a transport square. -/
def probeTransportArrowSpace {E B : SSet.{v}} (p : E ⟶ B)
    (b : (Δ[1] : SSet.{v}) ⟶ B) (s t : (Δ[1] : SSet.{v}) ⟶ E) (i : Fin 2) :=
  fixedProbeDiagramSpace p (probeSquareEnd i ≫ fst (Δ[1] : SSet.{v}) (Δ[1] : SSet.{v}) ≫ b)
    (probeSquareVertex 0) (probeSquareVertex 1) (probeSquareVertex i ≫ s) (probeSquareVertex i ≫ t)

/-- Evaluate the transport square at the specified end. -/
def probeTransportSquareRestriction {E B : SSet.{v}} (p : E ⟶ B)
    (b : (Δ[1] : SSet.{v}) ⟶ B) (s t : (Δ[1] : SSet.{v}) ⟶ E) (i : Fin 2) :
    probeTransportSquareSpace p b s t ⟶ probeTransportArrowSpace p b s t i :=
  fixedProbeDiagramRestriction p (fst (Δ[1] : SSet.{v}) (Δ[1] : SSet.{v}) ≫ b) (probeSquareSide 0) (probeSquareSide 1) s t
    (probeSquareEnd i) (probeSquareVertex 0) (probeSquareVertex 1) (probeSquareVertex i) (probeSquareVertex i)
    (probeSquareCorner i 0) (probeSquareCorner i 1)

private theorem probeTransportSquareEnd_eq_face :
    probeSquareEnd.{v} 0 = stdSimplex.δ (2 : Fin 3) ≫ prismSimplex (m := 1) 0 ∧
    probeSquareEnd.{v} 1 = stdSimplex.δ (0 : Fin 3) ≫ prismSimplex (m := 1) 1 :=
  ⟨probeTransportSquareBoundary.1.symm, probeTransportSquareBoundary.2.2.2.symm⟩

private theorem probeTransportSquareSide_eq_face :
    probeSquareSide.{v} 0 = stdSimplex.δ (2 : Fin 3) ≫ prismSimplex (m := 1) 1 ∧
    probeSquareSide.{v} 1 = stdSimplex.δ (0 : Fin 3) ≫ prismSimplex (m := 1) 0 :=
  ⟨probeTransportSquareBoundary.2.2.1.symm, probeTransportSquareBoundary.2.1.symm⟩

private theorem probeSquareVertex_parameter {K : SSet.{v}} (i : Fin 2) :
    K ◁ probeSquareVertex i = fst K (Δ[0] : SSet.{v}) ≫ IntervalCorrespondence.intervalFace K i := by
  fin_cases i
  · exact probeFace_zero
  · exact probeFace_one

private theorem probeSquareVertex_cancel {K E : SSet.{v}} (i : Fin 2)
    {M : K ⊗ (Δ[1] : SSet.{v}) ⟶ E} {f : (Δ[0] : SSet.{v}) ⟶ E}
    (h : (K ◁ probeSquareVertex i) ≫ M = snd K (Δ[0] : SSet.{v}) ≫ f) :
    IntervalCorrespondence.intervalFace K i ≫ M = stdSimplex.isTerminalObj₀.from K ≫ f := by
  rw [probeSquareVertex_parameter, Category.assoc] at h
  let j := lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K)
  simpa only [← Category.assoc, j, lift_fst, lift_snd, Category.id_comp]
    using congrArg (j ≫ ·) h

private theorem probeSquareSide_end {K E : SSet.{v}} (s : (Δ[1] : SSet.{v}) ⟶ E) (i : Fin 2) :
    IntervalCorrespondence.intervalFace K i ≫ snd K (Δ[1] : SSet.{v}) ≫ s =
      stdSimplex.isTerminalObj₀.from K ≫ probeSquareVertex i ≫ s := by
  rw [IntervalCorrespondence.intervalFace, lift_snd_assoc]
  fin_cases i <;>
    simp [probeSquareVertex, stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const, SSet.comp_const]

private theorem probeSquareEnd_base {K B : SSet.{v}} (b : (Δ[1] : SSet.{v}) ⟶ B) (i : Fin 2) :
    snd K (Δ[1] : SSet.{v}) ≫ probeSquareEnd i ≫ fst (Δ[1] : SSet.{v}) (Δ[1] : SSet.{v}) ≫ b =
      fst K (Δ[1] : SSet.{v}) ≫ IntervalCorrespondence.intervalFace K i ≫ snd K (Δ[1] : SSet.{v}) ≫ b := by
  rw [probeSquareSide_end, probeSquareEnd, lift_fst_assoc]
  simp only [← Category.assoc]
  exact congrArg (fun f ↦ (f ≫ probeSquareVertex i) ≫ b) (stdSimplex.isTerminalObj₀.hom_ext _ _)

set_option backward.isDefEq.respectTransparency false in
/-- Both restrictions of the transport square space to a vertical
arrow lift against every monomorphism. -/
theorem trivialKanFibrations_probeTransportSquareRestriction
    {E B : SSet.{v}} {p : E ⟶ B} (hp : IsCartesianFibration p) (hq : IsCocartesianFibration p)
    (b : (Δ[1] : SSet.{v}) ⟶ B) (s t : (Δ[1] : SSet.{v}) ⟶ E) (hs : s ≫ p = b) (ht : t ≫ p = b)
    (hS : IsCocartesianEdge p s) (hT : IsCartesianEdge p t) (j : Fin 2) :
    trivialKanFibrations (probeTransportSquareRestriction p b s t j) := by
  let : InnerFibration p := hp.innerFibration
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  intro A K i hi
  let : Mono i := hi
  refine ⟨fun {u m} sq ↦ ?_⟩
  let P := snd K (Δ[1] : SSet.{v}) ≫ b
  let S := snd K (Δ[1] : SSet.{v}) ≫ s
  let T := snd K (Δ[1] : SSet.{v}) ≫ t
  let eA := fixedProbeDiagramHomEquiv (K := A) p (fst (Δ[1] : SSet.{v}) (Δ[1] : SSet.{v}) ≫ b)
    (probeSquareSide 0) (probeSquareSide 1) s t
  let eK := fixedProbeDiagramHomEquiv (K := K) p (fst (Δ[1] : SSet.{v}) (Δ[1] : SSet.{v}) ≫ b)
    (probeSquareSide 0) (probeSquareSide 1) s t
  let ev := fixedProbeDiagramHomEquiv (K := K) p (probeSquareEnd j ≫ fst (Δ[1] : SSet.{v}) (Δ[1] : SSet.{v}) ≫ b)
    (probeSquareVertex 0) (probeSquareVertex 1) (probeSquareVertex j ≫ s) (probeSquareVertex j ≫ t)
  let a := (eA u).val
  let z := (ev m).val
  have ha : a ≫ p = (A ◁ fst (Δ[1] : SSet.{v}) (Δ[1] : SSet.{v})) ≫ (i ▷ (Δ[1] : SSet.{v})) ≫ P := by
    rw [(eA u).property.1]
    simp only [P, whiskerRight_snd_assoc, whiskerLeft_snd_assoc]
  have haS : A ◁ (stdSimplex.δ (2 : Fin 3) ≫ prismSimplex (m := 1) 1) ≫ a = (i ▷ (Δ[1] : SSet.{v})) ≫ S := by
    rw [← probeTransportSquareSide_eq_face.1, (eA u).property.2.1]
    exact (whiskerRight_snd_assoc i (Δ[1] : SSet.{v}) s).symm
  have haT : A ◁ (stdSimplex.δ (0 : Fin 3) ≫ prismSimplex (m := 1) 0) ≫ a = (i ▷ (Δ[1] : SSet.{v})) ≫ T := by
    rw [← probeTransportSquareSide_eq_face.2, (eA u).property.2.2]
    exact (whiskerRight_snd_assoc i (Δ[1] : SSet.{v}) t).symm
  let δ := probeTransportTrianglesOfSquare a ha haS haT
  have hz : z ≫ p = fst K (Δ[1] : SSet.{v}) ≫ IntervalCorrespondence.intervalFace K j ≫ P :=
    (ev m).property.1.trans (probeSquareEnd_base b j)
  have hzS : SSet.ι₀ ≫ z = IntervalCorrespondence.intervalFace K j ≫ S :=
    (probeSquareVertex_cancel 0 (ev m).property.2.1).trans (probeSquareSide_end s j).symm
  have hzT : SSet.ι₁ ≫ z = IntervalCorrespondence.intervalFace K j ≫ T :=
    (probeSquareVertex_cancel 1 (ev m).property.2.2).trans (probeSquareSide_end t j).symm
  have hiEnd : (A ◁ probeSquareEnd j) ≫ a = (i ▷ (Δ[1] : SSet.{v})) ≫ z := by
    have h := congrArg (fun w : A ⟶ probeTransportArrowSpace p b s t j ↦
      (fixedProbeDiagramHomEquiv p (probeSquareEnd j ≫ fst (Δ[1] : SSet.{v}) (Δ[1] : SSet.{v}) ≫ b) (probeSquareVertex 0)
        (probeSquareVertex 1) (probeSquareVertex j ≫ s) (probeSquareVertex j ≫ t) w).val) sq.w
    unfold probeTransportSquareRestriction at h
    rw [fixedProbeDiagramHomEquiv_restriction, fixedProbeDiagramHomEquiv_precomp] at h
    exact h
  have hSP : S ≫ p = P := by simp only [S, P, Category.assoc, hs]
  have hTP : T ≫ p = P := by simp only [T, P, Category.assoc, ht]
  obtain ⟨D, hD, hD₁, hD₂⟩ :
      ∃ D : ProbeTransportTriangles p P S T, (K ◁ probeSquareEnd j) ≫ D.toSquare = z ∧
        (i ▷ (Δ[2] : SSet.{v})) ≫ D.first = δ.first ∧ (i ▷ (Δ[2] : SSet.{v})) ≫ D.second = δ.second := by
    fin_cases j
    · have hδ : A ◁ stdSimplex.δ (2 : Fin 3) ≫ δ.first = (i ▷ (Δ[1] : SSet.{v})) ≫ z := by
        dsimp only [δ, probeTransportTrianglesOfSquare]
        rw [← Category.assoc, ← whiskerLeft_comp, ← probeTransportSquareEnd_eq_face.1]
        exact hiEnd
      obtain ⟨D, hD, hD₁, hD₂⟩ := exists_relativeProbeSquareLift_initial hq i P S T z hSP hTP
        hz hzS.symm hzT (by intro x; simpa only [S, lift_snd_assoc, Category.id_comp] using hS) δ hδ
      refine ⟨D, ?_, hD₁, hD₂⟩
      change (K ◁ probeSquareEnd 0) ≫ D.toSquare = z
      rw [probeTransportSquareEnd_eq_face.1, whiskerLeft_comp, Category.assoc, D.toSquare_faces.1, hD]
    · have hδ : A ◁ stdSimplex.δ (0 : Fin 3) ≫ δ.second = (i ▷ (Δ[1] : SSet.{v})) ≫ z := by
        dsimp only [δ, probeTransportTrianglesOfSquare]
        rw [← Category.assoc, ← whiskerLeft_comp, ← probeTransportSquareEnd_eq_face.2]
        exact hiEnd
      obtain ⟨D, hD, hD₁, hD₂⟩ := exists_relativeProbeSquareLift_terminal hp i P S T z hSP hTP
        hz hzS.symm hzT (by intro x; simpa only [T, lift_snd_assoc, Category.id_comp] using hT) δ hδ
      refine ⟨D, ?_, hD₁, hD₂⟩
      change (K ◁ probeSquareEnd 1) ≫ D.toSquare = z
      rw [probeTransportSquareEnd_eq_face.2, whiskerLeft_comp, Category.assoc, D.toSquare_faces.2, hD]
  have hd : D.toSquare ≫ p = snd K ((Δ[1] : SSet.{v}) ⊗ (Δ[1] : SSet.{v})) ≫ fst (Δ[1] : SSet.{v}) (Δ[1] : SSet.{v}) ≫ b := by
    rw [D.toSquare_base]
    simp only [P, whiskerLeft_snd_assoc]
  have hdS : K ◁ probeSquareSide 0 ≫ D.toSquare = snd K (Δ[1] : SSet.{v}) ≫ s := by
    rw [probeTransportSquareSide_eq_face.1, whiskerLeft_comp, Category.assoc, D.toSquare_faces.2,
      D.source_face]
  have hdT : K ◁ probeSquareSide 1 ≫ D.toSquare = snd K (Δ[1] : SSet.{v}) ≫ t := by
    rw [probeTransportSquareSide_eq_face.2, whiskerLeft_comp, Category.assoc, D.toSquare_faces.1,
      D.target_face]
  let l := eK.symm ⟨D.toSquare, hd, hdS, hdT⟩
  have hl : (eK l).val = D.toSquare := congrArg Subtype.val (Equiv.apply_symm_apply eK _)
  refine ⟨⟨l, ?_, ?_⟩⟩
  · apply eA.injective
    apply Subtype.ext
    change (fixedProbeDiagramHomEquiv p (fst (Δ[1] : SSet.{v}) (Δ[1] : SSet.{v}) ≫ b) (probeSquareSide 0) (probeSquareSide 1) s t
      (i ≫ l)).val = a
    rw [fixedProbeDiagramHomEquiv_precomp, show (_ : K ⊗ ((Δ[1] : SSet.{v}) ⊗ (Δ[1] : SSet.{v})) ⟶ E) = D.toSquare from hl]
    apply ((tensorLeft A).map_isPushout isPushout_squareTriangles).hom_ext
    · change (A ◁ prismSimplex (m := 1) 0) ≫ (i ▷ ((Δ[1] : SSet.{v}) ⊗ (Δ[1] : SSet.{v}))) ≫ D.toSquare =
        (A ◁ prismSimplex (m := 1) 0) ≫ a
      rw [MonoidalCategory.whisker_exchange_assoc, D.toSquare_faces.1, hD₁]
      rfl
    · change (A ◁ prismSimplex (m := 1) 1) ≫ (i ▷ ((Δ[1] : SSet.{v}) ⊗ (Δ[1] : SSet.{v}))) ≫ D.toSquare =
        (A ◁ prismSimplex (m := 1) 1) ≫ a
      rw [MonoidalCategory.whisker_exchange_assoc, D.toSquare_faces.2, hD₂]
      rfl
  · apply ev.injective
    apply Subtype.ext
    change (fixedProbeDiagramHomEquiv p (probeSquareEnd j ≫ fst (Δ[1] : SSet.{v}) (Δ[1] : SSet.{v}) ≫ b)
      (probeSquareVertex 0) (probeSquareVertex 1) (probeSquareVertex j ≫ s) (probeSquareVertex j ≫ t)
        (l ≫ probeTransportSquareRestriction p b s t j)).val = z
    unfold probeTransportSquareRestriction
    rw [fixedProbeDiagramHomEquiv_restriction, show (_ : K ⊗ ((Δ[1] : SSet.{v}) ⊗ (Δ[1] : SSet.{v})) ⟶ E) = D.toSquare from hl, hD]

/-- The actual vertical cylinder of a map into the constrained arrow space. -/
def probeTransportArrowDiagram {K E B : SSet.{v}} (p : E ⟶ B)
    (b : (Δ[1] : SSet.{v}) ⟶ B) (s t : (Δ[1] : SSet.{v}) ⟶ E) (i : Fin 2)
    (f : K ⟶ probeTransportArrowSpace p b s t i) : K ⊗ (Δ[1] : SSet.{v}) ⟶ E :=
  (fixedProbeDiagramHomEquiv p (probeSquareEnd i ≫ fst _ _ ≫ b)
    (probeSquareVertex 0) (probeSquareVertex 1) (probeSquareVertex i ≫ s) (probeSquareVertex i ≫ t) f).val

/-- The cylinder uses the same parameter map as the constrained arrow. -/
theorem probeTransportArrowDiagram_precomp {K K' E B : SSet.{v}} (p : E ⟶ B)
    (b : (Δ[1] : SSet.{v}) ⟶ B) (s t : (Δ[1] : SSet.{v}) ⟶ E) (i : Fin 2)
    (k : K' ⟶ K) (f : K ⟶ probeTransportArrowSpace p b s t i) :
    probeTransportArrowDiagram p b s t i (k ≫ f) =
      (k ▷ (Δ[1] : SSet.{v})) ≫ probeTransportArrowDiagram p b s t i f :=
  fixedProbeDiagramHomEquiv_precomp _ _ _ _ _ _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The two vertical restrictions of a coherent family of transport
squares are categorical equivalences simultaneously. -/
theorem categoricalEquivalences_probeTransportArrowComparison
    {D E B : SSet.{v}} {p : E ⟶ B} (hp : IsCartesianFibration p) (hq : IsCocartesianFibration p)
    (b : (Δ[1] : SSet.{v}) ⟶ B) (s t : (Δ[1] : SSet.{v}) ⟶ E) (hs : s ≫ p = b) (ht : t ≫ p = b)
    (hS : IsCocartesianEdge p s) (hT : IsCartesianEdge p t)
    (M : ProbeTransportTriangles p (snd D (Δ[1] : SSet.{v}) ≫ b) (snd D (Δ[1] : SSet.{v}) ≫ s) (snd D (Δ[1] : SSet.{v}) ≫ t))
    (f : D ⟶ probeTransportArrowSpace p b s t 0) (g : D ⟶ probeTransportArrowSpace p b s t 1)
    (hf : probeTransportArrowDiagram p b s t 0 f = D ◁ stdSimplex.δ (2 : Fin 3) ≫ M.first)
    (hg : probeTransportArrowDiagram p b s t 1 g = D ◁ stdSimplex.δ (0 : Fin 3) ≫ M.second) :
    categoricalEquivalences f ↔ categoricalEquivalences g := by
  unfold probeTransportArrowDiagram at hf hg
  let e := fixedProbeDiagramHomEquiv (K := D) p (fst (Δ[1] : SSet.{v}) (Δ[1] : SSet.{v}) ≫ b)
    (probeSquareSide 0) (probeSquareSide 1) s t
  have hM : M.toSquare ≫ p = snd D ((Δ[1] : SSet.{v}) ⊗ (Δ[1] : SSet.{v})) ≫ fst (Δ[1] : SSet.{v}) (Δ[1] : SSet.{v}) ≫ b := by
    rw [M.toSquare_base, whiskerLeft_snd_assoc]
  have hMs : D ◁ probeSquareSide 0 ≫ M.toSquare = snd D (Δ[1] : SSet.{v}) ≫ s := by
    rw [probeTransportSquareSide_eq_face.1, whiskerLeft_comp, Category.assoc, M.toSquare_faces.2,
      M.source_face]
  have hMt : D ◁ probeSquareSide 1 ≫ M.toSquare = snd D (Δ[1] : SSet.{v}) ≫ t := by
    rw [probeTransportSquareSide_eq_face.2, whiskerLeft_comp, Category.assoc, M.toSquare_faces.1,
      M.target_face]
  let m : D ⟶ probeTransportSquareSpace p b s t := e.symm ⟨M.toSquare, hM, hMs, hMt⟩
  have hm : (e m).val = M.toSquare := congrArg Subtype.val (Equiv.apply_symm_apply e _)
  let r (i : Fin 2) := probeTransportSquareRestriction p b s t i
  have h₀ : m ≫ r 0 = f := by
    apply (fixedProbeDiagramHomEquiv p (probeSquareEnd 0 ≫ fst (Δ[1] : SSet.{v}) (Δ[1] : SSet.{v}) ≫ b)
      (probeSquareVertex 0) (probeSquareVertex 1) (probeSquareVertex 0 ≫ s) (probeSquareVertex 0 ≫ t)).injective
    apply Subtype.ext
    dsimp only [r, probeTransportSquareRestriction]
    rw [fixedProbeDiagramHomEquiv_restriction, show (_ : D ⊗ ((Δ[1] : SSet.{v}) ⊗ (Δ[1] : SSet.{v})) ⟶ E) = M.toSquare from hm, hf,
      probeTransportSquareEnd_eq_face.1, whiskerLeft_comp, Category.assoc, M.toSquare_faces.1]
  have h₁ : m ≫ r 1 = g := by
    apply (fixedProbeDiagramHomEquiv p (probeSquareEnd 1 ≫ fst (Δ[1] : SSet.{v}) (Δ[1] : SSet.{v}) ≫ b)
      (probeSquareVertex 0) (probeSquareVertex 1) (probeSquareVertex 1 ≫ s) (probeSquareVertex 1 ≫ t)).injective
    apply Subtype.ext
    dsimp only [r, probeTransportSquareRestriction]
    rw [fixedProbeDiagramHomEquiv_restriction, show (_ : D ⊗ ((Δ[1] : SSet.{v}) ⊗ (Δ[1] : SSet.{v})) ⟶ E) = M.toSquare from hm, hg,
      probeTransportSquareEnd_eq_face.2, whiskerLeft_comp, Category.assoc, M.toSquare_faces.2]
  have hr (i : Fin 2) : categoricalEquivalences (r i) := by
    apply categoricalEquivalence_of_rlp_monomorphisms
    rw [← trivialKanFibrations_eq_rlp_monomorphisms]
    exact trivialKanFibrations_probeTransportSquareRestriction hp hq b s t hs ht hS hT i
  rw [← h₀, ← h₁]
  exact ⟨fun h ↦ categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences.of_postcomp _ _ (hr 0) h) (hr 1),
    fun h ↦ categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences.of_postcomp _ _ (hr 1) h) (hr 0)⟩

end
end HigherToposTheory
