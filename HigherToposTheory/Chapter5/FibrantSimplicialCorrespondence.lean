module

public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter2.EnrichedCartesianSquares
public import HigherToposTheory.Chapter2.OrdinalStraightening
import HigherToposTheory.Chapter1.IntervalEndomorphisms
import all HigherToposTheory.Chapter2.OrdinalStraightening
import all HigherToposTheory.Chapter2.HomotopyCartesianSquares
import HigherToposTheory.Chapter2.LocallyCartesianFibrations

/-!
# Fibrant simplicial correspondences

[HTT Proposition 5.2.4.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=370),
April 2017, printed p. 352. The enriched Cartesian-edge square of
Proposition 2.4.1.10 reduces to the original postcomposition map over the
discretely enriched interval.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-- The ordinary interval with its discrete simplicial enrichment. -/
abbrev discreteSimplicialInterval := discreteSimplicialCategory (Cat.of (ULift.{u} (Fin 2)))

/-- The nerve of the discretely enriched interval is the standard one-simplex. -/
def discreteSimplicialIntervalNerveIso :
    simplicialNerveFunctor.obj discreteSimplicialInterval.{u} ≅ (Δ[1] : SSet.{u}) :=
  discreteOrdinalNerveIso (ULift.{u} (Fin 2)) ≪≫ (stdSimplex.isoNerve 1).symm

/-- The endpoint of a vertex in the discretely enriched interval. -/
def discreteSimplicialIntervalEndpoint (x : discreteSimplicialInterval.{u}) : Fin 2 :=
  (show ULift.{u} (Fin 2) from x).down

/-- The actual objects of the discretely enriched interval are its two endpoint labels. -/
def discreteSimplicialIntervalObjectEquiv : discreteSimplicialInterval.{u} ≃ Fin 2 where
  toFun := discreteSimplicialIntervalEndpoint
  invFun i := ULift.up i
  left_inv _ := by rfl
  right_inv _ := by rfl

@[simp]
theorem discreteSimplicialIntervalObjectEquiv_apply (x : discreteSimplicialInterval.{u}) :
    discreteSimplicialIntervalObjectEquiv x = discreteSimplicialIntervalEndpoint x := by
  unfold discreteSimplicialIntervalObjectEquiv
  rfl

/-- The coherent nerve projection of the original simplicial correspondence. -/
@[expose]
def simplicialCorrespondenceProjection {M : SmallSimplicialCategory.{u}}
    (p : M ⟶ discreteSimplicialInterval.{u}) : simplicialNerveFunctor.obj M ⟶ (Δ[1] : SSet.{u}) :=
  simplicialNerveFunctor.map p ≫ discreteSimplicialIntervalNerveIso.hom

private theorem discreteSimplicialIntervalNerveIso_vertex
    (x : (simplicialNerveFunctor.obj discreteSimplicialInterval.{u}) _⦋0⦌) :
    discreteSimplicialIntervalNerveIso.hom.app (op ⦋0⦌) x =
      stdSimplex.obj₀Equiv.symm (discreteSimplicialIntervalEndpoint (coherentNerveVertexEquiv _ x)) := by
  apply stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]
  change ((((discreteOrdinalNerveIso (ULift.{u} (Fin 2))).hom.app (op ⦋0⦌)) x).obj 0).down = _
  rfl

/-- Postcompose in the given simplicial enrichment by the specified point of a Hom. -/
def simplicialCorrespondencePostcompose {M : SmallSimplicialCategory.{u}} (x : M) {y z : M}
    (g : 𝟙_ SSet.{u} ⟶ (y ⟶[SSet.{u}] z)) : (x ⟶[SSet.{u}] y) ⟶ (x ⟶[SSet.{u}] z) :=
  enrichedHomPostcompose x g

theorem simplicialCorrespondencePostcompose_formula {M : SmallSimplicialCategory.{u}}
    (x : M) {y z : M} (g : 𝟙_ SSet.{u} ⟶ (y ⟶[SSet.{u}] z)) :
    simplicialCorrespondencePostcompose x g =
      (ρ_ (x ⟶[SSet.{u}] y)).inv ≫ _ ◁ g ≫ eComp SSet.{u} x y z := by
  unfold simplicialCorrespondencePostcompose
  exact enrichedHomPostcompose_formula x g

theorem simplicialCorrespondenceProjection_vertex {M : SmallSimplicialCategory.{u}}
    (p : M ⟶ discreteSimplicialInterval.{u}) (x : (simplicialNerveFunctor.obj M) _⦋0⦌) :
    (simplicialCorrespondenceProjection p).app (op ⦋0⦌) x =
      stdSimplex.obj₀Equiv.symm
        (discreteSimplicialIntervalEndpoint (p.obj (coherentNerveVertexEquiv M x))) := by
  change discreteSimplicialIntervalNerveIso.hom.app (op ⦋0⦌)
    ((simplicialNerveFunctor.map p).app (op ⦋0⦌) x) = _
  rw [discreteSimplicialIntervalNerveIso_vertex, coherentNerveVertexEquiv_naturality]

private theorem fibration_simplicialCorrespondence_map {M : SmallSimplicialCategory.{u}}
    (p : M ⟶ discreteSimplicialInterval.{u}) (hM : ∀ x y : M, (x ⟶[SSet.{u}] y).KanComplex)
    (x y : M) : Fibration (p.map x y) := by
  by_cases h : (show ULift.{u} (Fin 2) from p.obj x) ≤ (show ULift.{u} (Fin 2) from p.obj y)
  · exact (isFibrant_iff_of_isTerminal _ (discreteOrdinalHomTerminal h)).1 (hM x y)
  · have hY := discreteOrdinalHomInitial (lt_of_not_ge h)
    have hX : IsInitial (x ⟶[SSet.{u}] y) :=
      SSet.isInitialOfNotNonempty (fun ⟨a⟩ ↦ (lt_of_not_ge h).not_ge
        (@leOfHom (ULift.{u} (Fin 2)) _ (p.obj x) (p.obj y) ((p.map x y).app (op ⦋0⦌) a)))
    have : IsIso (p.map x y) := isIso_of_isInitial hX hY _
    infer_instance

/-- Coherent nerve projections of fibrant simplicial correspondences are inner fibrations. -/
theorem simplicialCorrespondenceProjection_innerFibration {M : SmallSimplicialCategory.{u}}
    (p : M ⟶ discreteSimplicialInterval.{u}) (hM : ∀ x y : M, (x ⟶[SSet.{u}] y).KanComplex) :
    InnerFibration (simplicialCorrespondenceProjection p) := by
  have hp := simplicialNerveMap_innerFibration p (fibration_simplicialCorrespondence_map p hM)
  rw [innerFibration_iff] at hp ⊢
  exact innerFibrations.comp_mem _ _ hp (innerFibrations.of_isIso _)

private theorem intervalHomKanComplex (x y : discreteSimplicialInterval.{u}) :
    (x ⟶[SSet.{u}] y).KanComplex :=
  kanComplex_const ((show ULift.{u} (Fin 2) from x) ⟶ (show ULift.{u} (Fin 2) from y))

private theorem endpoint_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private def isInitial_of_backwardHom {x y : discreteSimplicialInterval.{u}}
    (h : discreteSimplicialIntervalEndpoint y < discreteSimplicialIntervalEndpoint x)
    {T : SSet.{u}} (f : T ⟶ (x ⟶[SSet.{u}] y)) : IsInitial T := by
  refine SSet.isInitialOfNotNonempty (fun ⟨a⟩ ↦ h.not_ge ?_)
  exact @leOfHom (ULift.{u} (Fin 2)) _ x y (f.app (op ⦋0⦌) a)

private theorem nativeSquare_test {M : SmallSimplicialCategory.{u}}
    (p : M ⟶ discreteSimplicialInterval.{u}) (hM : ∀ x y : M, (x ⟶[SSet.{u}] y).KanComplex)
    {b c : M} (hb : discreteSimplicialIntervalEndpoint (p.obj b) = 0)
    (hc : discreteSimplicialIntervalEndpoint (p.obj c) = 1)
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) (a : M) :
    IsHomotopyCartesian (enrichedHomPostcompose a u) (p.map a b) (p.map a c)
        (enrichedHomPostcompose (p.obj a) (u ≫ p.map b c)) ↔
      (discreteSimplicialIntervalEndpoint (p.obj a) = 0 →
        HasSimplicialHomotopyInverse (simplicialCorrespondencePostcompose a u)) := by
  let := hM a b
  let := hM a c
  let := intervalHomKanComplex (p.obj a) (p.obj b)
  let := intervalHomKanComplex (p.obj a) (p.obj c)
  let := fibration_simplicialCorrespondence_map p hM a c
  let sq := enrichedHomPostcompose_commSq p a u
  rw [isHomotopyCartesian_iff_of_fibration sq]
  let g := pullback.lift _ _ sq.w
  change HasSimplicialHomotopyInverse g ↔ _
  rcases endpoint_eq_zero_or_one (discreteSimplicialIntervalEndpoint (p.obj a)) with ha | ha
  · have hab : (show ULift.{u} (Fin 2) from p.obj a) ≤ (show ULift.{u} (Fin 2) from p.obj b) := by
      change discreteSimplicialIntervalEndpoint (p.obj a) ≤ discreteSimplicialIntervalEndpoint (p.obj b)
      rw [ha, hb]
    have hac : (show ULift.{u} (Fin 2) from p.obj a) ≤ (show ULift.{u} (Fin 2) from p.obj c) := by
      change discreteSimplicialIntervalEndpoint (p.obj a) ≤ discreteSimplicialIntervalEndpoint (p.obj c)
      rw [ha, hc]
      decide
    let : IsIso (enrichedHomPostcompose (p.obj a) (u ≫ p.map b c)) :=
      isIso_of_isTerminal (discreteOrdinalHomTerminal hab) (discreteOrdinalHomTerminal hac) _
    let : IsIso (pullback.fst (p.map a c)
        (enrichedHomPostcompose (p.obj a) (u ≫ p.map b c))) := inferInstance
    rw [← hasSimplicialHomotopyInverse_comp_isIso_iff g (pullback.fst _ _)]
    simp [g, ha, simplicialCorrespondencePostcompose]
  · have hba : discreteSimplicialIntervalEndpoint (p.obj b) <
        discreteSimplicialIntervalEndpoint (p.obj a) := by rw [hb, ha]; decide
    have hdom := isInitial_of_backwardHom hba (p.map a b)
    have hcod := isInitial_of_backwardHom hba (pullback.snd (p.map a c)
      (enrichedHomPostcompose (p.obj a) (u ≫ p.map b c)))
    let : IsIso g := isIso_of_isInitial hdom hcod _
    exact ⟨fun _ h ↦ (by decide : (1 : Fin 2) ≠ 0) (ha.symm.trans h) |>.elim,
      fun _ ↦ hasSimplicialHomotopyInverse_of_isIso g⟩

private theorem nativeEdge_cartesian_iff {M : SmallSimplicialCategory.{u}}
    (p : M ⟶ discreteSimplicialInterval.{u}) (hM : ∀ x y : M, (x ⟶[SSet.{u}] y).KanComplex)
    {b c : M} (hb : discreteSimplicialIntervalEndpoint (p.obj b) = 0)
    (hc : discreteSimplicialIntervalEndpoint (p.obj c) = 1)
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :
    IsCartesianEdge (simplicialCorrespondenceProjection p) (coherentNerveEdgeOfPoint u).val ↔
      ∀ a : M, discreteSimplicialIntervalEndpoint (p.obj a) = 0 →
        HasSimplicialHomotopyInverse (simplicialCorrespondencePostcompose a u) := by
  let := simplicialNerveMap_innerFibration p (fibration_simplicialCorrespondence_map p hM)
  change IsCartesianEdge (simplicialNerveFunctor.map p ≫ discreteSimplicialIntervalNerveIso.hom)
    (coherentNerveEdgeOfPoint u).val ↔ _
  rw [← isPCartesianEdge_iff_isCartesianEdge_comp (simplicialNerveFunctor.map p)
      discreteSimplicialIntervalNerveIso.hom _
      (isCartesianEdge_of_isIso discreteSimplicialIntervalNerveIso.hom _),
    isPCartesianEdge_coherentNerveEdgeOfPoint_iff p hM intervalHomKanComplex
      (fibration_simplicialCorrespondence_map p hM) u]
  exact forall_congr' (nativeSquare_test p hM hb hc u)

private theorem vertex_projects_iff {M : SmallSimplicialCategory.{u}}
    (p : M ⟶ discreteSimplicialInterval.{u})
    (v : (Δ[0] : SSet.{u}) ⟶ simplicialNerveFunctor.obj M) (i : Fin 2) :
    v ≫ simplicialCorrespondenceProjection p = SSet.const (stdSimplex.obj₀Equiv.symm i) ↔
      discreteSimplicialIntervalEndpoint (p.obj (coherentNerveVertexEquiv M (SSet.yonedaEquiv v))) =
        i := by
  rw [← SSet.yonedaEquiv.injective.eq_iff, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
    simplicialCorrespondenceProjection_vertex, stdSimplex.obj₀Equiv.symm.injective.eq_iff]

private theorem nativeEdge_projects_forward {M : SmallSimplicialCategory.{u}}
    (p : M ⟶ discreteSimplicialInterval.{u}) {b c : M}
    (hb : discreteSimplicialIntervalEndpoint (p.obj b) = 0)
    (hc : discreteSimplicialIntervalEndpoint (p.obj c) = 1)
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :
    (coherentNerveEdgeOfPoint u).val ≫ simplicialCorrespondenceProjection p = 𝟙 _ := by
  let e := coherentNerveEdgeOfPoint u
  let q := simplicialCorrespondenceProjection p
  have h₀ := (vertex_projects_iff p (stdSimplex.δ (1 : Fin 2) ≫ e.val) 0).2
    ((congrArg (fun x ↦ discreteSimplicialIntervalEndpoint (p.obj x)) e.property.1).trans hb)
  have h₁ := (vertex_projects_iff p (stdSimplex.δ (0 : Fin 2) ≫ e.val) 1).2
    ((congrArg (fun x ↦ discreteSimplicialIntervalEndpoint (p.obj x)) e.property.2).trans hc)
  rcases stdSimplex_one_edge_eq_id_or_const (e.val ≫ q) with h | ⟨i, h⟩
  · exact h
  · have hSame : (stdSimplex.δ (1 : Fin 2) ≫ e.val) ≫ q =
        (stdSimplex.δ (0 : Fin 2) ≫ e.val) ≫ q := by
      simp only [Category.assoc, h, SSet.comp_const]
    rw [h₀, h₁] at hSame
    have hVertices := congrArg SSet.yonedaEquiv hSame
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hVertices
    exact ((by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective hVertices)).elim

/-- HTT Proposition 5.2.4.4. The coherent nerve of a fibrant simplicial
correspondence is Cartesian exactly when every target object is represented
by postcomposition with an arrow from the initial fiber. -/
theorem isCartesianFibration_simplicialCorrespondenceProjection_iff
    {M : SmallSimplicialCategory.{u}} (p : M ⟶ discreteSimplicialInterval.{u})
    (hM : ∀ x y : M, (x ⟶[SSet.{u}] y).KanComplex) :
    IsCartesianFibration (simplicialCorrespondenceProjection p) ↔
      ∀ y : M, discreteSimplicialIntervalEndpoint (p.obj y) = 1 →
        ∃ x : M, discreteSimplicialIntervalEndpoint (p.obj x) = 0 ∧
          ∃ u : 𝟙_ SSet.{u} ⟶ (x ⟶[SSet.{u}] y),
            ∀ a : M, discreteSimplicialIntervalEndpoint (p.obj a) = 0 →
              HasSimplicialHomotopyInverse (simplicialCorrespondencePostcompose a u) := by
  let q := simplicialCorrespondenceProjection p
  let E := coherentNerveVertexEquiv M
  let := simplicialCorrespondenceProjection_innerFibration p hM
  constructor
  · intro h y hy
    let v : (Δ[0] : SSet.{u}) ⟶ simplicialNerveFunctor.obj M := SSet.const (E.symm y)
    have hv : E (SSet.yonedaEquiv v) = y := by
      rw [show v = SSet.const (E.symm y) from rfl, SSet.yonedaEquiv_const]
      exact Equiv.apply_symm_apply E y
    have hyv : v ≫ q = stdSimplex.δ (0 : Fin 2) ≫ 𝟙 Δ[1] := by
      rw [Category.comp_id, stdSimplex.δ_zero_eq_const]
      exact (vertex_projects_iff p v 1).2 (by rwa [hv])
    obtain ⟨f, ht, hf, hcart⟩ := h.2 _ _ hyv
    let x := E (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f))
    have hx : discreteSimplicialIntervalEndpoint (p.obj x) = 0 := by
      apply (vertex_projects_iff p (stdSimplex.δ (1 : Fin 2) ≫ f) 0).1
      rw [Category.assoc, hf, Category.comp_id, stdSimplex.δ_one_eq_const]
    let e : CoherentNerveEdge x y := ⟨f, rfl, by rw [← ht] at hv; exact hv⟩
    let u := (SSet.unitHomEquiv _).symm (coherentNerveEdgeEquiv x y e)
    have hu : coherentNerveEdgeOfPoint u = e := by
      rw [coherentNerveEdgeOfPoint_eq]
      simp [u]
    refine ⟨x, hx, u, (nativeEdge_cartesian_iff p hM hx hy u).1 ?_⟩
    rwa [hu]
  · intro h
    refine ⟨inferInstance, fun e v hv ↦ ?_⟩
    rcases stdSimplex_one_edge_eq_id_or_const e with rfl | ⟨i, rfl⟩
    · let y := E (SSet.yonedaEquiv v)
      have hy : discreteSimplicialIntervalEndpoint (p.obj y) = 1 := by
        apply (vertex_projects_iff p v 1).1
        rwa [Category.comp_id, stdSimplex.δ_zero_eq_const] at hv
      obtain ⟨x, hx, u, hu⟩ := h y hy
      let e' := coherentNerveEdgeOfPoint u
      refine ⟨e'.val, ?_, nativeEdge_projects_forward p hx hy u,
        (nativeEdge_cartesian_iff p hM hx hy u).2 hu⟩
      apply SSet.yonedaEquiv.injective
      exact E.injective e'.property.2
    · let z := SSet.yonedaEquiv v
      refine ⟨SSet.const z, ?_, ?_, isPCartesianEdge_const q z⟩
      · rw [SSet.comp_const, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
      · rw [SSet.const_comp]
        have hz := congrArg SSet.yonedaEquiv (hv.trans (SSet.comp_const _ _))
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at hz
        exact congrArg SSet.const hz

end

end HigherToposTheory
