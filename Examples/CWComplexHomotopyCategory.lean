module

import HigherToposTheory.Chapter1.CWComplexHomotopyCategory
import HigherToposTheory.Chapter1.RealizedBooleanCube
import HigherToposTheory.Chapter1.RealizedOpenCells
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Separation.Connected

/-!
# Witnesses for the homotopy category of CW complexes (HTT Example 1.1.3.3)

Concrete positive and negative witnesses in `H = HomotopyCategoryOfSpaces.{0}`:
* Distinct continuous maps on the realized 1-simplex `|Δ[1]|` (identity vs constant)
  that represent the **same** morphism in `H`.
* Distinct continuous maps on `S⁰` (`Bool`) (`id`, `not`, `const false`) that represent
  **distinct** morphisms in `H`, and under `homEquivHomotopyClasses` and
  `toGeometricHomotopyCategoryFunctor`.
* Non-homeomorphic CW complexes (`|Δ[1]|` and `*`) that are isomorphic in `H`.
* Non-isomorphic CW complexes (`Bool` vs `*`, and `Bool` vs the realized circle `|∂Δ[2]|`).
* A map between CW complexes (`const false : Bool → Bool`) that is NOT an isomorphism in `H`.
-/

open CategoryTheory Convexity HigherToposTheory HigherToposTheory.CWComplexHomotopyCategory
open SSet Topology
open scoped Simplicial ContinuousMap unitInterval

namespace CWComplexHomotopyCategoryExamples

/-- The two vertices of the realized 1-simplex `|Δ[1]|`. -/
private noncomputable def delta1Vertex (i : Fin 2) : |(Δ[1] : SSet.{0})| :=
  ⦋1⦌.toTopHomeo.symm (StdSimplex.single i)

private theorem delta1Vertex_zero_ne_one : delta1Vertex 0 ≠ delta1Vertex 1 := by
  intro h
  have h' : (StdSimplex.single (0 : Fin 2) : StdSimplex ℝ (Fin 2)) = StdSimplex.single 1 :=
    ⦋1⦌.toTopHomeo.symm.injective h
  have h0 : (StdSimplex.single (0 : Fin 2) : StdSimplex ℝ (Fin 2)).weights 0 =
      (StdSimplex.single (1 : Fin 2) : StdSimplex ℝ (Fin 2)).weights 0 :=
    congrArg (fun w : StdSimplex ℝ (Fin 2) ↦ w.weights 0) h'
  simp [StdSimplex.single] at h0

/-- Convex interpolation of two points in `StdSimplex ℝ (Fin 2)`. -/
private noncomputable def simplexSegment (v w : StdSimplex ℝ (Fin 2)) (t : I) :
    StdSimplex ℝ (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm fun i : Fin 2 ↦
    (1 - (t : ℝ)) * v.weights i + (t : ℝ) * w.weights i
  nonneg i := by
    change 0 ≤ (1 - (t : ℝ)) * v.weights i + (t : ℝ) * w.weights i
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (v.nonneg i))
      (mul_nonneg t.2.1 (w.nonneg i))
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    change ((1 - (t : ℝ)) * v.weights 0 + (t : ℝ) * w.weights 0) +
      ((1 - (t : ℝ)) * v.weights 1 + (t : ℝ) * w.weights 1) = 1
    have hv : v.weights 0 + v.weights 1 = 1 := by
      have h := v.total_of_fintype
      rwa [Fin.sum_univ_two] at h
    have hw : w.weights 0 + w.weights 1 = 1 := by
      have h := w.total_of_fintype
      rwa [Fin.sum_univ_two] at h
    linear_combination (1 - (t : ℝ)) * hv + (t : ℝ) * hw

/-- Linear contraction of `|Δ[1]|` onto vertex 0. -/
private noncomputable def delta1Contract :
    (ContinuousMap.id |(Δ[1] : SSet.{0})|).Homotopy
      (ContinuousMap.const |(Δ[1] : SSet.{0})| (delta1Vertex 0)) where
  toFun p := ⦋1⦌.toTopHomeo.symm (simplexSegment (⦋1⦌.toTopHomeo p.2) (StdSimplex.single 0) p.1)
  continuous_toFun := by
    refine ⦋1⦌.toTopHomeo.symm.continuous.comp ?_
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 2)).continuous_iff]
    refine continuous_pi fun i ↦ ?_
    change Continuous fun p : I × |(Δ[1] : SSet.{0})| ↦
      (1 - (p.1 : ℝ)) * (⦋1⦌.toTopHomeo p.2).weights i +
        (p.1 : ℝ) * (StdSimplex.single (0 : Fin 2) : StdSimplex ℝ (Fin 2)).weights i
    have hw : Continuous fun p : I × |(Δ[1] : SSet.{0})| ↦ (⦋1⦌.toTopHomeo p.2).weights i :=
      (StdSimplex.continuous_weights_apply ℝ i).comp (⦋1⦌.toTopHomeo.continuous.comp continuous_snd)
    have ht : Continuous fun p : I × |(Δ[1] : SSet.{0})| ↦ (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ht).mul hw).add (ht.mul continuous_const)
  map_zero_left x := by
    change ⦋1⦌.toTopHomeo.symm (simplexSegment (⦋1⦌.toTopHomeo x) (StdSimplex.single 0) 0) = x
    have hseg : simplexSegment (⦋1⦌.toTopHomeo x) (StdSimplex.single 0) 0 = ⦋1⦌.toTopHomeo x := by
      apply StdSimplex.ext
      ext i
      change (1 - (0 : ℝ)) * (⦋1⦌.toTopHomeo x).weights i +
        (0 : ℝ) * (StdSimplex.single (0 : Fin 2) : StdSimplex ℝ (Fin 2)).weights i = _
      ring
    rw [hseg, ⦋1⦌.toTopHomeo.symm_apply_apply]
  map_one_left x := by
    change ⦋1⦌.toTopHomeo.symm (simplexSegment (⦋1⦌.toTopHomeo x) (StdSimplex.single 0) 1) =
      delta1Vertex 0
    congr 1
    apply StdSimplex.ext
    ext i
    change (1 - (1 : ℝ)) * (⦋1⦌.toTopHomeo x).weights i +
      (1 : ℝ) * (StdSimplex.single (0 : Fin 2) : StdSimplex ℝ (Fin 2)).weights i = _
    ring

/-- Positive witness: `id` and `const v₀` on `|Δ[1]|` are distinct continuous maps,
yet represent the exact same morphism in `H`. -/
example :
    ContinuousMap.id |(Δ[1] : SSet.{0})| ≠
      ContinuousMap.const |(Δ[1] : SSet.{0})| (delta1Vertex 0) ∧
    homClass (X := ofRealization (Δ[1] : SSet.{0})) (Y := ofRealization (Δ[1] : SSet.{0}))
      (ContinuousMap.id _) =
    homClass (X := ofRealization (Δ[1] : SSet.{0})) (Y := ofRealization (Δ[1] : SSet.{0}))
      (ContinuousMap.const _ (delta1Vertex 0)) := by
  refine ⟨fun h ↦ delta1Vertex_zero_ne_one (DFunLike.congr_fun h (delta1Vertex 1)).symm, ?_⟩
  exact (homClass_eq_iff _ _).2 ⟨delta1Contract⟩

/-- Positive witness: `|Δ[1]|` is isomorphic to the point `*` in `H`,
even though `|Δ[1]|` is not homeomorphic to `*`. -/
example :
    Nonempty (ofRealization (Δ[1] : SSet.{0}) ≅ ofCW PUnit.{1}) ∧
    IsEmpty (|(Δ[1] : SSet.{0})| ≃ₜ PUnit.{1}) := by
  constructor
  · let f : C(|(Δ[1] : SSet.{0})|, PUnit.{1}) := ContinuousMap.const _ PUnit.unit
    let g : C(PUnit.{1}, |(Δ[1] : SSet.{0})|) := ContinuousMap.const _ (delta1Vertex 0)
    have hfg : (g.comp f).Homotopic (ContinuousMap.id _) := ⟨delta1Contract.symm⟩
    have hgf : (f.comp g).Homotopic (ContinuousMap.id _) :=
      ContinuousMap.Homotopic.refl (ContinuousMap.id PUnit.{1})
    have : IsIso (homClass (X := ofRealization (Δ[1] : SSet.{0})) (Y := ofCW PUnit.{1}) f) :=
      (isIso_homClass_iff_homotopyEquiv
        (X := ofRealization (Δ[1] : SSet.{0})) (Y := ofCW PUnit.{1}) f).2
        ⟨⟨f, g, hfg, hgf⟩, rfl⟩
    exact ⟨asIso (homClass (X := ofRealization (Δ[1] : SSet.{0})) (Y := ofCW PUnit.{1}) f)⟩
  · exact ⟨fun e ↦ delta1Vertex_zero_ne_one (e.injective (Subsingleton.elim _ _))⟩

/-- A continuous path in a discrete space is constant. -/
private theorem eq_of_joined_discrete {Y : Type} [TopologicalSpace Y] [DiscreteTopology Y]
    {a b : Y} (h : Joined a b) : a = b := by
  obtain ⟨p⟩ := h
  have hclopen : IsClopen (p ⁻¹' {a}) :=
    ⟨(isClosed_discrete {a}).preimage p.continuous, (isOpen_discrete {a}).preimage p.continuous⟩
  have hne : (p ⁻¹' {a}).Nonempty := ⟨0, p.source⟩
  have huniv : p ⁻¹' {a} = Set.univ := hclopen.eq_univ hne
  have h1 : (1 : I) ∈ p ⁻¹' {a} := by rw [huniv]; exact Set.mem_univ _
  exact (p.target.symm.trans h1).symm

/-- A homotopy into a discrete space must be constant in time. -/
private theorem eq_of_homotopic_discrete {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [DiscreteTopology Y] {f g : C(X, Y)} (h : f.Homotopic g) :
    f = g := by
  obtain ⟨H⟩ := h
  ext x
  exact eq_of_joined_discrete ⟨{
    toFun t := H (t, x)
    continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
    source' := H.map_zero_left x
    target' := H.map_one_left x }⟩

/-- Negative witness: `const false` and `const true` from `*` to `S⁰` (`Bool`) represent
distinct morphisms in `H`, and remain distinct in `GeometricHomotopyCategory`. -/
example :
    let c₀ : C(PUnit.{1}, Bool) := ContinuousMap.const _ false
    let c₁ : C(PUnit.{1}, Bool) := ContinuousMap.const _ true
    homClass (X := ofCW PUnit.{1}) (Y := ofCW Bool) c₀ ≠
      homClass (X := ofCW PUnit.{1}) (Y := ofCW Bool) c₁ ∧
    toGeometricHomotopyCategoryFunctor.map (homClass (X := ofCW PUnit.{1}) (Y := ofCW Bool) c₀) ≠
      toGeometricHomotopyCategoryFunctor.map (homClass (X := ofCW PUnit.{1}) (Y := ofCW Bool) c₁) := by
  intro c₀ c₁
  have hne : homClass (X := ofCW PUnit.{1}) (Y := ofCW Bool) c₀ ≠
      homClass (X := ofCW PUnit.{1}) (Y := ofCW Bool) c₁ := by
    intro h
    have hHom : c₀.Homotopic c₁ := (homClass_eq_iff (X := ofCW PUnit.{1}) (Y := ofCW Bool) c₀ c₁).1 h
    have hEq := eq_of_homotopic_discrete hHom
    exact Bool.false_ne_true (DFunLike.congr_fun hEq PUnit.unit)
  refine ⟨hne, fun h ↦ hne ?_⟩
  exact homotopyCategoryOfSpacesEquivGeometric.{0}.fullyFaithfulFunctor.map_injective h

/-- Negative witness: on `S⁰` (`Bool`), `id` and `Bool.not` are distinct isomorphisms in `H`,
while `const false` is NOT an isomorphism in `H`. -/
example :
    let swap : C(Bool, Bool) := ⟨Bool.not, continuous_of_discreteTopology⟩
    let c₀ : C(Bool, Bool) := ContinuousMap.const _ false
    IsIso (homClass (X := ofCW Bool) (Y := ofCW Bool) swap) ∧
    homClass (X := ofCW Bool) (Y := ofCW Bool) (ContinuousMap.id Bool) ≠
      homClass (X := ofCW Bool) (Y := ofCW Bool) swap ∧
    homEquivHomotopyClasses (ofCW Bool) (ofCW Bool)
        (homClass (X := ofCW Bool) (Y := ofCW Bool) (ContinuousMap.id Bool)) ≠
      homEquivHomotopyClasses (ofCW Bool) (ofCW Bool)
        (homClass (X := ofCW Bool) (Y := ofCW Bool) swap) ∧
    ¬ IsIso (homClass (X := ofCW Bool) (Y := ofCW Bool) c₀) := by
  intro swap c₀
  have hswapIso : IsIso (homClass (X := ofCW Bool) (Y := ofCW Bool) swap) := by
    refine (isIso_homClass_iff_homotopyEquiv (X := ofCW Bool) (Y := ofCW Bool) swap).2
      ⟨⟨swap, swap, ?_, ?_⟩, rfl⟩
    · have h : swap.comp swap = ContinuousMap.id Bool := ContinuousMap.ext fun b ↦ Bool.not_not b
      change (swap.comp swap).Homotopic (ContinuousMap.id Bool)
      rw [h]
    · have h : swap.comp swap = ContinuousMap.id Bool := ContinuousMap.ext fun b ↦ Bool.not_not b
      change (swap.comp swap).Homotopic (ContinuousMap.id Bool)
      rw [h]
  have hne : homClass (X := ofCW Bool) (Y := ofCW Bool) (ContinuousMap.id Bool) ≠
      homClass (X := ofCW Bool) (Y := ofCW Bool) swap := by
    intro h
    have hHom : (ContinuousMap.id Bool).Homotopic swap :=
      (homClass_eq_iff (X := ofCW Bool) (Y := ofCW Bool) (ContinuousMap.id Bool) swap).1 h
    have hEq := eq_of_homotopic_discrete hHom
    exact Bool.false_ne_true (DFunLike.congr_fun hEq false)
  refine ⟨hswapIso, hne, fun h ↦ hne ((homEquivHomotopyClasses _ _).injective h), ?_⟩
  intro hiso
  obtain ⟨e, he⟩ := (isIso_homClass_iff_homotopyEquiv (X := ofCW Bool) (Y := ofCW Bool) c₀).1 hiso
  have hEq : (e.toFun.comp e.invFun : C(Bool, Bool)) = ContinuousMap.id Bool :=
    eq_of_homotopic_discrete (X := Bool) (Y := Bool) e.right_inv
  have htrue : c₀ (e.invFun true) = true := by
    rw [← he]
    exact DFunLike.congr_fun hEq true
  exact Bool.false_ne_true htrue

/-- Negative witness: `S⁰` (`Bool`) is not isomorphic in `H` to `*` (`PUnit`). -/
example :
    ¬ Nonempty (ofCW Bool ≅ ofCW PUnit.{1}) := by
  rintro ⟨i⟩
  obtain ⟨e⟩ := (cwTopologicalCategory.nonempty_iso_iff_homotopyEquiv
    (cwTopologicalCategory.of Bool) (cwTopologicalCategory.of PUnit.{1})).1 ⟨i⟩
  have hEq : (e.invFun.comp e.toFun : C(Bool, Bool)) = ContinuousMap.id Bool :=
    eq_of_homotopic_discrete (X := Bool) (Y := Bool) e.left_inv
  have h0 : e.invFun (e.toFun false) = false := DFunLike.congr_fun hEq false
  have h1 : e.invFun (e.toFun true) = true := DFunLike.congr_fun hEq true
  have hs : e.toFun false = e.toFun true := Subsingleton.elim (α := PUnit.{1}) _ _
  exact Bool.false_ne_true (h0.symm.trans ((congrArg e.invFun hs).trans h1))

private def predOfNeFin3 (k j : Fin 3) : Fin 2 :=
  match k, j with
  | 0, 1 => 0
  | 0, 2 => 1
  | 1, 0 => 0
  | 1, 2 => 1
  | 2, 0 => 0
  | 2, 1 => 1
  | _, _ => 0

private theorem predOfNeFin3_mono (k : Fin 3) {a b : Fin 3} (ha : a ≠ k) (hb : b ≠ k)
    (hab : a ≤ b) : predOfNeFin3 k a ≤ predOfNeFin3 k b := by
  fin_cases k <;> fin_cases a <;> fin_cases b <;> simp_all [predOfNeFin3]

private theorem succAbove_predOfNeFin3 (k j : Fin 3) (hj : j ≠ k) :
    k.succAbove (predOfNeFin3 k j) = j := by
  fin_cases k <;> fin_cases j <;> simp_all [predOfNeFin3, Fin.succAbove]

/-- The realized circle `|∂Δ[2]|` is path-connected. -/
private theorem pathConnected_realizedBoundaryTwo :
    PathConnectedSpace |(SSet.boundary.{0} 2 : SSet.{0})| := by
  let S : SSet.{0} := SSet.boundary.{0} 2
  have hEdge (k : Fin 3) (v w : StdSimplex ℝ (Fin 2)) :
      Joined (toTop.map (SSet.boundary.ι k) (⦋1⦌.toTopHomeo.symm v))
        (toTop.map (SSet.boundary.ι k) (⦋1⦌.toTopHomeo.symm w)) := by
    let seg : Path (⦋1⦌.toTopHomeo.symm v) (⦋1⦌.toTopHomeo.symm w) :=
      { toFun t := ⦋1⦌.toTopHomeo.symm (simplexSegment v w t)
        continuous_toFun := by
          refine ⦋1⦌.toTopHomeo.symm.continuous.comp ?_
          rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 2)).continuous_iff]
          refine continuous_pi fun i ↦ ?_
          exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            (continuous_subtype_val.mul continuous_const)
        source' := by
          congr 1; apply StdSimplex.ext; ext i
          change (1 - (0 : ℝ)) * v.weights i + (0 : ℝ) * w.weights i = v.weights i
          ring
        target' := by
          congr 1; apply StdSimplex.ext; ext i
          change (1 - (1 : ℝ)) * v.weights i + (1 : ℝ) * w.weights i = w.weights i
          ring }
    exact ⟨seg.map (toTop.map (SSet.boundary.ι k)).hom.continuous⟩
  let base : |S| := toTop.map (SSet.boundary.ι (2 : Fin 3)) (⦋1⦌.toTopHomeo.symm (StdSimplex.single 0))
  have hv12 : toTop.map (SSet.boundary.ι (2 : Fin 3)) (⦋1⦌.toTopHomeo.symm (StdSimplex.single 1)) =
      toTop.map (SSet.boundary.ι (0 : Fin 3)) (⦋1⦌.toTopHomeo.symm (StdSimplex.single 0)) := by
    apply RealizedBooleanCube.injective_realization (SSet.boundary.{0} 2).ι
    rw [← toTop.map_comp_apply, ← toTop.map_comp_apply, SSet.boundary.ι_ι, SSet.boundary.ι_ι]
    apply ⦋2⦌.toTopHomeo.injective
    change ⦋2⦌.toTopHomeo (toTop.map (SSet.stdSimplex.map (SimplexCategory.δ 2)) _) =
      ⦋2⦌.toTopHomeo (toTop.map (SSet.stdSimplex.map (SimplexCategory.δ 0)) _)
    rw [SimplexCategory.toTopHomeo_naturality_apply, SimplexCategory.toTopHomeo_naturality_apply,
      Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
    simp only [StdSimplex.map_single]
    congr 1
  have hv01 : toTop.map (SSet.boundary.ι (2 : Fin 3)) (⦋1⦌.toTopHomeo.symm (StdSimplex.single 0)) =
      toTop.map (SSet.boundary.ι (1 : Fin 3)) (⦋1⦌.toTopHomeo.symm (StdSimplex.single 0)) := by
    apply RealizedBooleanCube.injective_realization (SSet.boundary.{0} 2).ι
    rw [← toTop.map_comp_apply, ← toTop.map_comp_apply, SSet.boundary.ι_ι, SSet.boundary.ι_ι]
    apply ⦋2⦌.toTopHomeo.injective
    change ⦋2⦌.toTopHomeo (toTop.map (SSet.stdSimplex.map (SimplexCategory.δ 2)) _) =
      ⦋2⦌.toTopHomeo (toTop.map (SSet.stdSimplex.map (SimplexCategory.δ 1)) _)
    rw [SimplexCategory.toTopHomeo_naturality_apply, SimplexCategory.toTopHomeo_naturality_apply,
      Homeomorph.apply_symm_apply]
    simp only [StdSimplex.map_single]
    congr 1
  have hJoinFace (k : Fin 3) (w : StdSimplex ℝ (Fin 2)) :
      Joined base (toTop.map (SSet.boundary.ι k) (⦋1⦌.toTopHomeo.symm w)) := by
    fin_cases k
    · exact (hEdge 2 (StdSimplex.single 0) (StdSimplex.single 1)).trans
        (by rw [hv12]; exact hEdge 0 (StdSimplex.single 0) w)
    · change Joined (toTop.map (SSet.boundary.ι (2 : Fin 3)) (⦋1⦌.toTopHomeo.symm (StdSimplex.single 0))) _
      rw [hv01]
      exact hEdge 1 (StdSimplex.single 0) w
    · exact hEdge 2 (StdSimplex.single 0) w
  refine ⟨⟨base⟩, fun x y ↦ ?_⟩
  suffices hBase : ∀ z : |S|, Joined base z from (hBase x).symm.trans (hBase y)
  intro z
  obtain ⟨d, x, w, rfl⟩ := exists_realizationPoint z
  obtain ⟨k, hk⟩ := (SSet.mem_boundary_iff_notMem_range x.val).1 x.property
  let g := (stdSimplex.objEquiv x.val).toOrderHom
  have hne : ∀ i : Fin (d + 1), g i ≠ k := fun i he ↦ hk ⟨i, he⟩
  let f : ⦋d⦌ ⟶ ⦋1⦌ :=
    SimplexCategory.Hom.mk ⟨fun i ↦ predOfNeFin3 k (g i),
      fun _ _ hij ↦ predOfNeFin3_mono k (hne _) (hne _) (g.monotone hij)⟩
  have hpt : realizationPoint x w =
      toTop.map (SSet.boundary.ι k) (⦋1⦌.toTopHomeo.symm (w.map f.toOrderHom)) := by
    apply RealizedBooleanCube.injective_realization (SSet.boundary.{0} 2).ι
    rw [realizationPoint_naturality, ← toTop.map_comp_apply, SSet.boundary.ι_ι]
    apply ⦋2⦌.toTopHomeo.injective
    change ⦋2⦌.toTopHomeo (realizationPoint x.val w) =
      ⦋2⦌.toTopHomeo (toTop.map (SSet.stdSimplex.map (SimplexCategory.δ k)) _)
    rw [realizationPoint_stdSimplex, SimplexCategory.toTopHomeo_naturality_apply,
      Homeomorph.apply_symm_apply, ← StdSimplex.map_comp]
    exact congrArg (w.map ·) (funext fun i ↦ (succAbove_predOfNeFin3 k (g i) (hne i)).symm)
  rw [hpt]
  exact hJoinFace k (w.map f.toOrderHom)

/-- Negative witness: `S⁰` (`Bool`) and `S¹` (`|∂Δ[2]|`) are not isomorphic in `H`. -/
example :
    ¬ Nonempty (ofCW Bool ≅ ofRealization (SSet.boundary.{0} 2 : SSet.{0})) := by
  rintro ⟨i⟩
  obtain ⟨e⟩ := (cwTopologicalCategory.nonempty_iso_iff_homotopyEquiv
    (cwTopologicalCategory.of Bool)
    (ofRealization (SSet.boundary.{0} 2 : SSet.{0}))).1 ⟨i⟩
  have hPC : PathConnectedSpace |(SSet.boundary.{0} 2 : SSet.{0})| := pathConnected_realizedBoundaryTwo
  have hEq : (e.invFun.comp e.toFun : C(Bool, Bool)) = ContinuousMap.id Bool :=
    eq_of_homotopic_discrete (X := Bool) (Y := Bool) e.left_inv
  have hjoin : Joined (e.toFun false) (e.toFun true) := hPC.joined _ _
  have hjoinBool : Joined (X := Bool) (e.invFun (e.toFun false)) (e.invFun (e.toFun true)) :=
    hjoin.map e.invFun.continuous
  have hfalse : e.invFun (e.toFun false) = false := DFunLike.congr_fun hEq false
  have htrue : e.invFun (e.toFun true) = true := DFunLike.congr_fun hEq true
  rw [hfalse, htrue] at hjoinBool
  exact Bool.false_ne_true (eq_of_joined_discrete (Y := Bool) hjoinBool)

end CWComplexHomotopyCategoryExamples
