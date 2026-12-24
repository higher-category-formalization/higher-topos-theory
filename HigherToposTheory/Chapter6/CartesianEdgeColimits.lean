module

public import HigherToposTheory.Chapter2.LocallyCartesianFibrations
public import HigherToposTheory.Chapter4.FullKappaSmallColimitPreservation
public import HigherToposTheory.Chapter6.UniversalColimitsLocalization
public import HigherToposTheory.Chapter4.CofinalKanComplex
import all HigherToposTheory.Chapter4.WeaklyContractibleColimits
import all HigherToposTheory.Chapter1.SimplicialJoin
import all HigherToposTheory.Chapter6.UniversalColimitsLocalization
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# Colimits of Cartesian edges

Let `p : O ⟶ S` be an inner fibration of quasicategories, and let `E ⊆ O` be the simplicial subset
of the simplices all of whose edges are `p`-Cartesian (`cartesianEdgeSubcomplex p`). This module
gives conditions under which `E` has small colimits and `E ⊆ O` preserves them. It is used for
[HTT Theorem 6.1.3.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=566) (printed p. 548),
where `p` is the target evaluation `Fun(Δ¹, X) ⟶ X`.

There are two conditions on a simplicial set `K`.

* `DetectsCartesianOnLegs p K`: a map out of a colimit of shape `K` is Cartesian if its composites
  with the legs are.
* `HasCartesianColimitLegs p K`: if the base of a colimit cone of shape `K` has Cartesian edges, so
  does the whole cone.

Suppose that `O` has `κ`-small colimits, that the first condition holds for all `κ`-small `K`, and
that the second holds for `K = Λ²₀`. Then

* `isKappaClosed_cartesianEdges`: `E` has `κ`-small colimits;
* `isColimitDiagram_comp_cartesianEdges_ι`: the inclusion `E ⊆ O` preserves them;
* `hasCartesianColimitLegs_of_pushouts`: the second condition holds for all `κ`-small `K`.

By the first condition, a cone in `E` which is a colimit cone in `O` is a colimit cone in `E`
(`isColimitDiagram_of_comp_ι`). A leg of a coproduct is a pushout of a map out of an initial
object, so the second condition holds for discrete `K` (`hasCartesianColimitLegs_discrete`). Then
HTT Propositions 4.4.2.6 and 4.4.2.7 apply to `E` and to the inclusion.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

namespace CartesianEdgeColimits

/-! ### Mixed edges and triangles of a join -/

/-- The edge of `K ⋆ L` from a vertex of `K` to a vertex of `L`. -/
def mixedEdge {K L : SSet.{u}} (x : K _⦋0⦌) (y : L _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ simplicialJoin K L :=
  (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map (SSet.const x ×ₘ SSet.const y)

theorem mixedEdge_map {K L K' L' : SSet.{u}} (f : K ⟶ K') (g : L ⟶ L') (x : K _⦋0⦌)
    (y : L _⦋0⦌) :
    mixedEdge x y ≫ simplicialJoinBifunctor.map (f ×ₘ g) =
      mixedEdge (f.app _ x) (g.app _ y) := by
  rw [mixedEdge, mixedEdge, Category.assoc, ← Functor.map_comp, prod_comp, SSet.const_comp,
    SSet.const_comp]

theorem mixedEdge_source {K L : SSet.{u}} (x : K _⦋0⦌) (y : L _⦋0⦌) :
    stdSimplex.δ (1 : Fin 2) ≫ mixedEdge x y = SSet.const x ≫ simplicialJoinInl K L := by
  have h : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInl _ _ := by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
    change stdSimplex.map _ = _
    congr 1
    decide
  rw [mixedEdge, ← Category.assoc, h, simplicialJoinInl_naturality]

theorem mixedEdge_target {K L : SSet.{u}} (x : K _⦋0⦌) (y : L _⦋0⦌) :
    stdSimplex.δ (0 : Fin 2) ≫ mixedEdge x y = SSet.const y ≫ simplicialJoinInr K L := by
  have h : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInr _ _ := by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
    change stdSimplex.map _ = _
    congr 1
    decide
  rw [mixedEdge, ← Category.assoc, h, simplicialJoinInr_naturality]

/-- The triangle of `K ⋆ L` on an edge of `K` and a vertex of `L`. -/
private def leftTriangle {K L : SSet.{u}} (m : (Δ[1] : SSet.{u}) ⟶ K) (y : L _⦋0⦌) :
    (Δ[2] : SSet.{u}) ⟶ simplicialJoin K L :=
  (simplicialJoinStdIso 1 0).inv ≫ simplicialJoinBifunctor.map (m ×ₘ SSet.const y)

/-- The triangle of `K ⋆ L` on a vertex of `K` and an edge of `L`. -/
private def rightTriangle {K L : SSet.{u}} (x : K _⦋0⦌) (m : (Δ[1] : SSet.{u}) ⟶ L) :
    (Δ[2] : SSet.{u}) ⟶ simplicialJoin K L :=
  (simplicialJoinStdIso 0 1).inv ≫ simplicialJoinBifunctor.map (SSet.const x ×ₘ m)

private theorem face_stdIso_inv_left (i : Fin 2) :
    stdSimplex.δ i.castSucc ≫ (simplicialJoinStdIso.{u} 1 0).inv =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  have h := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ i) (𝟙 ⦋0⦌)
  rw [CategoryTheory.Functor.map_id] at h
  refine Eq.trans ?_ h.symm
  change _ ≫ stdSimplex.map _ = _
  congr 2
  fin_cases i <;> decide

private theorem face_stdIso_inv_right (i : Fin 2) :
    stdSimplex.δ i.succ ≫ (simplicialJoinStdIso.{u} 0 1).inv =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ i) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  have h := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ i)
  rw [CategoryTheory.Functor.map_id] at h
  refine Eq.trans ?_ h.symm
  change _ ≫ stdSimplex.map _ = _
  congr 2
  fin_cases i <;> decide

private theorem point_eq (y : (Δ[0] : SSet.{u}) _⦋0⦌) : y = stdSimplex.obj₀Equiv.symm 0 :=
  stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)

private theorem app_point {A : SSet.{u}} (f : (Δ[0] : SSet.{u}) ⟶ A) :
    f.app _ (stdSimplex.obj₀Equiv.symm 0) = SSet.yonedaEquiv f := by
  rw [← point_eq (SSet.yonedaEquiv (𝟙 _)), ← SSet.yonedaEquiv_comp, Category.id_comp]

private theorem comp_eq_const {A K : SSet.{u}} (f : (Δ[0] : SSet.{u}) ⟶ A) (m : A ⟶ K) :
    f ≫ m = SSet.const (SSet.yonedaEquiv (f ≫ m)) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]

private theorem leftTriangle_castSucc {K L : SSet.{u}} (m : (Δ[1] : SSet.{u}) ⟶ K) (y : L _⦋0⦌)
    (i : Fin 2) :
    stdSimplex.δ i.castSucc ≫ leftTriangle m y =
      mixedEdge (SSet.yonedaEquiv (stdSimplex.δ i ≫ m)) y := by
  rw [leftTriangle, ← Category.assoc, face_stdIso_inv_left, Category.assoc, ← Functor.map_comp,
    prod_comp, Category.id_comp, mixedEdge, ← comp_eq_const]

private theorem leftTriangle_two {K L : SSet.{u}} (m : (Δ[1] : SSet.{u}) ⟶ K) (y : L _⦋0⦌) :
    stdSimplex.δ (2 : Fin 3) ≫ leftTriangle m y = m ≫ simplicialJoinInl K L := by
  have h : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso.{u} 1 0).inv =
      simplicialJoinInl _ _ := by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
    change stdSimplex.map _ = _
    congr 1
    decide
  rw [leftTriangle, ← Category.assoc, h, simplicialJoinInl_naturality]

private theorem rightTriangle_succ {K L : SSet.{u}} (x : K _⦋0⦌) (m : (Δ[1] : SSet.{u}) ⟶ L)
    (i : Fin 2) :
    stdSimplex.δ i.succ ≫ rightTriangle x m =
      mixedEdge x (SSet.yonedaEquiv (stdSimplex.δ i ≫ m)) := by
  rw [rightTriangle, ← Category.assoc, face_stdIso_inv_right, Category.assoc, ← Functor.map_comp,
    prod_comp, Category.id_comp, mixedEdge, ← comp_eq_const]

private theorem rightTriangle_zero {K L : SSet.{u}} (x : K _⦋0⦌) (m : (Δ[1] : SSet.{u}) ⟶ L) :
    stdSimplex.δ (0 : Fin 3) ≫ rightTriangle x m = m ≫ simplicialJoinInr K L := by
  have h : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso.{u} 0 1).inv =
      simplicialJoinInr _ _ := by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
    change stdSimplex.map _ = _
    congr 1
    decide
  rw [rightTriangle, ← Category.assoc, h, simplicialJoinInr_naturality]

/-- Every edge of a join lies in one of the factors or is mixed. -/
theorem join_edge_cases {K L : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ simplicialJoin K L) :
    (∃ a : (Δ[1] : SSet.{u}) ⟶ K, a ≫ simplicialJoinInl K L = e) ∨
      (∃ b : (Δ[1] : SSet.{u}) ⟶ L, b ≫ simplicialJoinInr K L = e) ∨
        ∃ (x : K _⦋0⦌) (y : L _⦋0⦌), mixedEdge x y = e := by
  rcases simplicialJoin_edge_cases (SSet.yonedaEquiv e) with ⟨a, ha⟩ | ⟨b, hb⟩ | ⟨x, y, h⟩
  · refine Or.inl ⟨SSet.yonedaEquiv.symm a, SSet.yonedaEquiv.injective ?_⟩
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact ha
  · refine Or.inr (Or.inl ⟨SSet.yonedaEquiv.symm b, SSet.yonedaEquiv.injective ?_⟩)
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hb
  · exact Or.inr (Or.inr ⟨x, y, SSet.yonedaEquiv.injective h⟩)

/-! ### Colimit cones and joins with simplices -/

/-- The cone over one end of `K ⋆ Δ¹`, with source written as a join. -/
abbrev intervalCone (K : SSet.{u}) (i : Fin 2) :
    simplicialJoin K (Δ[0] : SSet.{u}) ⟶ simplicialJoin K (Δ[1] : SSet.{u}) :=
  joinIntervalConeInclusion K i

private theorem interval_base {K C : SSet.{u}} (q : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ C)
    (i : Fin 2) :
    simplicialJoinInl K Δ[0] ≫ intervalCone K i ≫ q =
      simplicialJoinInl K Δ[1] ≫ q :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) (joinIntervalConeInclusion_base K i))

/-- The edge of an undercategory corresponding to a map out of `K ⋆ Δ¹`. -/
private theorem intervalEdge_vertex {K C : SSet.{u}} {d : K ⟶ C}
    (q : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ C) (hq : simplicialJoinInl K Δ[1] ≫ q = d)
    (i : Fin 2) :
    SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ (simplicialUndercategoryHomEquiv d Δ[1]).symm ⟨q, hq⟩) =
      (simplicialUndercategoryVertexEquiv d).symm ⟨intervalCone K i ≫ q,
        (interval_base q i).trans hq⟩ := by
  apply (simplicialUndercategoryVertexEquiv d).injective
  apply Subtype.ext
  rw [coneVertex_joinInterval, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

/-- Two maps of cones over the same diagram into a common cone, the first one with a colimit
cone as its source. The first map factors through the second one up to a triangle of cone
points. -/
theorem exists_apexTriangle {K C : SSet.{u}} [C.Quasicategory]
    (β θ : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ C)
    (h₁ : intervalCone K 1 ≫ β = intervalCone K 1 ≫ θ)
    (hβ : IsColimitDiagram (intervalCone K 0 ≫ β)) :
    ∃ (φ : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ C) (σ : (Δ[2] : SSet.{u}) ⟶ C),
      intervalCone K 0 ≫ φ = intervalCone K 0 ≫ β ∧
      intervalCone K 1 ≫ φ = intervalCone K 0 ≫ θ ∧
      stdSimplex.δ (2 : Fin 3) ≫ σ = simplicialJoinInr K Δ[1] ≫ φ ∧
      stdSimplex.δ (0 : Fin 3) ≫ σ = simplicialJoinInr K Δ[1] ≫ θ ∧
      stdSimplex.δ (1 : Fin 3) ≫ σ = simplicialJoinInr K Δ[1] ≫ β := by
  let d := simplicialJoinInl K Δ[1] ≫ β
  have hθ : simplicialJoinInl K Δ[1] ≫ θ = d := by
    exact (interval_base θ 1).symm.trans
      ((congrArg (simplicialJoinInl K Δ[0] ≫ ·) h₁).symm.trans (interval_base β 1))
  let U := simplicialUndercategory d
  let : U.Quasicategory := quasicategory_simplicialUndercategory d
  obtain ⟨φ, hφ₀, hφ₁⟩ := exists_joinInterval_of_isColimitDiagram (d := d)
    (intervalCone K 0 ≫ β) (intervalCone K 0 ≫ θ)
    (interval_base β 0) ((interval_base θ 0).trans hθ) hβ
  have hφ : simplicialJoinInl K Δ[1] ≫ φ = d :=
    (interval_base φ 0).symm.trans
      ((congrArg (simplicialJoinInl K Δ[0] ≫ ·) hφ₀).trans (interval_base β 0))
  let z (q : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ C) (hq : simplicialJoinInl K Δ[1] ≫ q = d) :
      (Δ[1] : SSet.{u}) ⟶ U := (simplicialUndercategoryHomEquiv d Δ[1]).symm ⟨q, hq⟩
  let x : U _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ z β rfl)
  let t : U _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ z θ hθ)
  let b : U _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ z β rfl)
  have hb : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ z θ hθ) = b := by
    refine (intervalEdge_vertex θ hθ 1).trans (Eq.trans ?_ (intervalEdge_vertex β rfl 1).symm)
    exact congrArg _ (Subtype.ext h₁.symm)
  have hx : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ z φ hφ) = x := by
    refine (intervalEdge_vertex φ hφ 0).trans (Eq.trans ?_ (intervalEdge_vertex β rfl 0).symm)
    exact congrArg _ (Subtype.ext hφ₀)
  have ht : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ z φ hφ) = t := by
    refine (intervalEdge_vertex φ hφ 1).trans (Eq.trans ?_ (intervalEdge_vertex θ hθ 0).symm)
    exact congrArg _ (Subtype.ext hφ₁)
  let eβ : Edge x b := Edge.mk (SSet.yonedaEquiv (z β rfl))
    (stdSimplex.yonedaEquiv_δ_comp _ _).symm (stdSimplex.yonedaEquiv_δ_comp _ _).symm
  let eθ : Edge t b := Edge.mk (SSet.yonedaEquiv (z θ hθ))
    (stdSimplex.yonedaEquiv_δ_comp _ _).symm ((stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans hb)
  let eφ : Edge x t := Edge.mk (SSet.yonedaEquiv (z φ hφ))
    ((stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans hx)
    ((stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans ht)
  have hInit : LeanFormalizations.Quasicategories.IsInitial U x := by
    have h : IsInfinityColimit d x := by
      rw [show x = _ from intervalEdge_vertex β rfl 0, isInfinityColimit_iff_isColimitDiagram,
        Equiv.apply_symm_apply]
      exact hβ
    exact h
  have hI := (SimplicialMap.isHInitial_of_isInitial hInit).isInitial_homotopyCategory.some
  obtain ⟨s⟩ :=
    LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    (e := eφ) (f := eθ) (g := eβ) (hI.hom_ext _ _)
  let σ := SSet.yonedaEquiv.symm s.simplex
  have hProj (q : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ C)
      (hq : simplicialJoinInl K Δ[1] ≫ q = d) :
      z q hq ≫ simplicialUndercategoryProjection d = simplicialJoinInr K Δ[1] ≫ q := by
    rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
  refine ⟨φ, σ ≫ simplicialUndercategoryProjection d, hφ₀, hφ₁, ?_, ?_, ?_⟩
  · rw [← hProj φ hφ, ← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, s.d₂]
    exact congrArg (· ≫ simplicialUndercategoryProjection d) (Equiv.symm_apply_apply _ _)
  · rw [← hProj θ hθ, ← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, s.d₀]
    exact congrArg (· ≫ simplicialUndercategoryProjection d) (Equiv.symm_apply_apply _ _)
  · rw [← hProj β rfl, ← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, s.d₁]
    exact congrArg (· ≫ simplicialUndercategoryProjection d) (Equiv.symm_apply_apply _ _)

/-- A cone is a colimit cone exactly when its joins with boundaries extend to joins with
simplices. -/
theorem isColimitDiagram_iff_boundaryExtension {K C : SSet.{u}}
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram c ↔ ∀ (n : ℕ) (f : simplicialJoin K (∂Δ[n + 1] : SSet.{u}) ⟶ C),
      simplicialJoinBifunctor.map (𝟙 K ×ₘ (SSet.const
        (LeanFormalizations.Quasicategories.boundaryFirstVertex n) :
          (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}))) ≫ f = c →
      ∃ g : simplicialJoin K (Δ[n + 1] : SSet.{u}) ⟶ C,
        simplicialJoinBifunctor.map (𝟙 K ×ₘ ∂Δ[n + 1].ι) ≫ g = f := by
  let d := simplicialJoinInl K Δ[0] ≫ c
  have hBase {A B : SSet.{u}} (j : A ⟶ B) (g : simplicialJoin K B ⟶ C) :
      simplicialJoinInl K A ≫ simplicialJoinBifunctor.map (𝟙 K ×ₘ j) ≫ g =
        simplicialJoinInl K B ≫ g := by
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
  have hVertex (n : ℕ) (f : (∂Δ[n + 1] : SSet.{u}) ⟶ simplicialUndercategory d) :
      f.app (op ⦋0⦌) (LeanFormalizations.Quasicategories.boundaryFirstVertex n) =
          (simplicialUndercategoryVertexEquiv d).symm ⟨c, rfl⟩ ↔
        simplicialJoinBifunctor.map (𝟙 K ×ₘ (SSet.const
          (LeanFormalizations.Quasicategories.boundaryFirstVertex n) :
            (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}))) ≫
              (simplicialUndercategoryHomEquiv d _ f).val = c := by
    rw [← simplicialUndercategoryHomEquiv_naturality, Equiv.eq_symm_apply, Subtype.ext_iff,
      simplicialUndercategoryVertexEquiv_apply_val]
    rw [← SSet.yonedaEquiv_const (f.app (op ⦋0⦌) _), Equiv.symm_apply_apply, SSet.const_comp]
  change LeanFormalizations.Quasicategories.IsInitial (simplicialUndercategory d) _ ↔ _
  rw [LeanFormalizations.Quasicategories.isInitial_iff_boundary]
  constructor
  · intro h n f hf
    have hfd : simplicialJoinInl K _ ≫ f = d := by rw [← hBase, hf]
    let z := (simplicialUndercategoryHomEquiv d _).symm ⟨f, hfd⟩
    obtain ⟨g, hg⟩ := h n z ((hVertex n z).2 (by rwa [Equiv.apply_symm_apply]))
    refine ⟨(simplicialUndercategoryHomEquiv d _ g).val, ?_⟩
    rw [← simplicialUndercategoryHomEquiv_naturality, hg, Equiv.apply_symm_apply]
  · intro h n f hf
    obtain ⟨g, hg⟩ := h n _ ((hVertex n f).1 hf)
    have hgd : simplicialJoinInl K _ ≫ g = d := by
      rw [← hBase ∂Δ[n + 1].ι, hg]
      exact (simplicialUndercategoryHomEquiv d _ f).property
    refine ⟨(simplicialUndercategoryHomEquiv d _).symm ⟨g, hgd⟩, ?_⟩
    apply (simplicialUndercategoryHomEquiv d _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply, hg]

/-! ### Maps whose edges are Cartesian -/

/-- Every edge of the source goes to a `p`-Cartesian edge. For `p = arrowEndpoint X 1` this is
`IsCartesianTransformation`. -/
@[expose] def EdgesCartesian {A O S : SSet.{u}} (p : O ⟶ S) (f : A ⟶ O) : Prop :=
  ∀ e : (Δ[1] : SSet.{u}) ⟶ A, IsCartesianEdge p (e ≫ f)

variable {O S : SSet.{u}} {p : O ⟶ S}

theorem EdgesCartesian.precomp {A B : SSet.{u}} {f : B ⟶ O} (hf : EdgesCartesian p f)
    (g : A ⟶ B) : EdgesCartesian p (g ≫ f) := fun e ↦ by
  rw [← Category.assoc]
  exact hf _

theorem edgesCartesian_of_isEmpty_edges {A : SSet.{u}} (hA : IsEmpty ((Δ[1] : SSet.{u}) ⟶ A))
    (f : A ⟶ O) : EdgesCartesian p f := fun e ↦ (hA.false e).elim

/-- A map factors through the subcomplex of simplices with Cartesian edges exactly when its
edges are Cartesian. -/
theorem range_le_cartesianEdgeSubcomplex_iff {A : SSet.{u}} (f : A ⟶ O) :
    Subcomplex.range f ≤ cartesianEdgeSubcomplex p ↔ EdgesCartesian p f := by
  constructor
  · intro h e
    rw [← Subcomplex.lift_ι f h, ← Category.assoc]
    exact isCartesianEdge_comp_cartesianEdgeSubcomplex_ι _
  · rintro h ⟨n⟩ _ ⟨a, rfl⟩
    induction n using SimplexCategory.rec with | _ n
    intro e
    rw [show SSet.yonedaEquiv.symm (f.app (op ⦋n⦌) a) = SSet.yonedaEquiv.symm a ≫ f from
      SSet.yonedaEquiv.injective (by simp [SSet.yonedaEquiv_comp]), ← Category.assoc]
    exact h _

theorem edgesCartesian_comp_ι {A : SSet.{u}} (f : A ⟶ cartesianEdgeSubcomplex p) :
    EdgesCartesian p (f ≫ (cartesianEdgeSubcomplex p).ι) := fun e ↦ by
  rw [← Category.assoc]
  exact isCartesianEdge_comp_cartesianEdgeSubcomplex_ι _

section Quasicategory

variable [S.Quasicategory] [InnerFibration p]

omit [InnerFibration p] in
private theorem isCartesianEdge_const [InnerFibration p] (x : O _⦋0⦌) :
    IsCartesianEdge p (SSet.const x : (Δ[1] : SSet.{u}) ⟶ O) :=
  isPCartesianEdge_const p x

omit [S.Quasicategory] [InnerFibration p] in
/-- The edges of a map on a join are Cartesian when they are so on both factors and on the
mixed edges. -/
theorem edgesCartesian_join {K L : SSet.{u}} {f : simplicialJoin K L ⟶ O}
    (hK : EdgesCartesian p (simplicialJoinInl K L ≫ f))
    (hL : EdgesCartesian p (simplicialJoinInr K L ≫ f))
    (hKL : ∀ x y, IsCartesianEdge p (mixedEdge x y ≫ f)) : EdgesCartesian p f := by
  intro e
  rcases join_edge_cases e with ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨x, y, rfl⟩
  · rw [Category.assoc]
    exact hK a
  · rw [Category.assoc]
    exact hL b
  · exact hKL x y

/-- The edge of a cone from a vertex of the base to the cone point. -/
abbrev coneLeg {K : SSet.{u}} (x : K _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ simplicialJoin K (Δ[0] : SSet.{u}) :=
  mixedEdge x (stdSimplex.obj₀Equiv.symm 0)

theorem edgesCartesian_point (f : (Δ[0] : SSet.{u}) ⟶ O) : EdgesCartesian p f := by
  intro e
  have h : e ≫ f = SSet.const (SSet.yonedaEquiv f) := by
    rw [show e = SSet.const (stdSimplex.obj₀Equiv.symm 0) from
      stdSimplex.isTerminalObj₀.hom_ext _ _, SSet.const_comp]
    exact congrArg _ (app_point f)
  rw [h]
  exact isCartesianEdge_const _

/-- The edges of a cone are Cartesian when its base edges and its legs are so. -/
theorem edgesCartesian_cone {K : SSet.{u}} {c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ O}
    (hK : EdgesCartesian p (simplicialJoinInl K Δ[0] ≫ c))
    (hc : ∀ x, IsCartesianEdge p (coneLeg x ≫ c)) : EdgesCartesian p c :=
  edgesCartesian_join hK (edgesCartesian_point _) fun x y ↦ by
    rw [point_eq y]
    exact hc x

private theorem isCartesianEdge_long {σ : (Δ[2] : SSet.{u}) ⟶ O}
    (h₂ : IsCartesianEdge p (stdSimplex.δ (2 : Fin 3) ≫ σ))
    (h₀ : IsCartesianEdge p (stdSimplex.δ (0 : Fin 3) ≫ σ)) :
    IsCartesianEdge p (stdSimplex.δ (1 : Fin 3) ≫ σ) :=
  (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last p σ h₀).1 h₂

private theorem interval_leg {K : SSet.{u}} (x : K _⦋0⦌) (i : Fin 2) :
    coneLeg x ≫ intervalCone K i =
      mixedEdge x (SSet.yonedaEquiv (stdSimplex.δ i.rev : (Δ[0] : SSet.{u}) ⟶ Δ[1])) := by
  refine (mixedEdge_map _ _ _ _).trans ?_
  rw [app_point]
  rfl

/-- Along a map of cones over a common diagram with Cartesian edge of cone points, Cartesian
legs of the first cone give Cartesian legs of the second. -/
theorem isCartesianEdge_leg_of_interval {K : SSet.{u}} (φ : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ O)
    (h : IsCartesianEdge p (simplicialJoinInr K Δ[1] ≫ φ)) (x : K _⦋0⦌)
    (hx : IsCartesianEdge p (coneLeg x ≫ intervalCone K 0 ≫ φ)) :
    IsCartesianEdge p (coneLeg x ≫ intervalCone K 1 ≫ φ) := by
  let σ := rightTriangle x (𝟙 (Δ[1] : SSet.{u})) ≫ φ
  have hσ (i : Fin 2) : stdSimplex.δ i.rev.succ ≫ σ =
      coneLeg x ≫ intervalCone K i ≫ φ := by
    rw [← Category.assoc, rightTriangle_succ, Category.comp_id, ← interval_leg]
    rfl
  have h₀ : stdSimplex.δ (0 : Fin 3) ≫ σ = simplicialJoinInr K Δ[1] ≫ φ := by
    rw [← Category.assoc, rightTriangle_zero, Category.id_comp]
  rw [← hσ 1]
  exact isCartesianEdge_long ((hσ 0).symm ▸ hx) (h₀.symm ▸ h)

end Quasicategory

/-! ### Colimits in the subcategory of Cartesian edges -/

/-- A map out of a colimit of shape `K` is `p`-Cartesian as soon as its composites with the legs
of the colimit cone are: for every map of cones over a common diagram whose source is a colimit
cone and whose target has Cartesian edges, the edge of cone points is Cartesian. -/
@[expose] def DetectsCartesianOnLegs {O S : SSet.{u}} (p : O ⟶ S) (K : SSet.{u}) : Prop :=
  ∀ β : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ O,
    IsColimitDiagram (intervalCone K 0 ≫ β) →
    EdgesCartesian p (intervalCone K 1 ≫ β) →
    IsCartesianEdge p (simplicialJoinInr K Δ[1] ≫ β)

/-- The legs of a colimit cone of shape `K` are `p`-Cartesian when its base has Cartesian
edges. -/
@[expose] def HasCartesianColimitLegs {O S : SSet.{u}} (p : O ⟶ S) (K : SSet.{u}) : Prop :=
  ∀ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ O, IsColimitDiagram c →
    EdgesCartesian p (simplicialJoinInl K Δ[0] ≫ c) → EdgesCartesian p c

section Closure

variable [S.Quasicategory] [InnerFibration p]

private theorem face_eq_const (i : Fin 2) (y : (∂Δ[1] : SSet.{u}) _⦋0⦌)
    (hy : y.val = stdSimplex.obj₀Equiv.symm i) :
    (stdSimplex.δ i.rev : (Δ[0] : SSet.{u}) ⟶ Δ[1]) = SSet.const y ≫ ∂Δ[1].ι := by
  rw [SSet.const_comp]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  change _ = y.val
  rw [hy]
  apply stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  fin_cases i <;> rfl

private theorem boundaryVertex {n : ℕ} (y : (Δ[n + 1] : SSet.{u}) _⦋0⦌) :
    ∃ y' : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌, y'.val = y :=
  ⟨⟨y, by rw [SSet.boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]; trivial⟩, rfl⟩

/-- A cone in the subcategory of Cartesian edges is a colimit cone there when it is one in the
ambient quasicategory. -/
theorem isColimitDiagram_of_comp_ι {K : SSet.{u}} (hK : DetectsCartesianOnLegs p K)
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ cartesianEdgeSubcomplex p)
    (hc : IsColimitDiagram (c ≫ (cartesianEdgeSubcomplex p).ι)) : IsColimitDiagram c := by
  let E := cartesianEdgeSubcomplex p
  apply (isColimitDiagram_iff_boundaryExtension c).2
  intro n f hf
  obtain ⟨g, hg⟩ := (isColimitDiagram_iff_boundaryExtension _).1 hc n (f ≫ E.ι) (by
    rw [← Category.assoc, hf])
  have hBase : EdgesCartesian p (simplicialJoinInl K Δ[n + 1] ≫ g) := by
    have h : simplicialJoinInl K Δ[n + 1] ≫ g = (simplicialJoinInl K _ ≫ f) ≫ E.ι := by
      rw [Category.assoc, ← hg, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
    rw [h]
    exact edgesCartesian_comp_ι _
  have hMixed (x : K _⦋0⦌) (y : (Δ[n + 1] : SSet.{u}) _⦋0⦌) :
      IsCartesianEdge p (mixedEdge x y ≫ g) := by
    obtain ⟨y', rfl⟩ := boundaryVertex y
    have h : mixedEdge x y'.val ≫ g = mixedEdge x y' ≫ f ≫ E.ι := by
      rw [← hg, ← Category.assoc, mixedEdge_map]
      rfl
    rw [h, ← Category.assoc]
    exact isCartesianEdge_comp_cartesianEdgeSubcomplex_ι _
  have hInr : EdgesCartesian p (simplicialJoinInr K Δ[n + 1] ≫ g) := by
    intro a
    rcases n with _ | n
    · rcases stdSimplex_one_edge_cases a with ha | rfl
      · rw [stdSimplex_edge_eq_of_apply_eq a ha, comp_eq_const, SSet.comp_const, SSet.const_comp]
        exact isCartesianEdge_const _
      · rw [Category.id_comp]
        refine hK g ?_ ?_
        · have h₀ := face_eq_const 0 (LeanFormalizations.Quasicategories.boundaryFirstVertex 0) rfl
          have h : intervalCone K 0 ≫ g = c ≫ E.ι := by
            rw [← hf, Category.assoc, ← hg, ← Category.assoc, ← Functor.map_comp, prod_comp,
              Category.id_comp, ← h₀]
          rw [h]
          exact hc
        · refine edgesCartesian_cone ?_ fun x ↦ ?_
          · rw [interval_base]
            exact hBase
          · rw [← Category.assoc, interval_leg]
            exact hMixed _ _
    · have ha : Subcomplex.range a ≤ ∂Δ[n + 1 + 1] := by
        rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff,
          SSet.boundary_obj_eq_univ 1 (n + 1 + 1) (by omega)]
        trivial
      have h : a ≫ simplicialJoinInr K Δ[n + 1 + 1] ≫ g =
          (Subcomplex.lift a ha ≫ simplicialJoinInr K _ ≫ f) ≫ E.ι := by
        rw [Category.assoc, Category.assoc, ← hg, ← Category.assoc (simplicialJoinInr K _),
          simplicialJoinInr_naturality, Category.assoc, ← Category.assoc _ ∂Δ[n + 1 + 1].ι,
          Subcomplex.lift_ι]
      rw [h]
      exact isCartesianEdge_comp_cartesianEdgeSubcomplex_ι _
  have hE := (range_le_cartesianEdgeSubcomplex_iff g).2 (edgesCartesian_join hBase hInr hMixed)
  refine ⟨Subcomplex.lift g hE, (cancel_mono E.ι).1 ?_⟩
  rw [Category.assoc, Subcomplex.lift_ι, hg]

/-- Two colimit cones over the same diagram have Cartesian edges together. -/
theorem EdgesCartesian.of_isColimitDiagram {K : SSet.{u}}
    {c c' : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ O} (h : EdgesCartesian p c)
    (hc : IsColimitDiagram c) (hc' : IsColimitDiagram c')
    (hbase : simplicialJoinInl K Δ[0] ≫ c' = simplicialJoinInl K Δ[0] ≫ c) :
    EdgesCartesian p c' := by
  let : O.Quasicategory := quasicategory_of_innerFibration p
  obtain ⟨φ, h₀, h₁⟩ := exists_joinInterval_of_isColimitDiagram c c' rfl hbase hc
  have hi := apexEquivalence_of_colimitCones φ (h₀.symm ▸ hc) (h₁.symm ▸ hc')
  have hInr : IsCartesianEdge p (simplicialJoinInr K Δ[1] ≫ φ) :=
    (isCartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCartesianEdge_of_invStruct _ _
        ((isIso_homMk_iff_nonempty_invStruct _).1 hi))
  refine edgesCartesian_cone (hbase ▸ h.precomp _) fun x ↦ ?_
  rw [← h₁]
  exact isCartesianEdge_leg_of_interval φ hInr x (h₀.symm ▸ h _)

/-- Diagrams of shape `K` in the subcategory of Cartesian edges have colimit cones which remain
colimit cones in the ambient quasicategory. -/
theorem exists_colimitDiagram_cartesianEdges {K : SSet.{u}} (hK : DetectsCartesianOnLegs p K)
    (hL : HasCartesianColimitLegs p K) (d : K ⟶ cartesianEdgeSubcomplex p)
    (hd : ∃ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ O,
      simplicialJoinInl K Δ[0] ≫ c = d ≫ (cartesianEdgeSubcomplex p).ι ∧ IsColimitDiagram c) :
    ∃ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ cartesianEdgeSubcomplex p,
      simplicialJoinInl K Δ[0] ≫ c = d ∧ IsColimitDiagram c ∧
        IsColimitDiagram (c ≫ (cartesianEdgeSubcomplex p).ι) := by
  obtain ⟨c, hcd, hc⟩ := hd
  have hE := (range_le_cartesianEdgeSubcomplex_iff c).2 (hL c hc (hcd ▸ edgesCartesian_comp_ι d))
  have hcι : IsColimitDiagram
      (Subcomplex.lift c hE ≫ (cartesianEdgeSubcomplex p).ι) := by rwa [Subcomplex.lift_ι]
  refine ⟨Subcomplex.lift c hE, (cancel_mono (cartesianEdgeSubcomplex p).ι).1 ?_,
    isColimitDiagram_of_comp_ι hK _ hcι, hcι⟩
  rw [Category.assoc, Subcomplex.lift_ι, hcd]

/-- A functor preserves a colimit cone as soon as it preserves one colimit cone over the same
diagram. -/
theorem isColimitDiagram_comp_of_same_base {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (f : C ⟶ D) {c c' : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C} (hc : IsColimitDiagram c)
    (hc' : IsColimitDiagram c') (hbase : simplicialJoinInl K Δ[0] ≫ c' =
      simplicialJoinInl K Δ[0] ≫ c) (hcf : IsColimitDiagram (c ≫ f)) :
    IsColimitDiagram (c' ≫ f) := by
  obtain ⟨φ, h₀, h₁⟩ := exists_joinInterval_of_isColimitDiagram c c' rfl hbase hc
  have hi := apexEquivalence_of_colimitCones φ (h₀.symm ▸ hc) (h₁.symm ▸ hc')
  have hi' : IsIso (HomotopyCategory.homMk
      (Edge.mk' (SSet.yonedaEquiv (simplicialJoinInr K Δ[1] ≫ φ ≫ f)))) := by
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact isIso_homMk_map f hi
  have h := colimitCones_iff_of_apexEquivalence (φ ≫ f) hi'
  have e₀ : intervalCone K 0 ≫ φ ≫ f = c ≫ f :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) h₀)
  have e₁ : intervalCone K 1 ≫ φ ≫ f = c' ≫ f :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) h₁)
  exact e₁ ▸ h.1 (e₀.symm ▸ hcf)

set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_precomp_iso {K L C : SSet.{u}} [C.Quasicategory]
    (e : K ≅ L) (g : simplicialJoin L (Δ[0] : SSet.{u}) ⟶ C) (h : IsColimitDiagram g) :
    IsColimitDiagram (simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ g) := by
  let p := simplicialJoinInl L Δ[0] ≫ g
  let t := (simplicialUndercategoryHomEquiv p Δ[0]).symm ⟨g, rfl⟩
  let c := SSet.yonedaEquiv t
  let f := simplicialUndercategoryChange (r := e.hom ≫ p) p e.hom (𝟙 C) (by simp)
  have hc0 : IsInfinityColimit p c := by
    rw [isInfinityColimit_iff_isColimitDiagram]
    have hVal : (simplicialUndercategoryVertexEquiv p c).val = g := by
      rw [simplicialUndercategoryVertexEquiv_apply_val]
      dsimp only [c, t]
      rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    rwa [hVal]
  have hc := ((isCofinal_of_isIso e.hom).isInitial_simplicialUndercategoryRestrict_iff p c).1 hc0
  change IsInfinityColimit (e.hom ≫ p) (f.app (op ⦋0⦌) c) at hc
  have h' := (isInfinityColimit_iff_isColimitDiagram _ _).1 hc
  have hEq : (simplicialUndercategoryVertexEquiv (e.hom ≫ p) (f.app (op ⦋0⦌) c)).val =
      simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ g := by
    rw [simplicialUndercategoryVertexEquiv_apply_val]
    have h1 := simplicialUndercategoryHomEquiv_change (r := e.hom ≫ p) p e.hom (𝟙 C) (by simp) t
    have ht : (simplicialUndercategoryHomEquiv p Δ[0] t).val = g := by
      dsimp only [t]; rw [Equiv.apply_symm_apply]
    have hcEq : SSet.yonedaEquiv.symm (f.app (op ⦋0⦌) c) = t ≫ f := by
      dsimp only [c]
      rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply]
    rw [hcEq, h1, ht, Category.comp_id]
  rwa [hEq] at h'

/-- Legs of colimit cones are Cartesian for a shape when they are so for an isomorphic one. -/
theorem HasCartesianColimitLegs.of_iso {K K' : SSet.{u}} (hK : HasCartesianColimitLegs p K')
    (e : K' ≅ K) : HasCartesianColimitLegs p K := by
  let : O.Quasicategory := quasicategory_of_innerFibration p
  intro c hc hb
  let m := simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{u}))
  have h := hK (m ≫ c) (isColimitDiagram_precomp_iso e c hc) (by
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
    exact hb.precomp _)
  have hm : simplicialJoinBifunctor.map (e.inv ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ m ≫ c = c := by
    rw [← Category.assoc, ← Functor.map_comp, prod_comp, Iso.inv_hom_id, Category.id_comp]
    exact (congrArg (· ≫ c) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)
  exact hm ▸ h.precomp _

private theorem isEmpty_discreteEmpty {n : SimplexCategoryᵒᵖ} :
    IsEmpty ((nerve (Discrete PEmpty.{u + 1})).obj n) :=
  ⟨fun x ↦ (x.obj 0).as.elim⟩

/-- An edge with initial source is Cartesian when `p` detects Cartesian edges on the legs of the
empty colimit. -/
theorem isCartesianEdge_of_isInitial_source
    (h : DetectsCartesianOnLegs p (nerve (Discrete PEmpty.{u + 1}))) (e : (Δ[1] : SSet.{u}) ⟶ O)
    (he : LeanFormalizations.Quasicategories.IsInitial O
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e))) :
    IsCartesianEdge p e := by
  let hE := isInitialNerveDiscretePEmpty.{u}
  let β := (simplicialJoinLeftUnitIso hE Δ[1]).inv ≫ e
  have hβ : simplicialJoinInr _ (Δ[1] : SSet.{u}) ≫ β = e := by
    rw [← simplicialJoinLeftUnitIso_hom hE, Iso.hom_inv_id_assoc]
  rw [← hβ]
  refine h β ((isColimitDiagram_iff_isInitial_of_isInitial hE _).2 ?_) ?_
  · have hi : simplicialJoinInr _ (Δ[0] : SSet.{u}) ≫ intervalCone _ 0 ≫ β =
        stdSimplex.δ (1 : Fin 2) ≫ e := by
      refine (Category.assoc _ _ _).symm.trans ?_
      rw [← hβ, ← Category.assoc (stdSimplex.δ 1)]
      exact congrArg (· ≫ β) (simplicialJoinInr_naturality _ _)
    rw [hi]
    exact he
  · refine edgesCartesian_cone (edgesCartesian_of_isEmpty_edges ⟨fun a ↦ ?_⟩ _) fun x ↦ ?_
    · exact isEmpty_discreteEmpty.false (SSet.yonedaEquiv a)
    · exact (isEmpty_discreteEmpty.false x).elim

/-! ### Coproducts from pushouts -/

omit [S.Quasicategory] [InnerFibration p] in
private theorem discrete_hom_ext {A : Type u} {T : SSet.{u}} {f g : nerve (Discrete A) ⟶ T}
    (h : ∀ a, discreteNerveVertex A a ≫ f = discreteNerveVertex A a ≫ g) : f = g := by
  rw [← cancel_epi (discreteNerveIsoCoproduct A).inv]
  refine Sigma.hom_ext _ _ fun a ↦ ?_
  have hι : Sigma.ι (fun _ : A ↦ (Δ[0] : SSet.{u})) a ≫ (discreteNerveIsoCoproduct A).inv =
      discreteNerveVertex A a := Sigma.ι_comp_desc _ _
  rw [← Category.assoc, ← Category.assoc, hι, h]

/-- The inclusion of the complement of a point of a discrete set. -/
private def discreteComplement {A : Type u} (i : A) :
    nerve (Discrete {a : A // a ≠ i}) ⟶ nerve (Discrete A) :=
  discreteDiagram fun a ↦ SSet.yonedaEquiv (discreteNerveVertex A a.val)

private theorem vertex_discreteComplement {A : Type u} (i : A) (a : {a : A // a ≠ i}) :
    discreteNerveVertex _ a ≫ discreteComplement i = discreteNerveVertex A a.val := by
  rw [discreteComplement, discreteNerveVertex_comp_discreteDiagram, Equiv.symm_apply_apply]

/-- A discrete set is the pushout of a point and its complement over the empty set. -/
private theorem isPushout_discrete {A : Type u} (i : A) :
    IsPushout (isInitialNerveDiscretePEmpty.to (nerve (Discrete {a : A // a ≠ i})))
      (isInitialNerveDiscretePEmpty.to (Δ[0] : SSet.{u})) (discreteComplement i)
      (discreteNerveVertex A i) := by
  classical
  refine ⟨⟨isInitialNerveDiscretePEmpty.hom_ext _ _⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s ↦ discreteDiagram fun a ↦ if h : a = i then SSet.yonedaEquiv s.inr else
      SSet.yonedaEquiv (discreteNerveVertex _ ⟨a, h⟩ ≫ s.inl)) ?_ ?_ ?_⟩⟩
  · refine fun s ↦ discrete_hom_ext fun a ↦ ?_
    rw [← Category.assoc, vertex_discreteComplement, discreteNerveVertex_comp_discreteDiagram,
      dite_eq_right a.property, Equiv.symm_apply_apply]
  · intro s
    rw [discreteNerveVertex_comp_discreteDiagram, dite_eq_left rfl, Equiv.symm_apply_apply]
  · refine fun s m h₁ h₂ ↦ discrete_hom_ext fun a ↦ ?_
    rw [discreteNerveVertex_comp_discreteDiagram]
    split
    · next h =>
      subst h
      rw [Equiv.symm_apply_apply, h₂]
    · next h =>
      rw [Equiv.symm_apply_apply, ← h₁, ← Category.assoc, vertex_discreteComplement]

open DiagramDecomposition

/-- The edges of the walking span are constant or start at its middle vertex. -/
private theorem span_edge_cases (e : (Δ[1] : SSet.{u}) ⟶ nerve SpanIdx.{u}) :
    (∃ x, e = SSet.const x) ∨
      ∀ y : nerve SpanIdx.{u} _⦋0⦌, y.obj 0 = SpanIdx.mid →
        SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e) = y := by
  let F : ComposableArrows SpanIdx.{u} 1 := SSet.yonedaEquiv e
  have hc (h : F.obj 1 = F.obj 0) : ∃ x, e = SSet.const x := by
    let x : nerve SpanIdx.{u} _⦋0⦌ := ComposableArrows.mk₀ (F.obj 0)
    refine ⟨x, SSet.yonedaEquiv.injective ?_⟩
    refine spanIdx_composableArrows_ext fun j ↦ ?_
    fin_cases j
    · rfl
    · exact h
  have hle : F.obj 0 ≤ F.obj 1 := leOfHom (F.map (homOfLE (Fin.zero_le _)))
  rcases hle with h | h
  · exact Or.inl (hc h.symm)
  · refine Or.inr fun y hy ↦ Eq.trans (b := (nerve SpanIdx.{u}).δ 1 (SSet.yonedaEquiv e))
      (stdSimplex.yonedaEquiv_δ_comp _ _) ?_
    refine spanIdx_composableArrows_ext fun j ↦ ?_
    fin_cases j
    exact h.trans hy.symm

/-- If the leg of a cone at the target of a base edge is Cartesian and the base edge is, then so
is the leg at its source. -/
private theorem isCartesianEdge_leg_of_edge {D : SSet.{u}}
    (b : simplicialJoin D (Δ[0] : SSet.{u}) ⟶ O) (m : (Δ[1] : SSet.{u}) ⟶ D) {x y : D _⦋0⦌}
    (hx : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ m) = x)
    (hy : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ m) = y)
    (hm : IsCartesianEdge p (m ≫ simplicialJoinInl D Δ[0] ≫ b))
    (hb : IsCartesianEdge p (coneLeg y ≫ b)) : IsCartesianEdge p (coneLeg x ≫ b) := by
  subst hx hy
  let σ := leftTriangle m (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌) ≫ b
  have h₂ : stdSimplex.δ (2 : Fin 3) ≫ σ = m ≫ simplicialJoinInl D Δ[0] ≫ b := by
    rw [← Category.assoc, leftTriangle_two, Category.assoc]
  have h₀ : stdSimplex.δ (0 : Fin 3) ≫ σ =
      coneLeg (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ m)) ≫ b := by
    rw [← Category.assoc]
    exact congrArg (· ≫ b) (leftTriangle_castSucc m _ 0)
  have h₁ : stdSimplex.δ (1 : Fin 3) ≫ σ =
      coneLeg (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ m)) ≫ b := by
    rw [← Category.assoc]
    exact congrArg (· ≫ b) (leftTriangle_castSucc m _ 1)
  rw [← h₁]
  exact isCartesianEdge_long (h₂.symm ▸ hm) (h₀.symm ▸ hb)

omit [S.Quasicategory] [InnerFibration p] in
private theorem coneMap_inr {K : SSet.{u}} {I : Type u} [SmallCategory I] (F : I ⥤ Over K)
    (i : I) (f : simplicialJoin (F.obj i).left (Δ[0] : SSet.{u}) ⟶ decompositionSSet F)
    (hf : f = coneMap F i) :
    SSet.yonedaEquiv (simplicialJoinInr (F.obj i).left Δ[0] ≫ f) = vertex F i :=
  hf ▸ coneMap_vertex F i

omit [S.Quasicategory] [InnerFibration p] in
private theorem coneMap_inl {K : SSet.{u}} {I : Type u} [SmallCategory I] (F : I ⥤ Over K)
    (i : I) (f : simplicialJoin (F.obj i).left (Δ[0] : SSet.{u}) ⟶ decompositionSSet F)
    (hf : f = coneMap F i) :
    simplicialJoinInl (F.obj i).left Δ[0] ≫ f = (F.obj i).hom ≫ prefixInclusion F :=
  hf ▸ simplicialRightConeDiagram_coneMap F i

omit [S.Quasicategory] [InnerFibration p] in
/-- The edge of the decomposition from a vertex of a stage to the vertex of its colimit. -/
private theorem exists_stageEdge {K : SSet.{u}} {I : Type u} [SmallCategory I] (F : I ⥤ Over K)
    (i : I) (x : (F.obj i).left _⦋0⦌) :
    ∃ m : (Δ[1] : SSet.{u}) ⟶ decompositionSSet F,
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ m) =
        (prefixInclusion F).app _ ((F.obj i).hom.app _ x) ∧
      SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ m) = vertex F i ∧
      ∃ e : (Δ[1] : SSet.{u}) ⟶ simplicialRightCone (F.obj i).left, m = e ≫ coneMap F i := by
  let f : simplicialJoin (F.obj i).left (Δ[0] : SSet.{u}) ⟶ decompositionSSet F := coneMap F i
  refine ⟨coneLeg x ≫ f, ?_, ?_, coneLeg x, rfl⟩
  · rw [← Category.assoc, mixedEdge_source, Category.assoc, coneMap_inl F i f rfl,
      SSet.const_comp, SSet.yonedaEquiv_const]
    rfl
  · rw [← Category.assoc, mixedEdge_target, Category.assoc, SSet.const_comp,
      SSet.yonedaEquiv_const, app_point, coneMap_inr F i f rfl]

/-- Legs of coproducts are Cartesian when legs of pushouts are and edges with initial source
are. -/
theorem hasCartesianColimitLegs_discrete {κ : Cardinal.{v}} (hO : IsKappaClosed O κ)
    (hInit : DetectsCartesianOnLegs p (nerve (Discrete PEmpty.{u + 1})))
    (hPush : HasCartesianColimitLegs p (Λ[2, 0] : SSet.{u})) {A : Type u}
    (hA : HasCardinalLT A κ) : HasCartesianColimitLegs p (nerve (Discrete A)) := by
  let : O.Quasicategory := hO.quasicategory
  intro c hc hbase
  refine edgesCartesian_cone hbase fun x ↦ ?_
  obtain ⟨i, rfl⟩ : ∃ i, x = SSet.yonedaEquiv (discreteNerveVertex A i) := by
    refine ⟨(x.obj 0).as, Eq.trans ?_ (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm⟩
    refine CategoryTheory.Functor.ext (fun j ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
    fin_cases j
    rfl
  let h := isPushout_discrete i
  let d := simplicialJoinInl (nerve (Discrete A)) Δ[0] ≫ c
  have : Mono (isInitialNerveDiscretePEmpty.to (nerve (Discrete {a : A // a ≠ i}))) :=
    (NatTrans.mono_iff_mono_app _).2 fun _ ↦ (CategoryTheory.mono_iff_injective _).2
      fun x _ _ ↦ (isEmpty_discreteEmpty.false x).elim
  obtain ⟨qMid, hqMid, hcMid⟩ := hO.exists_colimitDiagram
    (hasCardinalLT_discreteNerve_nonDegenerate (A := PEmpty.{u + 1})
      (hA.of_injective (fun x ↦ x.elim) fun x ↦ x.elim))
    ((isInitialNerveDiscretePEmpty.to (Δ[0] : SSet.{u}) ≫ discreteNerveVertex A i) ≫ d)
  obtain ⟨qRight, hqRight, hcRight⟩ := hO.exists_colimitDiagram
    (hasCardinalLT_discreteNerve_nonDegenerate
      (hA.of_injective (Subtype.val : {a : A // a ≠ i} → A) Subtype.val_injective))
    (discreteComplement i ≫ d)
  let x := SSet.yonedaEquiv (discreteNerveVertex A i ≫ d)
  let qLeft : simplicialRightCone (Δ[0] : SSet.{u}) ⟶ O := SSet.const x
  obtain ⟨⟨q, hqp, hm, hl, hr⟩, -⟩ := exists_spanDecomposition_extension_and_trivialKanFibrations h
    d qMid hqMid hcMid qLeft (by
      refine (SSet.comp_const _ _).trans ?_
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply])
    (isColimitDiagram_const_of_isWeaklyContractible (isWeaklyContractible_stdSimplex ⦋0⦌) x)
    qRight hqRight hcRight
  have hcI (k : SpanIdx.{u}) : IsColimitDiagram (coneMap (spanDiagram h) k ≫ q) := by
    cases k
    · exact hm ▸ hcMid
    · exact hl ▸ isColimitDiagram_const_of_isWeaklyContractible
        (isWeaklyContractible_stdSimplex ⦋0⦌) x
    · exact hr ▸ hcRight
  obtain ⟨b, hbq, hbc⟩ := exists_cone_over_prefix (spanDiagram h) q hcI c hqp
  have hn := (isColimitDiagram_prefix_iff_nerve (spanDiagram h) q hcI
    (isRightAnodyne_nerveInclusion_spanDiagram h) b hbq).1 (hbc.symm ▸ hc)
  let b' : simplicialJoin (decompositionSSet (spanDiagram h)) (Δ[0] : SSet.{u}) ⟶ O := b
  let c' : simplicialJoin (nerve SpanIdx.{u}) (Δ[0] : SSet.{u}) ⟶ O :=
    simplicialJoinBifunctor.map (nerveInclusion (spanDiagram h) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ b'
  have hInl : simplicialJoinInl _ (Δ[0] : SSet.{u}) ≫ b' = q := hbq
  have hq : simplicialJoinInl (nerve SpanIdx.{u}) Δ[0] ≫ c' =
      nerveInclusion (spanDiagram h) ≫ q := by
    rw [← hInl, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
  have hSpan : EdgesCartesian p c' := (hPush.of_iso nerveSpanIsoHorn20.symm) c' hn fun e ↦ by
    rw [hq]
    rcases span_edge_cases e with ⟨x, rfl⟩ | he
    · rw [SSet.const_comp]
      exact isCartesianEdge_const _
    · apply isCartesianEdge_of_isInitial_source hInit
      let y : nerve SpanIdx.{u} _⦋0⦌ := ComposableArrows.mk₀ .mid
      rw [← Category.assoc, SSet.yonedaEquiv_comp, he y rfl]
      let f : simplicialJoin (nerve (Discrete PEmpty.{u + 1})) (Δ[0] : SSet.{u}) ⟶
        decompositionSSet (spanDiagram h) := coneMap (spanDiagram h) .mid
      have hf : SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ f) = vertex (spanDiagram h) .mid :=
        coneMap_vertex (spanDiagram h) .mid
      have hfq : f ≫ q = qMid := hm
      have hi := (isColimitDiagram_iff_isInitial_of_isInitial isInitialNerveDiscretePEmpty _).1
        hcMid
      rw [← hfq, ← Category.assoc, SSet.yonedaEquiv_comp, hf] at hi
      exact hi
  obtain ⟨m, hm₁, hm₀, e, he⟩ := exists_stageEdge (spanDiagram h) .left
    (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌)
  have hbc' : simplicialJoinBifunctor.map
      (prefixInclusion (spanDiagram h) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ b' = c := hbc
  rw [← hbc', ← Category.assoc, mixedEdge_map]
  refine isCartesianEdge_leg_of_edge b' m (hm₁.trans ?_) hm₀ ?_ ?_
  · exact congrArg _ (app_point (discreteNerveVertex A i))
  · rw [hInl, he, Category.assoc, hl]
    exact (SSet.comp_const e x).symm ▸ isCartesianEdge_const x
  · let y : nerve SpanIdx.{u} _⦋0⦌ := ComposableArrows.mk₀ .left
    have hy := hSpan (coneLeg y)
    rw [← Category.assoc, mixedEdge_map] at hy
    exact hy

/-! ### All small colimits -/

/-- The subcategory of Cartesian edges has the colimits of a shape, and its inclusion preserves
them, as soon as the ambient quasicategory has them with Cartesian legs. -/
theorem isColimitDiagram_comp_ι {K : SSet.{u}} [(cartesianEdgeSubcomplex p).toSSet.Quasicategory]
    (hK : DetectsCartesianOnLegs p K) (hL : HasCartesianColimitLegs p K)
    (hO : ∀ d : K ⟶ O, ∃ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ O,
      simplicialJoinInl K Δ[0] ≫ c = d ∧ IsColimitDiagram c)
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ cartesianEdgeSubcomplex p)
    (hc : IsColimitDiagram c) : IsColimitDiagram (c ≫ (cartesianEdgeSubcomplex p).ι) := by
  let : O.Quasicategory := quasicategory_of_innerFibration p
  obtain ⟨c', hb, hc', hι⟩ := exists_colimitDiagram_cartesianEdges hK hL
    (simplicialJoinInl K Δ[0] ≫ c) (hO _)
  exact isColimitDiagram_comp_of_same_base _ hc' hc hb.symm hι

variable [(cartesianEdgeSubcomplex p).toSSet.Quasicategory] {κ : Cardinal.{v}}

private theorem preserves_cartesianEdges (hO : IsKappaClosed O κ)
    (hH : ∀ K : SSet.{u}, HasCardinalLT K.N κ → DetectsCartesianOnLegs p K)
    (hPush : HasCartesianColimitLegs p (Λ[2, 0] : SSet.{u})) :
    IsKappaClosed (cartesianEdgeSubcomplex p) κ ∧
      PreservesPushouts (cartesianEdgeSubcomplex p).ι ∧
      PreservesKappaSmallCoproducts (cartesianEdgeSubcomplex p).ι κ := by
  have hHorn : HasCardinalLT (Λ[2, 0] : SSet.{u}).N κ :=
    hasCardinalLT_of_finite _ κ hO.isRegular.aleph0_le
  have hE : HasCardinalLT PEmpty.{u + 1} κ := hasCardinalLT_of_finite _ κ hO.isRegular.aleph0_le
  have hInit := hH _ (hasCardinalLT_discreteNerve_nonDegenerate hE)
  have hD {A : Type u} (hA : HasCardinalLT A κ) :=
    hasCartesianColimitLegs_discrete hO hInit hPush hA
  refine ⟨isKappaClosed_of_admitsKappaSmallCoproducts hO.isRegular ?_ ?_, ?_, ?_⟩
  · intro d
    obtain ⟨c, hd, hc, -⟩ := exists_colimitDiagram_cartesianEdges (hH _ hHorn) hPush d
      (hO.exists_colimitDiagram hHorn _)
    exact ⟨c, hd, hc⟩
  · intro A hA X
    have hN := hasCardinalLT_discreteNerve_nonDegenerate hA
    obtain ⟨c, hd, hc, -⟩ := exists_colimitDiagram_cartesianEdges (hH _ hN) (hD hA)
      (discreteDiagram X) (hO.exists_colimitDiagram hN _)
    refine ⟨(simplicialUndercategoryVertexEquiv _).symm ⟨c, hd⟩, ?_⟩
    apply (isInfinityColimit_iff_isColimitDiagram _ _).2
    rw [Equiv.apply_symm_apply]
    exact hc
  · exact fun c hc ↦ isColimitDiagram_comp_ι (hH _ hHorn) hPush
      (fun d ↦ hO.exists_colimitDiagram hHorn d) c hc
  · intro A hA c hc
    have hN := hasCardinalLT_discreteNerve_nonDegenerate hA
    exact isColimitDiagram_comp_ι (hH _ hN) (hD hA) (fun d ↦ hO.exists_colimitDiagram hN d) c hc

/-- Let `O` have `κ`-small colimits, let `p : O ⟶ S` detect Cartesian edges on the legs of
`κ`-small colimits, and let the legs of pushouts of Cartesian edges be Cartesian. Then the
subcategory of `p`-Cartesian edges has `κ`-small colimits. -/
theorem isKappaClosed_cartesianEdges (hO : IsKappaClosed O κ)
    (hH : ∀ K : SSet.{u}, HasCardinalLT K.N κ → DetectsCartesianOnLegs p K)
    (hPush : HasCartesianColimitLegs p (Λ[2, 0] : SSet.{u})) :
    IsKappaClosed (cartesianEdgeSubcomplex p) κ :=
  (preserves_cartesianEdges hO hH hPush).1

/-- Under the hypotheses of `isKappaClosed_cartesianEdges`, the inclusion of the subcategory of
Cartesian edges preserves `κ`-small colimits. -/
theorem isColimitDiagram_comp_cartesianEdges_ι (hO : IsKappaClosed O κ)
    (hH : ∀ K : SSet.{u}, HasCardinalLT K.N κ → DetectsCartesianOnLegs p K)
    (hPush : HasCartesianColimitLegs p (Λ[2, 0] : SSet.{u})) {K : SSet.{u}}
    (hK : HasCardinalLT K.N κ) (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ cartesianEdgeSubcomplex p)
    (hc : IsColimitDiagram c) : IsColimitDiagram (c ≫ (cartesianEdgeSubcomplex p).ι) := by
  let : O.Quasicategory := hO.quasicategory
  obtain ⟨hE, h₁, h₂⟩ := preserves_cartesianEdges hO hH hPush
  exact isColimitDiagram_postcomp_of_preservesKappaSmallCoproducts hE h₁ h₂ hK c hc

/-- Under the hypotheses of `isKappaClosed_cartesianEdges`, a `κ`-small colimit cone over a
diagram with Cartesian edges has Cartesian edges. -/
theorem hasCartesianColimitLegs_of_pushouts (hO : IsKappaClosed O κ)
    (hH : ∀ K : SSet.{u}, HasCardinalLT K.N κ → DetectsCartesianOnLegs p K)
    (hPush : HasCartesianColimitLegs p (Λ[2, 0] : SSet.{u})) {K : SSet.{u}}
    (hK : HasCardinalLT K.N κ) : HasCartesianColimitLegs p K := by
  intro c hc hbase
  let d := Subcomplex.lift _ ((range_le_cartesianEdgeSubcomplex_iff _).2 hbase)
  obtain ⟨c', hd, hc'⟩ := (isKappaClosed_cartesianEdges hO hH hPush).exists_colimitDiagram hK d
  refine (edgesCartesian_comp_ι c').of_isColimitDiagram
    (isColimitDiagram_comp_cartesianEdges_ι hO hH hPush hK c' hc') hc ?_
  rw [← Category.assoc, hd, Subcomplex.lift_ι]

end Closure

end CartesianEdgeColimits

end

end HigherToposTheory
