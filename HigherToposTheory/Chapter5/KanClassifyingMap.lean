module

public import HigherToposTheory.Chapter1.FundamentalGroupoidComparison
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import HigherToposTheory.Chapter5.SimplicialCoveringHomology
public import HigherToposTheory.Foundations.SimplicialHomotopyGroups
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Classifying maps `X ⟶ BG G` with `π₁` identification for pointed connected Kan complexes

For any pointed connected Kan complex `(X, x₀)` (with `[X.KanComplex]` and `[X.IsPreconnected]`,
which is also implied by `PreconnectedSpace |X|` or `PathConnectedSpace |X|`), this module
constructs the classifying map `α : X ⟶ BG G` into `BG G = nerve (SingleObj G)` (matching
`SimplicialCoveringHomology.BG`) together with the explicit `π₁` identification at the chosen
basepoint `x₀`, used for Wall's finiteness obstruction in
[HTT Remark 5.4.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=440) (April 2017,
printed pp. 422–423).

## Main constructions and theorems

* `ptSimplexOneEquivEdge`: bijection `X.PtSimplex 1 x₀ ≃ X.Edge x₀ x₀` between pointed `1`-simplices
  and loop edges at `x₀`.
* `simplicialPi1EquivFundamentalGroupoidEnd` and `simplicialPi1EquivFundamentalGroupoidAut`:
  canonical group isomorphisms identifying `SimplicialHomotopyGroup X 1 x₀` with
  `End (SSet.FundamentalGroupoid.mk x₀)` and `Aut (SSet.FundamentalGroupoid.mk x₀)` for any
  Kan complex `X`, naturally in pointed simplicial maps.
* `bgFundamentalGroupoidEquivSingleObj` and `bgPi1Equiv`: canonical identifications of the
  fundamental groupoid of `BG G` with `SingleObj G` and of `SimplicialHomotopyGroup (BG G) 1`
  with `G`, naturally in group homomorphisms `G →* H`.
* `fundamentalGroupoidEquivSingleObjEnd`: for a connected simplicial set `(X, x₀)`, an equivalence
  of groupoids `X.FundamentalGroupoid ≌ SingleObj (End (SSet.FundamentalGroupoid.mk x₀))` fixing
  the endomorphism group at `x₀`.
* `classifyingMap`, `classifyingMapEnd`, `classifyingMapAut`, and `classifyingMapOfGroupIso`:
  actual classifying maps `X ⟶ BG G` constructed via `nerveAdjunction` and
  `toFundamentalGroupoid`, together with:
  - exact `π₁` identification at `x₀` (`bgPi1Equiv_mapMonoidHom_classifyingMap`,
    `classifyingMapPi1Equiv`, `bijective_mapMonoidHom_classifyingMap`),
  - equivalence on fundamental groupoids (`isEquivalence_mapFundamentalGroupoid_classifyingMap`),
  - realization connectedness bridge (`isPreconnected_of_preconnectedSpace_realization`).
-/

public section

open CategoryTheory Opposite SSet Simplicial
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Part 1: Loop edges and `π₁(X, x₀) ≃* End (mk x₀) ≃* Aut (mk x₀)` -/

section FundamentalGroupComparison

variable {X Y : SSet.{u}} {x₀ : X _⦋0⦌}

/-- Convert a pointed `1`-simplex `p : X.PtSimplex 1 x₀` into a loop edge `X.Edge x₀ x₀`. -/
def ptSimplexOneToEdge (p : X.PtSimplex 1 x₀) : X.Edge x₀ x₀ :=
  SSet.Edge.mk (SSet.yonedaEquiv p.map)
    (by
      have hδ := congrArg SSet.yonedaEquiv
        (show stdSimplex.δ (1 : Fin 2) ≫ p.map = SSet.const x₀ by
          have h1 : (SSet.boundary.{u} 1).ι ≫ p.map = SSet.const x₀ := by
            rw [p.comm, SSet.const_comp]; rfl
          let f1 : (Δ[0] : SSet.{u}) ⟶ (∂Δ[1] : SSet.{u}) :=
            Subcomplex.lift (stdSimplex.δ (1 : Fin 2)) (by
              rw [stdSimplex.range_δ]
              intro d x hx
              rw [SSet.mem_boundary_iff_notMem_range]
              refine ⟨1, fun ⟨k, hk⟩ ↦ ?_⟩
              rw [stdSimplex.mem_face_iff] at hx
              have hxk := hx k
              simp only [Finset.mem_compl, Finset.mem_singleton] at hxk
              exact hxk hk)
          have hf1 : f1 ≫ (SSet.boundary.{u} 1).ι = stdSimplex.δ (1 : Fin 2) :=
            Subcomplex.lift_ι _ _
          rw [← hf1, Category.assoc, h1, SSet.comp_const])
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] at hδ
      exact hδ)
    (by
      have hδ := congrArg SSet.yonedaEquiv
        (show stdSimplex.δ (0 : Fin 2) ≫ p.map = SSet.const x₀ by
          have h0 : (SSet.boundary.{u} 1).ι ≫ p.map = SSet.const x₀ := by
            rw [p.comm, SSet.const_comp]; rfl
          let f0 : (Δ[0] : SSet.{u}) ⟶ (∂Δ[1] : SSet.{u}) :=
            Subcomplex.lift (stdSimplex.δ (0 : Fin 2)) (by
              rw [stdSimplex.range_δ]
              intro d x hx
              rw [SSet.mem_boundary_iff_notMem_range]
              refine ⟨0, fun ⟨k, hk⟩ ↦ ?_⟩
              rw [stdSimplex.mem_face_iff] at hx
              have hxk := hx k
              simp only [Finset.mem_compl, Finset.mem_singleton] at hxk
              exact hxk hk)
          have hf0 : f0 ≫ (SSet.boundary.{u} 1).ι = stdSimplex.δ (0 : Fin 2) :=
            Subcomplex.lift_ι _ _
          rw [← hf0, Category.assoc, h0, SSet.comp_const])
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] at hδ
      exact hδ)

@[simp]
lemma ptSimplexOneToEdge_edge (p : X.PtSimplex 1 x₀) :
    (ptSimplexOneToEdge p).edge = SSet.yonedaEquiv p.map := by
  unfold ptSimplexOneToEdge
  rfl

@[simp]
lemma ptSimplexOneToEdge_const :
    ptSimplexOneToEdge (RelativeMorphism.const : X.PtSimplex 1 x₀) = SSet.Edge.id x₀ := by
  apply SSet.Edge.ext
  rw [ptSimplexOneToEdge_edge]
  change X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x₀ = X.map (SimplexCategory.σ (0 : Fin 1)).op x₀
  have h : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
    ext k
    have h1 : ((SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom k).val < 1 :=
      ((SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom k).isLt
    have h2 : ((SimplexCategory.σ (0 : Fin 1)).toOrderHom k).val < 1 :=
      ((SimplexCategory.σ (0 : Fin 1)).toOrderHom k).isLt
    omega
  rw [h]

/-- Convert a loop edge `e : X.Edge x₀ x₀` into a pointed `1`-simplex `X.PtSimplex 1 x₀`. -/
def edgeToPtSimplexOne (e : X.Edge x₀ x₀) : X.PtSimplex 1 x₀ where
  map := SSet.yonedaEquiv.symm e.edge
  comm := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨s, hs⟩
    have hs' : s ∈ (SSet.boundary.{u} 1).obj d := hs
    rw [SSet.mem_boundary_iff_notMem_range] at hs'
    obtain ⟨j, hj⟩ := hs'
    change ((SSet.yonedaEquiv.symm e.edge).app d s) =
      (SSet.const x₀ : (∂Δ[1] : SSet.{u}) ⟶ X).app d ⟨s, hs⟩
    have hconst : ∀ a, stdSimplex.asOrderHom s a = if j = 0 then 1 else 0 := by
      intro a
      fin_cases j
      · match ha : stdSimplex.asOrderHom s a with
        | ⟨0, _⟩ => exact False.elim (hj ⟨a, ha⟩)
        | ⟨1, _⟩ => rfl
      · match ha : stdSimplex.asOrderHom s a with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => exact False.elim (hj ⟨a, ha⟩)
    have hfactor : stdSimplex.objEquiv s =
        SimplexCategory.const d.unop ⦋0⦌ 0 ≫ SimplexCategory.δ j := by
      ext a
      have ha := hconst a
      change ((stdSimplex.asOrderHom s) a).val = _
      fin_cases j
      · simpa [SimplexCategory.δ, Fin.succAbove] using congrArg Fin.val ha
      · simpa [SimplexCategory.δ, Fin.succAbove] using congrArg Fin.val ha
    have h1 : (SSet.yonedaEquiv.symm e.edge).app d s =
        X.map (stdSimplex.objEquiv s).op e.edge := rfl
    rw [h1, hfactor, op_comp, Functor.map_comp_apply]
    fin_cases j
    · change X.map (SimplexCategory.const d.unop ⦋0⦌ 0).op (X.δ 0 e.edge) = _
      rw [e.tgt_eq]
      rfl
    · change X.map (SimplexCategory.const d.unop ⦋0⦌ 0).op (X.δ 1 e.edge) = _
      rw [e.src_eq]
      rfl

@[simp]
lemma edgeToPtSimplexOne_map (e : X.Edge x₀ x₀) :
    (edgeToPtSimplexOne e).map = SSet.yonedaEquiv.symm e.edge := by
  unfold edgeToPtSimplexOne
  rfl

/-- Bijection between pointed `1`-simplices at `x₀` and loop edges `X.Edge x₀ x₀`. -/
def ptSimplexOneEquivEdge (X : SSet.{u}) (x₀ : X _⦋0⦌) :
    X.PtSimplex 1 x₀ ≃ X.Edge x₀ x₀ where
  toFun := ptSimplexOneToEdge
  invFun := edgeToPtSimplexOne
  left_inv p := by
    ext : 1
    rw [edgeToPtSimplexOne_map, ptSimplexOneToEdge_edge]
    exact SSet.yonedaEquiv.symm_apply_apply p.map
  right_inv e := by
    apply SSet.Edge.ext
    rw [ptSimplexOneToEdge_edge, edgeToPtSimplexOne_map]
    exact SSet.yonedaEquiv.apply_symm_apply e.edge

lemma ptSimplexOneToEdge_pushforward' (p : X.PtSimplex 1 x₀) (f : X ⟶ Y)
    {y₀ : Y _⦋0⦌} (hf : f.app (op ⦋0⦌) x₀ = y₀) :
    ptSimplexOneToEdge (p.pushforward' f y₀ hf) =
      SSet.Edge.mk ((ptSimplexOneToEdge p).map f).edge
        (by rw [((ptSimplexOneToEdge p).map f).src_eq, hf])
        (by rw [((ptSimplexOneToEdge p).map f).tgt_eq, hf]) := by
  apply SSet.Edge.ext
  rw [ptSimplexOneToEdge_edge, SSet.PtSimplex.pushforward'_map, SSet.yonedaEquiv_comp]
  rfl

/-- A `MulStruct` of pointed `1`-simplices yields an `Edge.CompStruct` of loop edges. -/
private def compStructOfMulStruct {p q r : X.PtSimplex 1 x₀}
    (h : PtSimplex.MulStruct p q r (Fin.last 0)) :
    SSet.Edge.CompStruct (ptSimplexOneToEdge p) (ptSimplexOneToEdge q) (ptSimplexOneToEdge r) :=
  SSet.Edge.CompStruct.mk (SSet.yonedaEquiv h.map)
    (by
      rw [ptSimplexOneToEdge_edge]
      change X.δ 2 (SSet.yonedaEquiv h.map) = SSet.yonedaEquiv p.map
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
      exact congrArg SSet.yonedaEquiv h.δ_succ_succ_map)
    (by
      rw [ptSimplexOneToEdge_edge]
      change X.δ 0 (SSet.yonedaEquiv h.map) = SSet.yonedaEquiv q.map
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
      exact congrArg SSet.yonedaEquiv h.δ_castSucc_castSucc_map)
    (by
      rw [ptSimplexOneToEdge_edge]
      change X.δ 1 (SSet.yonedaEquiv h.map) = SSet.yonedaEquiv r.map
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
      exact congrArg SSet.yonedaEquiv h.δ_succ_castSucc_map)

/-- Conversely, an `Edge.CompStruct` of loop edges yields a `MulStruct` of pointed `1`-simplices. -/
private def mulStructOfCompStruct {p q r : X.PtSimplex 1 x₀}
    (h : SSet.Edge.CompStruct (ptSimplexOneToEdge p) (ptSimplexOneToEdge q)
      (ptSimplexOneToEdge r)) :
    PtSimplex.MulStruct p q r (Fin.last 0) where
  map := SSet.yonedaEquiv.symm h.simplex
  δ_castSucc_castSucc_map := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact h.d₀.trans (ptSimplexOneToEdge_edge q)
  δ_succ_castSucc_map := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact h.d₁.trans (ptSimplexOneToEdge_edge r)
  δ_succ_succ_map := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact h.d₂.trans (ptSimplexOneToEdge_edge p)
  δ_map_of_lt j hj := by simp at hj
  δ_map_of_gt j hj := by
    rw [Fin.lt_def] at hj
    have := j.isLt
    simp at hj
    omega

/-- In a Kan complex `X`, two pointed `1`-simplices at `x₀` define the same morphism in
`X.FundamentalGroupoid` if and only if they represent the same class in `π₁(X, x₀)`. -/
theorem homMk_ptSimplexOneToEdge_eq_iff [X.KanComplex] {p q : X.PtSimplex 1 x₀} :
    SSet.FundamentalGroupoid.homMk (ptSimplexOneToEdge p) =
      SSet.FundamentalGroupoid.homMk (ptSimplexOneToEdge q) ↔
    SimplicialHomotopyGroup.mk p = SimplicialHomotopyGroup.mk q := by
  constructor
  · intro heq
    have h1 := congrArg (fromFundamentalGroupoid X).map heq
    rw [fromFundamentalGroupoid_map_homMk, fromFundamentalGroupoid_map_homMk] at h1
    have h2 := congrArg (homotopyCategoryIsoEdgeHomotopyCategory X).hom.toFunctor.map h1
    rw [homotopyCategoryIsoEdgeHomotopyCategory_hom_map,
      homotopyCategoryIsoEdgeHomotopyCategory_hom_map] at h2
    have h3 : TargetHomotopic (ptSimplexOneToEdge p) (ptSimplexOneToEdge q) :=
      Quotient.exact (congrArg (EdgeHomotopyCategory.homEquiv _ _) h2)
    obtain ⟨t⟩ := h3
    rw [← ptSimplexOneToEdge_const (x₀ := x₀)] at t
    exact (SimplicialHomotopyGroup.mk_eq_mk_iff' p q).2 ⟨mulStructOfCompStruct t⟩
  · intro heq
    obtain ⟨m⟩ := (SimplicialHomotopyGroup.mk_eq_mk_iff' p q).1 heq
    have t := compStructOfMulStruct m
    have hc := t.homMk_comp
    rw [ptSimplexOneToEdge_const, SSet.FundamentalGroupoid.homMk_id, Category.comp_id] at hc
    exact hc

/-- In a Kan complex `X`, every morphism `mk x₀ ⟶ mk x₀` in `X.FundamentalGroupoid` is represented
by a pointed `1`-simplex at `x₀`. -/
theorem exists_ptSimplexOne_homMk_eq [X.KanComplex]
    (f : SSet.FundamentalGroupoid.mk x₀ ⟶ SSet.FundamentalGroupoid.mk x₀) :
    ∃ p : X.PtSimplex 1 x₀, SSet.FundamentalGroupoid.homMk (ptSimplexOneToEdge p) = f := by
  let eCat : Cat.of X.FundamentalGroupoid ≅ Cat.of (EdgeHomotopyCategory X) :=
    (homotopyCategoryIsoFundamentalGroupoid X).symm ≪≫ homotopyCategoryIsoEdgeHomotopyCategory X
  let f' : (EdgeHomotopyCategory.vertexEquiv (X := X)).symm x₀ ⟶
      (EdgeHomotopyCategory.vertexEquiv (X := X)).symm x₀ :=
    (homotopyCategoryIsoEdgeHomotopyCategory X).hom.toFunctor.map
      ((fromFundamentalGroupoid X).map f)
  obtain ⟨e', he'⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective f'
  let e : X.Edge x₀ x₀ := SSet.Edge.ofTruncated e'
  refine ⟨edgeToPtSimplexOne e, ?_⟩
  have h1 : (fromFundamentalGroupoid X).map
        (SSet.FundamentalGroupoid.homMk (ptSimplexOneToEdge (edgeToPtSimplexOne e))) =
      SSet.HomotopyCategory.homMk (ptSimplexOneToEdge (edgeToPtSimplexOne e)) :=
    fromFundamentalGroupoid_map_homMk _
  have hmap : eCat.hom.toFunctor.map
      (SSet.FundamentalGroupoid.homMk (ptSimplexOneToEdge (edgeToPtSimplexOne e))) =
      eCat.hom.toFunctor.map f := by
    have h2 : (homotopyCategoryIsoEdgeHomotopyCategory X).hom.toFunctor.map
        ((fromFundamentalGroupoid X).map
          (SSet.FundamentalGroupoid.homMk (ptSimplexOneToEdge (edgeToPtSimplexOne e)))) =
        (homotopyCategoryIsoEdgeHomotopyCategory X).hom.toFunctor.map
          (SSet.HomotopyCategory.homMk (ptSimplexOneToEdge (edgeToPtSimplexOne e))) :=
      congrArg (homotopyCategoryIsoEdgeHomotopyCategory X).hom.toFunctor.map h1
    change (homotopyCategoryIsoEdgeHomotopyCategory X).hom.toFunctor.map
      ((fromFundamentalGroupoid X).map
        (SSet.FundamentalGroupoid.homMk (ptSimplexOneToEdge (edgeToPtSimplexOne e)))) = f'
    rw [h2, homotopyCategoryIsoEdgeHomotopyCategory_hom_map]
    have hEq : (ptSimplexOneToEdge (edgeToPtSimplexOne e)).toTruncated = e' := by
      apply SSet.Truncated.Edge.ext
      rw [SSet.Edge.toTruncated_edge, ptSimplexOneToEdge_edge, edgeToPtSimplexOne_map]
      exact SSet.yonedaEquiv.apply_symm_apply e.edge
    rw [hEq, he']
  have hinv := congrArg eCat.inv.toFunctor.map hmap
  have hid : ∀ g : SSet.FundamentalGroupoid.mk x₀ ⟶ SSet.FundamentalGroupoid.mk x₀,
      eCat.inv.toFunctor.map (eCat.hom.toFunctor.map g) = g := fun g ↦ by
    have hc := Functor.congr_hom (congrArg Cat.Hom.toFunctor eCat.hom_inv_id) g
    change eCat.inv.toFunctor.map (eCat.hom.toFunctor.map g) =
      eqToHom rfl ≫ g ≫ eqToHom rfl at hc
    rw [eqToHom_refl, Category.id_comp, Category.comp_id] at hc
    exact hc
  rw [hid, hid] at hinv
  exact hinv

/-- Canonical group isomorphism `Gᵐᵒᵖ ≃* G` given by inversion `op g ↦ g⁻¹`. -/
private def mulOppositeInvEquiv (G : Type*) [Group G] : Gᵐᵒᵖ ≃* G where
  toFun g := g.unop⁻¹
  invFun g := MulOpposite.op g⁻¹
  left_inv g := by simp
  right_inv g := by simp
  map_mul' a b := by
    change (b.unop * a.unop)⁻¹ = a.unop⁻¹ * b.unop⁻¹
    exact mul_inv_rev b.unop a.unop

/-- Canonical group isomorphism `π₁(X, x₀) ≃* (End (SSet.FundamentalGroupoid.mk x₀))ᵐᵒᵖ` sending
`[p] ↦ op (End.of (homMk (ptSimplexOneToEdge p)))`. -/
def simplicialPi1EquivFundamentalGroupoidEndOp (X : SSet.{u}) [X.KanComplex] (x₀ : X _⦋0⦌) :
    SimplicialHomotopyGroup X 1 x₀ ≃* (End (SSet.FundamentalGroupoid.mk x₀))ᵐᵒᵖ := by
  let toFun : SimplicialHomotopyGroup X 1 x₀ → (End (SSet.FundamentalGroupoid.mk x₀))ᵐᵒᵖ :=
    Quot.lift (fun p ↦ MulOpposite.op (End.of (SSet.FundamentalGroupoid.homMk (ptSimplexOneToEdge p))))
      (fun p q ⟨r⟩ ↦ by
        congr 2
        exact (homMk_ptSimplexOneToEdge_eq_iff (p := p) (q := q)).2
          (SimplicialHomotopyGroup.mk_eq_mk_of_relStruct r))
  have hmul : ∀ a b, toFun (a * b) = toFun a * toFun b := by
    intro a b
    induction a using SimplicialHomotopyGroup.induction_on with | h p => ?_
    induction b using SimplicialHomotopyGroup.induction_on with | h q => ?_
    rw [SimplicialHomotopyGroup.mk_mul_mk]
    change MulOpposite.op (End.of (SSet.FundamentalGroupoid.homMk
        (ptSimplexOneToEdge (SimplicialHomotopyGroup.mulSimplex p q (Fin.last 0))))) =
      MulOpposite.op (End.of (SSet.FundamentalGroupoid.homMk (ptSimplexOneToEdge p))) *
      MulOpposite.op (End.of (SSet.FundamentalGroupoid.homMk (ptSimplexOneToEdge q)))
    rw [← MulOpposite.op_mul]
    congr 1
    apply End.ext
    change SSet.FundamentalGroupoid.homMk
        (ptSimplexOneToEdge (SimplicialHomotopyGroup.mulSimplex p q (Fin.last 0))) =
      SSet.FundamentalGroupoid.homMk (ptSimplexOneToEdge p) ≫
      SSet.FundamentalGroupoid.homMk (ptSimplexOneToEdge q)
    exact (compStructOfMulStruct (SimplicialHomotopyGroup.mulStruct p q (Fin.last 0))).homMk_comp.symm
  have hbij : Function.Bijective toFun := by
    constructor
    · intro a b hab
      induction a using SimplicialHomotopyGroup.induction_on with | h p => ?_
      induction b using SimplicialHomotopyGroup.induction_on with | h q => ?_
      have heq : SSet.FundamentalGroupoid.homMk (ptSimplexOneToEdge p) =
          SSet.FundamentalGroupoid.homMk (ptSimplexOneToEdge q) :=
        congrArg (fun z : (End (SSet.FundamentalGroupoid.mk x₀))ᵐᵒᵖ ↦ z.unop.asHom) hab
      exact homMk_ptSimplexOneToEdge_eq_iff.1 heq
    · rintro ⟨⟨f⟩⟩
      obtain ⟨p, hp⟩ := exists_ptSimplexOne_homMk_eq f
      exact ⟨SimplicialHomotopyGroup.mk p, by
        change MulOpposite.op (End.of (SSet.FundamentalGroupoid.homMk (ptSimplexOneToEdge p))) =
          MulOpposite.op (End.of f)
        rw [hp]⟩
  let φ : SimplicialHomotopyGroup X 1 x₀ →* (End (SSet.FundamentalGroupoid.mk x₀))ᵐᵒᵖ :=
    { toFun := toFun
      map_one' := by
        change MulOpposite.op (End.of (SSet.FundamentalGroupoid.homMk
          (ptSimplexOneToEdge (RelativeMorphism.const : X.PtSimplex 1 x₀)))) = 1
        rw [ptSimplexOneToEdge_const, SSet.FundamentalGroupoid.homMk_id]
        rfl
      map_mul' := hmul }
  exact MulEquiv.ofBijective φ hbij

@[simp]
lemma simplicialPi1EquivFundamentalGroupoidEndOp_mk [X.KanComplex] (p : X.PtSimplex 1 x₀) :
    simplicialPi1EquivFundamentalGroupoidEndOp X x₀ (SimplicialHomotopyGroup.mk p) =
      MulOpposite.op (End.of (SSet.FundamentalGroupoid.homMk (ptSimplexOneToEdge p))) := by
  unfold simplicialPi1EquivFundamentalGroupoidEndOp
  rfl

/-- Canonical group isomorphism `π₁(X, x₀) ≃* End (SSet.FundamentalGroupoid.mk x₀)`, sending
`[p] ↦ (End.of (homMk (ptSimplexOneToEdge p)))⁻¹`. The inversion reconciles the left-to-right
composition order of `SimplicialHomotopyGroup` with the right-to-left composition order of
`CategoryTheory.End`. -/
def simplicialPi1EquivFundamentalGroupoidEnd (X : SSet.{u}) [X.KanComplex] (x₀ : X _⦋0⦌) :
    SimplicialHomotopyGroup X 1 x₀ ≃* End (SSet.FundamentalGroupoid.mk x₀) :=
  (simplicialPi1EquivFundamentalGroupoidEndOp X x₀).trans
    (mulOppositeInvEquiv (End (SSet.FundamentalGroupoid.mk x₀)))

@[simp]
lemma simplicialPi1EquivFundamentalGroupoidEnd_mk [X.KanComplex] (p : X.PtSimplex 1 x₀) :
    simplicialPi1EquivFundamentalGroupoidEnd X x₀ (SimplicialHomotopyGroup.mk p) =
      (End.of (SSet.FundamentalGroupoid.homMk (ptSimplexOneToEdge p)))⁻¹ := by
  unfold simplicialPi1EquivFundamentalGroupoidEnd
  simp [mulOppositeInvEquiv]

/-- In any groupoid, `End x ≃* Aut x`. -/
def groupoidEndEquivAut {C : Type*} [Groupoid C] (x : C) : End x ≃* Aut x where
  toFun f := Aut.of (asIso f.asHom)
  invFun e := End.of e.asIso.hom
  left_inv _ := rfl
  right_inv e := by
    apply Aut.ext
    apply Iso.ext
    rfl
  map_mul' f g := by
    apply Aut.ext
    apply Iso.ext
    rfl

/-- Canonical group isomorphism `π₁(X, x₀) ≃* Aut (SSet.FundamentalGroupoid.mk x₀)`. -/
def simplicialPi1EquivFundamentalGroupoidAut (X : SSet.{u}) [X.KanComplex] (x₀ : X _⦋0⦌) :
    SimplicialHomotopyGroup X 1 x₀ ≃* Aut (SSet.FundamentalGroupoid.mk x₀) :=
  (simplicialPi1EquivFundamentalGroupoidEnd X x₀).trans
    (groupoidEndEquivAut (SSet.FundamentalGroupoid.mk x₀))

/-- Naturality of `simplicialPi1EquivFundamentalGroupoidEnd` under any simplicial map `f : X ⟶ Y`
between Kan complexes. -/
theorem simplicialPi1EquivFundamentalGroupoidEnd_map [X.KanComplex] [Y.KanComplex]
    (f : X ⟶ Y) (x₀ : X _⦋0⦌) (γ : SimplicialHomotopyGroup X 1 x₀) :
    simplicialPi1EquivFundamentalGroupoidEnd Y (f.app (op ⦋0⦌) x₀)
        (SimplicialHomotopyGroup.mapMonoidHom f (f.app (op ⦋0⦌) x₀) rfl γ) =
      (SSet.mapFundamentalGroupoid f).mapEnd (SSet.FundamentalGroupoid.mk x₀)
        (simplicialPi1EquivFundamentalGroupoidEnd X x₀ γ) := by
  induction γ using SimplicialHomotopyGroup.induction_on with | h p => ?_
  rw [SimplicialHomotopyGroup.mapMonoidHom_apply, SimplicialHomotopyGroup.map_mk,
    simplicialPi1EquivFundamentalGroupoidEnd_mk, simplicialPi1EquivFundamentalGroupoidEnd_mk,
    map_inv]
  congr 1
  apply End.ext
  change SSet.FundamentalGroupoid.homMk (ptSimplexOneToEdge (p.pushforward' f _ rfl)) =
    (SSet.mapFundamentalGroupoid f).map (SSet.FundamentalGroupoid.homMk (ptSimplexOneToEdge p))
  rw [SSet.mapFundamentalGroupoid_map_homMk]
  exact congrArg SSet.FundamentalGroupoid.homMk (ptSimplexOneToEdge_pushforward' p f rfl)

end FundamentalGroupComparison

/-! ### Part 2: `BG G`, its fundamental groupoid, and `π₁(BG G)` -/

section BGProperties

variable (G : Type u) [Group G]

/-- The unique `0`-simplex of `BG G = nerve (SingleObj G)`. -/
def bgBasepoint : (BG G) _⦋0⦌ :=
  ComposableArrows.mk₀ (SingleObj.star G)

/-- `BG G` has a unique `0`-simplex. -/
instance bg_unique_zero : Unique ((BG G) _⦋0⦌) where
  default := bgBasepoint G
  uniq _ := ComposableArrows.ext₀ rfl

/-- `BG G` is connected (`IsConnected`). -/
instance bg_isConnected : (BG G).IsConnected where
  nonempty := ⟨bgBasepoint G⟩
  allEq a b := by
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
    rw [Subsingleton.elim x y]

/-- The pointed `1`-simplex of `BG G` labelled by `g : G`. -/
def bgLoop (g : G) : (BG G).PtSimplex 1 (bgBasepoint G) :=
  edgeToPtSimplexOne
    (SSet.Edge.mk
      (ComposableArrows.mk₁ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) g)
      (Subsingleton.elim _ _) (Subsingleton.elim _ _))

@[simp]
lemma yonedaEquiv_bgLoop (g : G) :
    SSet.yonedaEquiv (bgLoop G g).map =
      (ComposableArrows.mk₁ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) g : (BG G) _⦋1⦌) := by
  unfold bgLoop
  rw [edgeToPtSimplexOne_map]
  exact SSet.yonedaEquiv.apply_symm_apply _

@[simp]
lemma ptSimplexOneToEdge_bgLoop_edge (g : G) :
    (ptSimplexOneToEdge (bgLoop G g)).edge =
      (ComposableArrows.mk₁ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) g : (BG G) _⦋1⦌) := by
  rw [ptSimplexOneToEdge_edge, yonedaEquiv_bgLoop]

/-- Small model of `SingleObj G` with both objects and morphisms in universe `u`, so that
`nerveAdjunction : hoFunctor.{u} ⊣ nerveFunctor.{u, u}` applies in all universes `u`. -/
private abbrev SmallSingleObj (G : Type u) [Group G] : Type u :=
  AsSmall.{u} (SingleObj G)

/-- Isomorphism `BG G ≅ nerveFunctor.obj (Cat.of (AsSmall.{u} (SingleObj G)))` identifying
`BG G` with the nerve of the universe-lifted single-object category. -/
private def asSmallBGIso (G : Type u) [Group G] :
    BG G ≅ nerveFunctor.obj (Cat.of (SmallSingleObj G)) where
  hom :=
    { app := fun _ ↦ ↾fun x ↦ x ⋙ AsSmall.up
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun _ ↦ ↾fun x ↦ x ⋙ AsSmall.down
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Explicit functor equality for the counit of `nerveAdjunction`. -/
private lemma nerveAdjunction_counit_eq {C : Type u} [SmallCategory C] :
    (nerveAdjunction.counit.app (Cat.of C)).toFunctor =
      SSet.Truncated.HomotopyCategory.descOfTruncation (𝟙 ((SSet.truncation 2).obj (nerve C))) := by
  have h1 : nerveAdjunction.counit.app (Cat.of C) =
      (nerveAdjunction.homEquiv (nerveFunctor.obj (Cat.of C)) (Cat.of C)).symm
        (𝟙 (nerveFunctor.obj (Cat.of C))) := by
    rw [Adjunction.homEquiv_symm_apply, CategoryTheory.Functor.map_id, Category.id_comp]
  have htri : ((SSet.coskAdj 2).homEquiv (nerveFunctor.obj (Cat.of C))
      (Nerve.nerveFunctor₂.obj (Cat.of C))).symm
      (𝟙 (nerveFunctor.obj (Cat.of C)) ≫ Nerve.cosk₂Iso.hom.app (Cat.of C)) =
      𝟙 ((SSet.truncation 2).obj (nerveFunctor.obj (Cat.of C))) := by
    rw [Category.id_comp, Adjunction.homEquiv_symm_apply]
    exact (SSet.coskAdj 2).left_triangle_components (nerveFunctor.obj (Cat.of C))
  have h2 : (nerveAdjunction.homEquiv (nerveFunctor.obj (Cat.of C)) (Cat.of C)).symm
      (𝟙 (nerveFunctor.obj (Cat.of C))) =
      (SSet.Truncated.HomotopyCategory.descOfTruncation
        (𝟙 ((SSet.truncation 2).obj (nerve C)))).toCatHom := by
    have hof := Adjunction.homEquiv_ofNatIsoRight_symm_apply
      ((SSet.coskAdj 2).comp SSet.Truncated.nerve₂Adj) Nerve.cosk₂Iso.symm
      (𝟙 (nerveFunctor.obj (Cat.of C)))
    refine hof.trans ?_
    rw [Adjunction.comp_homEquiv, Equiv.symm_trans_apply]
    change (SSet.Truncated.nerve₂Adj.homEquiv ((SSet.truncation 2).obj (nerveFunctor.obj (Cat.of C)))
        (Cat.of C)).symm
      (((SSet.coskAdj 2).homEquiv (nerveFunctor.obj (Cat.of C))
          (Nerve.nerveFunctor₂.obj (Cat.of C))).symm
        (𝟙 (nerveFunctor.obj (Cat.of C)) ≫ Nerve.cosk₂Iso.hom.app (Cat.of C))) = _
    rw [htri]
    simp [SSet.Truncated.nerve₂Adj, SSet.Truncated.HomotopyCategory.functorEquiv]
    rfl
  exact congrArg Cat.Hom.toFunctor (h1.trans h2)

/-- Canonical isomorphism of categories between `(BG G).FundamentalGroupoid` and
`AsSmall.{u} (SingleObj G)`. -/
private def bgFundamentalGroupoidIsoSmall :
    Cat.of (BG G).FundamentalGroupoid ≅ Cat.of (SmallSingleObj G) :=
  (homotopyCategoryIsoFundamentalGroupoid (BG G)).symm ≪≫
    SSet.hoFunctor.mapIso (asSmallBGIso G) ≪≫
    nerveFunctorCompHoFunctorIso.app (Cat.of (SmallSingleObj G))

/-- Canonical equivalence of categories `(BG G).FundamentalGroupoid ≌ SingleObj G`. -/
def bgFundamentalGroupoidEquivSingleObj :
    (BG G).FundamentalGroupoid ≌ SingleObj G :=
  (Cat.equivOfIso (bgFundamentalGroupoidIsoSmall G)).trans AsSmall.equiv.symm

@[simp]
lemma bgFundamentalGroupoidEquivSingleObj_functor_map_homMk
    {x y : (BG G) _⦋0⦌} (e : (BG G).Edge x y) :
    (bgFundamentalGroupoidEquivSingleObj G).functor.map
        (SSet.FundamentalGroupoid.homMk e) =
      nerve.homEquiv e := by
  change AsSmall.down.map
      ((nerveAdjunction.counit.app (Cat.of (SmallSingleObj G))).toFunctor.map
        ((SSet.hoFunctor.map (asSmallBGIso G).hom).toFunctor.map
          ((fromFundamentalGroupoid (BG G)).map (SSet.FundamentalGroupoid.homMk e)))) = _
  rw [fromFundamentalGroupoid_map_homMk]
  let e0 : (nerve (SmallSingleObj G)).Edge
      ((asSmallBGIso G).hom.app (op ⦋0⦌) x) ((asSmallBGIso G).hom.app (op ⦋0⦌) y) :=
    SSet.Edge.mk ((asSmallBGIso G).hom.app (op ⦋1⦌) e.edge)
      (e.map (asSmallBGIso G).hom).src_eq (e.map (asSmallBGIso G).hom).tgt_eq
  change AsSmall.down.map
      ((nerveAdjunction.counit.app (Cat.of (SmallSingleObj G))).toFunctor.map
        (SSet.HomotopyCategory.homMk e0)) = _
  have hc := congrArg AsSmall.down.map
    (Functor.congr_hom (nerveAdjunction_counit_eq (C := SmallSingleObj G))
      (SSet.HomotopyCategory.homMk e0))
  have hdesc : AsSmall.down.map
      ((SSet.Truncated.HomotopyCategory.descOfTruncation
        (𝟙 ((SSet.truncation 2).obj (nerve (SmallSingleObj G))))).map
          (SSet.HomotopyCategory.homMk e0)) = nerve.homEquiv e := by
    have hd := SSet.Truncated.HomotopyCategory.descOfTruncation_map_homMk
      (𝟙 ((SSet.truncation 2).obj (nerve (SmallSingleObj G)))) e0.toTruncated
    exact (congrArg AsSmall.down.map hd).trans rfl
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map] at hc
  change AsSmall.down.map
      ((nerveAdjunction.counit.app (Cat.of (SmallSingleObj G))).toFunctor.map
        (SSet.HomotopyCategory.homMk e0)) =
      eqToHom rfl ≫
        AsSmall.down.map
          ((SSet.Truncated.HomotopyCategory.descOfTruncation
            (𝟙 ((SSet.truncation 2).obj (nerve (SmallSingleObj G))))).map
              (SSet.HomotopyCategory.homMk e0)) ≫
        eqToHom rfl at hc
  rw [eqToHom_refl, Category.id_comp] at hc
  exact (hc.trans (Category.comp_id _)).trans hdesc

/-- Canonical group isomorphism `π₁(BG G, bgBasepoint G) ≃* G`, sending `[bgLoop G g] ↦ g⁻¹`
and `g ↦ [bgLoop G g⁻¹]`. -/
def bgPi1Equiv : SimplicialHomotopyGroup (BG G) 1 (bgBasepoint G) ≃* G := by
  let E := bgFundamentalGroupoidEquivSingleObj G
  let endEquiv : End (SSet.FundamentalGroupoid.mk (bgBasepoint G)) ≃* End (SingleObj.star G) :=
    MulEquiv.ofBijective (E.functor.mapEnd (SSet.FundamentalGroupoid.mk (bgBasepoint G))) ⟨by
      intro a b hab
      apply End.ext
      exact E.functor.map_injective (congrArg End.asHom hab), by
      intro b
      let x₀ : (BG G).FundamentalGroupoid := SSet.FundamentalGroupoid.mk (bgBasepoint G)
      obtain ⟨f, hf⟩ := E.functor.map_surjective (X := x₀) (Y := x₀) b.asHom
      exact ⟨End.of f, End.ext hf⟩⟩
  exact (simplicialPi1EquivFundamentalGroupoidEnd (BG G) (bgBasepoint G)).trans
    (endEquiv.trans (SingleObj.toEnd G).symm)

@[simp]
lemma bgPi1Equiv_mk_bgLoop (g : G) :
    bgPi1Equiv G (SimplicialHomotopyGroup.mk (bgLoop G g)) = g⁻¹ := by
  let x₀ : (BG G).FundamentalGroupoid := SSet.FundamentalGroupoid.mk (bgBasepoint G)
  have h1 : bgPi1Equiv G (SimplicialHomotopyGroup.mk (bgLoop G g)) =
      (SingleObj.toEnd G).symm
        ((bgFundamentalGroupoidEquivSingleObj G).functor.mapEnd x₀
          ((End.of (SSet.FundamentalGroupoid.homMk (ptSimplexOneToEdge (bgLoop G g))))⁻¹)) := rfl
  rw [h1, map_inv, map_inv]
  congr 1
  change (bgFundamentalGroupoidEquivSingleObj G).functor.map
      (SSet.FundamentalGroupoid.homMk (ptSimplexOneToEdge (bgLoop G g))) = g
  rw [bgFundamentalGroupoidEquivSingleObj_functor_map_homMk]
  have h : ptSimplexOneToEdge (bgLoop G g) =
      nerve.edgeMk (x := SingleObj.star G) (y := SingleObj.star G) g := by
    apply SSet.Edge.ext
    exact ptSimplexOneToEdge_bgLoop_edge G g
  exact (congrArg nerve.homEquiv h).trans
    (nerve.homEquiv_edgeMk (x := SingleObj.star G) (y := SingleObj.star G) g)

@[simp]
lemma bgPi1Equiv_symm_apply (g : G) :
    (bgPi1Equiv G).symm g = SimplicialHomotopyGroup.mk (bgLoop G g⁻¹) := by
  apply (bgPi1Equiv G).injective
  rw [MulEquiv.apply_symm_apply, bgPi1Equiv_mk_bgLoop, inv_inv]

/-- Naturality of `bgPi1Equiv` under `nerveMap φ.toFunctor : BG G ⟶ BG H`. -/
theorem bgPi1Equiv_mapMonoidHom_nerveMap {H : Type u} [Group H] (φ : G →* H)
    (γ : SimplicialHomotopyGroup (BG G) 1 (bgBasepoint G)) :
    bgPi1Equiv H (SimplicialHomotopyGroup.mapMonoidHom (nerveMap φ.toFunctor)
        (bgBasepoint H) (Subsingleton.elim _ _) γ) =
      φ (bgPi1Equiv G γ) := by
  obtain ⟨g, rfl⟩ := (bgPi1Equiv G).symm.surjective γ
  rw [bgPi1Equiv_symm_apply, SimplicialHomotopyGroup.mapMonoidHom_apply,
    SimplicialHomotopyGroup.map_mk, bgPi1Equiv_mk_bgLoop, inv_inv]
  have hp : (bgLoop G g⁻¹).pushforward' (nerveMap φ.toFunctor) (bgBasepoint H)
      (Subsingleton.elim _ _) = bgLoop H (φ g⁻¹) := by
    ext : 1
    apply SSet.yonedaEquiv.injective
    rw [SSet.PtSimplex.pushforward'_map, SSet.yonedaEquiv_comp, yonedaEquiv_bgLoop,
      yonedaEquiv_bgLoop]
    exact nerveMap_app_mk₁ φ.toFunctor
      (x := SingleObj.star G) (y := SingleObj.star G) g⁻¹
  rw [hp, bgPi1Equiv_mk_bgLoop, map_inv, inv_inv]

end BGProperties

/-! ### Part 3: Connected groupoid retraction and the classifying map `X ⟶ BG G` -/

section ClassifyingMapConstruction

/-- Every simplicial set whose geometric realization is preconnected has a subsingleton `π₀`. -/
theorem isPreconnected_of_preconnectedSpace_realization (X : SSet.{u}) [PreconnectedSpace |X|] :
    X.IsPreconnected := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
  rw [← realizedLabel_vertex X x, ← realizedLabel_vertex X y]
  exact (realizedLabel X).hom.continuous.isConst_of_preconnectedSpace _ _

/-- Every simplicial set whose geometric realization is path-connected is connected. -/
theorem isPreconnected_of_pathConnectedSpace_realization (X : SSet.{u}) [PathConnectedSpace |X|] :
    X.IsPreconnected :=
  isPreconnected_of_preconnectedSpace_realization X

/-- In a preconnected simplicial set, every vertex is joined to the basepoint `x₀` in
`X.FundamentalGroupoid`. -/
theorem nonempty_fundamentalGroupoid_hom_of_isPreconnected {X : SSet.{u}} [X.IsPreconnected]
    (x₀ y : X _⦋0⦌) :
    Nonempty (SSet.FundamentalGroupoid.mk x₀ ⟶ SSet.FundamentalGroupoid.mk y) := by
  have heqv : Relation.EqvGen (SSet.π₀Rel (X := X)) x₀ y :=
    (SSet.π₀.mk_eq_mk_iff x₀ y).1 (Subsingleton.elim _ _)
  induction heqv with
  | rel a b h =>
    obtain ⟨e⟩ := h
    exact ⟨SSet.FundamentalGroupoid.homMk e⟩
  | refl a => exact ⟨𝟙 (SSet.FundamentalGroupoid.mk a)⟩
  | symm a b _ ih =>
    obtain ⟨f⟩ := ih
    exact ⟨Groupoid.inv f⟩
  | trans a b c _ _ ih₁ ih₂ =>
    obtain ⟨f⟩ := ih₁
    obtain ⟨g⟩ := ih₂
    exact ⟨f ≫ g⟩

/-- A chosen path in `X.FundamentalGroupoid` from `mk x₀` to `mk y`, normalized to be `𝟙 (mk x₀)`
at `y = x₀`. -/
private def connectingHom (X : SSet.{u}) [X.IsPreconnected] (x₀ y : X _⦋0⦌) :
    SSet.FundamentalGroupoid.mk x₀ ⟶ SSet.FundamentalGroupoid.mk y := by
  classical
  exact if h : y = x₀ then eqToHom (by subst h; rfl)
    else (nonempty_fundamentalGroupoid_hom_of_isPreconnected x₀ y).some

private lemma connectingHom_self (X : SSet.{u}) [X.IsPreconnected] (x₀ : X _⦋0⦌) :
    connectingHom X x₀ x₀ = 𝟙 (SSet.FundamentalGroupoid.mk x₀) := by
  unfold connectingHom
  simp

/-- Retraction functor `X.FundamentalGroupoid ⥤ SingleObj (End (mk x₀))` obtained by conjugating
every morphism along the chosen basepoint paths. -/
def fundamentalGroupoidToSingleObjEnd (X : SSet.{u}) [X.IsPreconnected] (x₀ : X _⦋0⦌) :
    X.FundamentalGroupoid ⥤ SingleObj (End (SSet.FundamentalGroupoid.mk x₀)) where
  obj _ := SingleObj.star _
  map {y z} f := End.of (connectingHom X x₀ y.pt ≫ f ≫ Groupoid.inv (connectingHom X x₀ z.pt))
  map_id y := by
    change End.of (connectingHom X x₀ y.pt ≫ 𝟙 _ ≫ Groupoid.inv (connectingHom X x₀ y.pt)) = 1
    rw [Category.id_comp, Groupoid.comp_inv]
    rfl
  map_comp {x y z} f g := by
    apply End.ext
    change connectingHom X x₀ x.pt ≫ (f ≫ g) ≫ Groupoid.inv (connectingHom X x₀ z.pt) =
      (connectingHom X x₀ x.pt ≫ f ≫ Groupoid.inv (connectingHom X x₀ y.pt)) ≫
        (connectingHom X x₀ y.pt ≫ g ≫ Groupoid.inv (connectingHom X x₀ z.pt))
    simp only [Category.assoc]
    rw [← Category.assoc (Groupoid.inv (connectingHom X x₀ y.pt)) (connectingHom X x₀ y.pt),
      Groupoid.inv_comp, Category.id_comp]

@[simp]
lemma fundamentalGroupoidToSingleObjEnd_map_at_basepoint (X : SSet.{u}) [X.IsPreconnected]
    (x₀ : X _⦋0⦌) (f : SSet.FundamentalGroupoid.mk x₀ ⟶ SSet.FundamentalGroupoid.mk x₀) :
    (fundamentalGroupoidToSingleObjEnd X x₀).map f = End.of f := by
  change End.of (connectingHom X x₀ x₀ ≫ f ≫ Groupoid.inv (connectingHom X x₀ x₀)) = End.of f
  rw [connectingHom_self, Groupoid.inv_eq_inv, IsIso.inv_id, Category.id_comp, Category.comp_id]

/-- For a connected simplicial set `(X, x₀)`, `fundamentalGroupoidToSingleObjEnd X x₀` is an
equivalence of groupoids `X.FundamentalGroupoid ≌ SingleObj (End (mk x₀))`. -/
def fundamentalGroupoidEquivSingleObjEnd (X : SSet.{u}) [X.IsPreconnected] (x₀ : X _⦋0⦌) :
    X.FundamentalGroupoid ≌ SingleObj (End (SSet.FundamentalGroupoid.mk x₀)) where
  functor := fundamentalGroupoidToSingleObjEnd X x₀
  inverse := SingleObj.functor (MonoidHom.id (End (SSet.FundamentalGroupoid.mk x₀)))
  unitIso := NatIso.ofComponents (fun y ↦ asIso (Groupoid.inv (connectingHom X x₀ y.pt)))
    (fun {y z} f ↦ by
      change f ≫ Groupoid.inv (connectingHom X x₀ z.pt) =
        Groupoid.inv (connectingHom X x₀ y.pt) ≫
          (connectingHom X x₀ y.pt ≫ f ≫ Groupoid.inv (connectingHom X x₀ z.pt))
      rw [← Category.assoc, Groupoid.inv_comp, Category.id_comp])
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {x y} g ↦ by
    change End.of (connectingHom X x₀ x₀ ≫ g.asHom ≫ Groupoid.inv (connectingHom X x₀ x₀)) ≫
        𝟙 (SingleObj.star _) = 𝟙 (SingleObj.star _) ≫ g
    rw [Category.comp_id, Category.id_comp, connectingHom_self, Groupoid.inv_eq_inv,
      IsIso.inv_id, Category.id_comp, Category.comp_id]
    rfl)
  functor_unitIso_comp y := by
    change (fundamentalGroupoidToSingleObjEnd X x₀).map
        (Groupoid.inv (connectingHom X x₀ y.pt)) ≫ 𝟙 (SingleObj.star _) = 𝟙 (SingleObj.star _)
    refine (Category.comp_id _).trans ?_
    apply End.ext
    change connectingHom X x₀ y.pt ≫ Groupoid.inv (connectingHom X x₀ y.pt) ≫
        Groupoid.inv (connectingHom X x₀ x₀) = 𝟙 _
    simp only [connectingHom_self, Groupoid.inv_eq_inv, IsIso.inv_id, Category.comp_id,
      IsIso.hom_inv_id]

/-- Naturality of `toFundamentalGroupoid` under any morphism of simplicial sets. -/
private lemma toFundamentalGroupoid_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    (SSet.hoFunctor.map f).toFunctor ⋙ toFundamentalGroupoid Y =
      toFundamentalGroupoid X ⋙ SSet.mapFundamentalGroupoid f := by
  refine SSet.Truncated.HomotopyCategory.functor_ext (fun _ ↦ rfl) ?_
  intro x y e
  let e' : X.Edge x y := SSet.Edge.ofTruncated e
  have h1 : (toFundamentalGroupoid X).map (SSet.HomotopyCategory.homMk e') =
      SSet.FundamentalGroupoid.homMk e' := toFundamentalGroupoid_map_homMk e'
  have h2 : (SSet.hoFunctor.map f).toFunctor.map (SSet.HomotopyCategory.homMk e') =
      SSet.HomotopyCategory.homMk (e'.map f) := rfl
  have h3 := congrArg (toFundamentalGroupoid Y).map h2
  have h4 := congrArg (SSet.mapFundamentalGroupoid f).map h1
  change (toFundamentalGroupoid Y).map
      ((SSet.hoFunctor.map f).toFunctor.map (SSet.HomotopyCategory.homMk e')) =
    𝟙 _ ≫ (SSet.mapFundamentalGroupoid f).map
      ((toFundamentalGroupoid X).map (SSet.HomotopyCategory.homMk e')) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  exact h3.trans ((toFundamentalGroupoid_map_homMk (e'.map f)).trans
    ((SSet.mapFundamentalGroupoid_map_homMk f e').symm.trans h4.symm))

/-- Turn any functor `F : X.FundamentalGroupoid ⥤ SingleObj G` into a simplicial map
`X ⟶ BG G` via `nerveAdjunction` and `toFundamentalGroupoid`. -/
def mapToBGOfFundamentalGroupoidFunctor {X : SSet.{u}} {G : Type u} [Group G]
    (F : X.FundamentalGroupoid ⥤ SingleObj G) : X ⟶ BG G :=
  nerveAdjunction.homEquiv X (Cat.of (SmallSingleObj G))
    (toFundamentalGroupoid X ⋙ F ⋙ AsSmall.up).toCatHom ≫ (asSmallBGIso G).inv

/-- On a Kan complex, `mapToBGOfFundamentalGroupoidFunctor F` recovers `F` on fundamental
groupoids via `bgFundamentalGroupoidEquivSingleObj G`. -/
theorem mapFundamentalGroupoid_mapToBGOfFundamentalGroupoidFunctor
    {X : SSet.{u}} [X.KanComplex] {G : Type u} [Group G]
    (F : X.FundamentalGroupoid ⥤ SingleObj G) :
    SSet.mapFundamentalGroupoid (mapToBGOfFundamentalGroupoidFunctor F) ⋙
        (bgFundamentalGroupoidEquivSingleObj G).functor = F := by
  let ψ : X ⟶ nerveFunctor.obj (Cat.of (SmallSingleObj G)) :=
    nerveAdjunction.homEquiv X (Cat.of (SmallSingleObj G))
      (toFundamentalGroupoid X ⋙ F ⋙ AsSmall.up).toCatHom
  have hα : mapToBGOfFundamentalGroupoidFunctor F ≫ (asSmallBGIso G).hom = ψ := by
    unfold mapToBGOfFundamentalGroupoidFunctor
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hadj : SSet.hoFunctor.map ψ ≫
      nerveAdjunction.counit.app (Cat.of (SmallSingleObj G)) =
      (toFundamentalGroupoid X ⋙ F ⋙ AsSmall.up).toCatHom :=
    (nerveAdjunction.homEquiv_symm_apply X (Cat.of (SmallSingleObj G)) ψ).symm.trans
      ((nerveAdjunction.homEquiv X (Cat.of (SmallSingleObj G))).symm_apply_apply _)
  have hbg : (bgFundamentalGroupoidIsoSmall G).hom =
      (homotopyCategoryIsoFundamentalGroupoid (BG G)).inv ≫
      SSet.hoFunctor.map (asSmallBGIso G).hom ≫
      nerveAdjunction.counit.app (Cat.of (SmallSingleObj G)) := by
    unfold bgFundamentalGroupoidIsoSmall
    rfl
  have h1 : (homotopyCategoryIsoFundamentalGroupoid X).hom ≫
      (SSet.mapFundamentalGroupoid (mapToBGOfFundamentalGroupoidFunctor F)).toCatHom ≫
      (bgFundamentalGroupoidIsoSmall G).hom =
      (homotopyCategoryIsoFundamentalGroupoid X).hom ≫ (F ⋙ AsSmall.up).toCatHom := by
    calc (homotopyCategoryIsoFundamentalGroupoid X).hom ≫
          (SSet.mapFundamentalGroupoid (mapToBGOfFundamentalGroupoidFunctor F)).toCatHom ≫
          (bgFundamentalGroupoidIsoSmall G).hom
        = ((homotopyCategoryIsoFundamentalGroupoid X).hom ≫
            (SSet.mapFundamentalGroupoid (mapToBGOfFundamentalGroupoidFunctor F)).toCatHom) ≫
            (homotopyCategoryIsoFundamentalGroupoid (BG G)).inv ≫
            SSet.hoFunctor.map (asSmallBGIso G).hom ≫
            nerveAdjunction.counit.app (Cat.of (SmallSingleObj G)) := by
              rw [hbg, Category.assoc]
      _ = (SSet.hoFunctor.map (mapToBGOfFundamentalGroupoidFunctor F) ≫
            (homotopyCategoryIsoFundamentalGroupoid (BG G)).hom) ≫
            (homotopyCategoryIsoFundamentalGroupoid (BG G)).inv ≫
            SSet.hoFunctor.map (asSmallBGIso G).hom ≫
            nerveAdjunction.counit.app (Cat.of (SmallSingleObj G)) := by
              congr 1
              apply Cat.Hom.ext
              exact (toFundamentalGroupoid_naturality (mapToBGOfFundamentalGroupoidFunctor F)).symm
      _ = (SSet.hoFunctor.map (mapToBGOfFundamentalGroupoidFunctor F) ≫
            SSet.hoFunctor.map (asSmallBGIso G).hom) ≫
            nerveAdjunction.counit.app (Cat.of (SmallSingleObj G)) := by
              simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = SSet.hoFunctor.map ψ ≫
            nerveAdjunction.counit.app (Cat.of (SmallSingleObj G)) := by
              rw [← Functor.map_comp, hα]
      _ = (homotopyCategoryIsoFundamentalGroupoid X).hom ≫ (F ⋙ AsSmall.up).toCatHom := hadj
  have hSmall : SSet.mapFundamentalGroupoid (mapToBGOfFundamentalGroupoidFunctor F) ⋙
      (bgFundamentalGroupoidIsoSmall G).hom.toFunctor = F ⋙ AsSmall.up :=
    congrArg Cat.Hom.toFunctor ((cancel_epi (homotopyCategoryIsoFundamentalGroupoid X).hom).1 h1)
  change (SSet.mapFundamentalGroupoid (mapToBGOfFundamentalGroupoidFunctor F) ⋙
      (bgFundamentalGroupoidIsoSmall G).hom.toFunctor) ⋙ AsSmall.down = F
  rw [hSmall]
  rfl

private lemma bgPi1Equiv_mapMonoidHom_of_eq {X : SSet.{u}} [X.KanComplex] {G : Type u} [Group G]
    (α : X ⟶ BG G) (x₀ : X _⦋0⦌) (y₀ : (BG G) _⦋0⦌) (hy : α.app (op ⦋0⦌) x₀ = y₀)
    (γ : SimplicialHomotopyGroup X 1 x₀) :
    (bgFundamentalGroupoidEquivSingleObj G).functor.mapEnd (SSet.FundamentalGroupoid.mk y₀)
      (simplicialPi1EquivFundamentalGroupoidEnd (BG G) y₀
        (SimplicialHomotopyGroup.mapMonoidHom α y₀ hy γ)) =
    (SSet.mapFundamentalGroupoid α ⋙ (bgFundamentalGroupoidEquivSingleObj G).functor).mapEnd
      (SSet.FundamentalGroupoid.mk x₀)
      (simplicialPi1EquivFundamentalGroupoidEnd X x₀ γ) := by
  subst hy
  rw [simplicialPi1EquivFundamentalGroupoidEnd_map]
  rfl

/-- Exact `π₁` formula for `mapToBGOfFundamentalGroupoidFunctor F` at any vertex `x₀`. -/
theorem bgPi1Equiv_mapMonoidHom_mapToBGOfFundamentalGroupoidFunctor
    {X : SSet.{u}} [X.KanComplex] {G : Type u} [Group G]
    (F : X.FundamentalGroupoid ⥤ SingleObj G) (x₀ : X _⦋0⦌)
    (γ : SimplicialHomotopyGroup X 1 x₀) :
    bgPi1Equiv G (SimplicialHomotopyGroup.mapMonoidHom (mapToBGOfFundamentalGroupoidFunctor F)
        (bgBasepoint G) (Subsingleton.elim _ _) γ) =
      (SingleObj.toEnd G).symm (F.mapEnd (SSet.FundamentalGroupoid.mk x₀)
        (simplicialPi1EquivFundamentalGroupoidEnd X x₀ γ)) := by
  let α := mapToBGOfFundamentalGroupoidFunctor F
  have h1 : bgPi1Equiv G (SimplicialHomotopyGroup.mapMonoidHom α
        (bgBasepoint G) (Subsingleton.elim _ _) γ) =
      (SingleObj.toEnd G).symm
        ((bgFundamentalGroupoidEquivSingleObj G).functor.mapEnd
            (SSet.FundamentalGroupoid.mk (bgBasepoint G))
          (simplicialPi1EquivFundamentalGroupoidEnd (BG G) (bgBasepoint G)
            (SimplicialHomotopyGroup.mapMonoidHom α
              (bgBasepoint G) (Subsingleton.elim _ _) γ))) := rfl
  rw [h1, bgPi1Equiv_mapMonoidHom_of_eq α x₀ (bgBasepoint G) (Subsingleton.elim _ _) γ]
  congr 1
  apply End.ext
  have hF := mapFundamentalGroupoid_mapToBGOfFundamentalGroupoidFunctor F
  have hcongr := Functor.congr_hom hF (simplicialPi1EquivFundamentalGroupoidEnd X x₀ γ).asHom
  change (SSet.mapFundamentalGroupoid α ⋙ (bgFundamentalGroupoidEquivSingleObj G).functor).map
      (simplicialPi1EquivFundamentalGroupoidEnd X x₀ γ).asHom =
    eqToHom rfl ≫ F.map (simplicialPi1EquivFundamentalGroupoidEnd X x₀ γ).asHom ≫ eqToHom rfl
    at hcongr
  rw [eqToHom_refl, Category.id_comp, Category.comp_id] at hcongr
  exact hcongr

/-- If `F : X.FundamentalGroupoid ⥤ SingleObj G` is an equivalence of categories, then
`mapToBGOfFundamentalGroupoidFunctor F` induces an equivalence on fundamental groupoids. -/
theorem isEquivalence_mapFundamentalGroupoid_mapToBGOfFundamentalGroupoidFunctor
    {X : SSet.{u}} [X.KanComplex] {G : Type u} [Group G]
    (F : X.FundamentalGroupoid ⥤ SingleObj G) [F.IsEquivalence] :
    (SSet.mapFundamentalGroupoid (mapToBGOfFundamentalGroupoidFunctor F)).IsEquivalence := by
  have hF := mapFundamentalGroupoid_mapToBGOfFundamentalGroupoidFunctor F
  have hIso : SSet.mapFundamentalGroupoid (mapToBGOfFundamentalGroupoidFunctor F) ≅
      F ⋙ (bgFundamentalGroupoidEquivSingleObj G).inverse :=
    (Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft _ (bgFundamentalGroupoidEquivSingleObj G).unitIso ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (eqToIso hF) _
  exact Functor.isEquivalence_of_iso hIso.symm

/-! ### Part 4: Headline classifying maps `X ⟶ BG G` with `π₁` identification -/

section HeadlineClassifyingMaps

variable (X : SSet.{u}) [X.KanComplex] [X.IsPreconnected] (x₀ : X _⦋0⦌)

/-- **Classifying map into `BG (End (mk x₀))`**: for any pointed connected Kan complex `(X, x₀)`,
the classifying map `X ⟶ BG (End (SSet.FundamentalGroupoid.mk x₀))`. -/
def classifyingMapEnd : X ⟶ BG (End (SSet.FundamentalGroupoid.mk x₀)) :=
  mapToBGOfFundamentalGroupoidFunctor (fundamentalGroupoidToSingleObjEnd X x₀)

omit [X.KanComplex] in
theorem classifyingMapEnd_basepoint :
    (classifyingMapEnd X x₀).app (op ⦋0⦌) x₀ =
      bgBasepoint (End (SSet.FundamentalGroupoid.mk x₀)) :=
  Subsingleton.elim _ _

theorem bgPi1Equiv_mapMonoidHom_classifyingMapEnd (γ : SimplicialHomotopyGroup X 1 x₀) :
    bgPi1Equiv (End (SSet.FundamentalGroupoid.mk x₀))
        (SimplicialHomotopyGroup.mapMonoidHom (classifyingMapEnd X x₀)
          (bgBasepoint _) (classifyingMapEnd_basepoint X x₀) γ) =
      simplicialPi1EquivFundamentalGroupoidEnd X x₀ γ := by
  unfold classifyingMapEnd
  rw [bgPi1Equiv_mapMonoidHom_mapToBGOfFundamentalGroupoidFunctor]
  change (fundamentalGroupoidToSingleObjEnd X x₀).map
      (simplicialPi1EquivFundamentalGroupoidEnd X x₀ γ).asHom = _
  rw [fundamentalGroupoidToSingleObjEnd_map_at_basepoint]

theorem bijective_mapMonoidHom_classifyingMapEnd :
    Function.Bijective
      (SimplicialHomotopyGroup.mapMonoidHom (n := 0) (classifyingMapEnd X x₀)
        (bgBasepoint _) (classifyingMapEnd_basepoint X x₀)) := by
  have hcomp : (bgPi1Equiv (End (SSet.FundamentalGroupoid.mk x₀)) : _ → _) ∘
      SimplicialHomotopyGroup.mapMonoidHom (n := 0) (classifyingMapEnd X x₀)
        (bgBasepoint _) (classifyingMapEnd_basepoint X x₀) =
      simplicialPi1EquivFundamentalGroupoidEnd X x₀ :=
    funext (bgPi1Equiv_mapMonoidHom_classifyingMapEnd X x₀)
  exact ((bgPi1Equiv _).bijective.of_comp_iff' _).1
    (hcomp.symm ▸ (simplicialPi1EquivFundamentalGroupoidEnd X x₀).bijective)

instance isEquivalence_mapFundamentalGroupoid_classifyingMapEnd :
    (SSet.mapFundamentalGroupoid (classifyingMapEnd X x₀)).IsEquivalence := by
  have : (fundamentalGroupoidToSingleObjEnd X x₀).IsEquivalence :=
    (fundamentalGroupoidEquivSingleObjEnd X x₀).isEquivalence_functor
  exact isEquivalence_mapFundamentalGroupoid_mapToBGOfFundamentalGroupoidFunctor _

/-- **Classifying map for any group `G` identified with `π₁(X, x₀)`**: given a group isomorphism
`e : SimplicialHomotopyGroup X 1 x₀ ≃* G`, construct an actual classifying map `X ⟶ BG G` whose
induced `π₁` map identifies with `e` via `bgPi1Equiv G`. -/
def classifyingMapOfGroupIso {G : Type u} [Group G]
    (e : SimplicialHomotopyGroup X 1 x₀ ≃* G) : X ⟶ BG G :=
  mapToBGOfFundamentalGroupoidFunctor
    (fundamentalGroupoidToSingleObjEnd X x₀ ⋙
      ((simplicialPi1EquivFundamentalGroupoidEnd X x₀).symm.trans e).toMonoidHom.toFunctor)

theorem classifyingMapOfGroupIso_basepoint {G : Type u} [Group G]
    (e : SimplicialHomotopyGroup X 1 x₀ ≃* G) :
    (classifyingMapOfGroupIso X x₀ e).app (op ⦋0⦌) x₀ = bgBasepoint G :=
  Subsingleton.elim _ _

/-- **Exact `π₁` identification for `classifyingMapOfGroupIso`**: composing the induced map on `π₁`
with `bgPi1Equiv G` recovers `e` on the nose. -/
theorem bgPi1Equiv_mapMonoidHom_classifyingMapOfGroupIso {G : Type u} [Group G]
    (e : SimplicialHomotopyGroup X 1 x₀ ≃* G) (γ : SimplicialHomotopyGroup X 1 x₀) :
    bgPi1Equiv G (SimplicialHomotopyGroup.mapMonoidHom (classifyingMapOfGroupIso X x₀ e)
        (bgBasepoint G) (classifyingMapOfGroupIso_basepoint X x₀ e) γ) = e γ := by
  unfold classifyingMapOfGroupIso
  rw [bgPi1Equiv_mapMonoidHom_mapToBGOfFundamentalGroupoidFunctor]
  change ((simplicialPi1EquivFundamentalGroupoidEnd X x₀).symm.trans e)
      ((fundamentalGroupoidToSingleObjEnd X x₀).map
        (simplicialPi1EquivFundamentalGroupoidEnd X x₀ γ).asHom) = e γ
  rw [fundamentalGroupoidToSingleObjEnd_map_at_basepoint]
  exact congrArg e ((simplicialPi1EquivFundamentalGroupoidEnd X x₀).symm_apply_apply γ)

/-- `classifyingMapOfGroupIso` induces a bijection on `π₁` at `x₀`. -/
theorem bijective_mapMonoidHom_classifyingMapOfGroupIso {G : Type u} [Group G]
    (e : SimplicialHomotopyGroup X 1 x₀ ≃* G) :
    Function.Bijective
      (SimplicialHomotopyGroup.mapMonoidHom (n := 0) (classifyingMapOfGroupIso X x₀ e)
        (bgBasepoint G) (classifyingMapOfGroupIso_basepoint X x₀ e)) := by
  have hcomp : (bgPi1Equiv G : _ → _) ∘
      SimplicialHomotopyGroup.mapMonoidHom (n := 0) (classifyingMapOfGroupIso X x₀ e)
        (bgBasepoint G) (classifyingMapOfGroupIso_basepoint X x₀ e) = e :=
    funext (bgPi1Equiv_mapMonoidHom_classifyingMapOfGroupIso X x₀ e)
  exact ((bgPi1Equiv G).bijective.of_comp_iff' _).1 (hcomp.symm ▸ e.bijective)

/-- The group isomorphism on `π₁` induced by `classifyingMapOfGroupIso`. -/
def classifyingMapOfGroupIsoPi1Equiv {G : Type u} [Group G]
    (e : SimplicialHomotopyGroup X 1 x₀ ≃* G) :
    SimplicialHomotopyGroup X 1 x₀ ≃* SimplicialHomotopyGroup (BG G) 1 (bgBasepoint G) :=
  MulEquiv.ofBijective
    (SimplicialHomotopyGroup.mapMonoidHom (n := 0) (classifyingMapOfGroupIso X x₀ e)
      (bgBasepoint G) (classifyingMapOfGroupIso_basepoint X x₀ e))
    (bijective_mapMonoidHom_classifyingMapOfGroupIso X x₀ e)

/-- `classifyingMapOfGroupIso` induces an equivalence on fundamental groupoids. -/
instance isEquivalence_mapFundamentalGroupoid_classifyingMapOfGroupIso {G : Type u} [Group G]
    (e : SimplicialHomotopyGroup X 1 x₀ ≃* G) :
    (SSet.mapFundamentalGroupoid (classifyingMapOfGroupIso X x₀ e)).IsEquivalence := by
  have : (fundamentalGroupoidToSingleObjEnd X x₀).IsEquivalence :=
    (fundamentalGroupoidEquivSingleObjEnd X x₀).isEquivalence_functor
  have : (((simplicialPi1EquivFundamentalGroupoidEnd X x₀).symm.trans e).toMonoidHom.toFunctor).IsEquivalence :=
    (((simplicialPi1EquivFundamentalGroupoidEnd X x₀).symm.trans e).toSingleObjEquiv).isEquivalence_functor
  exact isEquivalence_mapFundamentalGroupoid_mapToBGOfFundamentalGroupoidFunctor _

/-- **Actual classifying map `X ⟶ BG (π₁(X, x₀))`**: for any pointed connected Kan complex
`(X, x₀)`, constructs the classifying map into `BG (SimplicialHomotopyGroup X 1 x₀)` matching
`SimplicialCoveringHomology.BG`. -/
def classifyingMap : X ⟶ BG (SimplicialHomotopyGroup X 1 x₀) :=
  classifyingMapOfGroupIso X x₀ (MulEquiv.refl (SimplicialHomotopyGroup X 1 x₀))

theorem classifyingMap_basepoint :
    (classifyingMap X x₀).app (op ⦋0⦌) x₀ = bgBasepoint (SimplicialHomotopyGroup X 1 x₀) :=
  classifyingMapOfGroupIso_basepoint X x₀ (MulEquiv.refl _)

/-- **Exact `π₁` identification at `x₀`**: composing the map on `π₁` induced by
`classifyingMap X x₀` with `bgPi1Equiv` is the identity on `SimplicialHomotopyGroup X 1 x₀`. -/
theorem bgPi1Equiv_mapMonoidHom_classifyingMap (γ : SimplicialHomotopyGroup X 1 x₀) :
    bgPi1Equiv (SimplicialHomotopyGroup X 1 x₀)
        (SimplicialHomotopyGroup.mapMonoidHom (classifyingMap X x₀)
          (bgBasepoint _) (classifyingMap_basepoint X x₀) γ) = γ :=
  bgPi1Equiv_mapMonoidHom_classifyingMapOfGroupIso X x₀ (MulEquiv.refl _) γ

/-- `classifyingMap X x₀` induces a bijection on `π₁` at the chosen vertex `x₀`. -/
theorem bijective_mapMonoidHom_classifyingMap :
    Function.Bijective
      (SimplicialHomotopyGroup.mapMonoidHom (n := 0) (classifyingMap X x₀)
        (bgBasepoint _) (classifyingMap_basepoint X x₀)) :=
  bijective_mapMonoidHom_classifyingMapOfGroupIso X x₀ (MulEquiv.refl _)

/-- Group isomorphism `π₁(X, x₀) ≃* π₁(BG (π₁(X, x₀)), bgBasepoint)` realized by
`classifyingMap X x₀`. -/
def classifyingMapPi1Equiv :
    SimplicialHomotopyGroup X 1 x₀ ≃*
      SimplicialHomotopyGroup (BG (SimplicialHomotopyGroup X 1 x₀)) 1
        (bgBasepoint (SimplicialHomotopyGroup X 1 x₀)) :=
  classifyingMapOfGroupIsoPi1Equiv X x₀ (MulEquiv.refl _)

@[simp]
lemma classifyingMapPi1Equiv_apply (γ : SimplicialHomotopyGroup X 1 x₀) :
    classifyingMapPi1Equiv X x₀ γ =
      SimplicialHomotopyGroup.mapMonoidHom (n := 0) (classifyingMap X x₀)
        (bgBasepoint _) (classifyingMap_basepoint X x₀) γ := by
  unfold classifyingMapPi1Equiv classifyingMapOfGroupIsoPi1Equiv
  rfl

/-- `classifyingMap X x₀` induces an equivalence on fundamental groupoids. -/
instance isEquivalence_mapFundamentalGroupoid_classifyingMap :
    (SSet.mapFundamentalGroupoid (classifyingMap X x₀)).IsEquivalence :=
  isEquivalence_mapFundamentalGroupoid_classifyingMapOfGroupIso X x₀ (MulEquiv.refl _)

/-- **Classifying map into `BG (Aut (mk x₀))`**: automorphism-group variant of `classifyingMap`. -/
def classifyingMapAut : X ⟶ BG (Aut (SSet.FundamentalGroupoid.mk x₀)) :=
  classifyingMapOfGroupIso X x₀ (simplicialPi1EquivFundamentalGroupoidAut X x₀)

theorem classifyingMapAut_basepoint :
    (classifyingMapAut X x₀).app (op ⦋0⦌) x₀ =
      bgBasepoint (Aut (SSet.FundamentalGroupoid.mk x₀)) :=
  classifyingMapOfGroupIso_basepoint X x₀ _

theorem bijective_mapMonoidHom_classifyingMapAut :
    Function.Bijective
      (SimplicialHomotopyGroup.mapMonoidHom (n := 0) (classifyingMapAut X x₀)
        (bgBasepoint _) (classifyingMapAut_basepoint X x₀)) :=
  bijective_mapMonoidHom_classifyingMapOfGroupIso X x₀ _

instance isEquivalence_mapFundamentalGroupoid_classifyingMapAut :
    (SSet.mapFundamentalGroupoid (classifyingMapAut X x₀)).IsEquivalence :=
  isEquivalence_mapFundamentalGroupoid_classifyingMapOfGroupIso X x₀ _

end HeadlineClassifyingMaps

end ClassifyingMapConstruction

end

end HigherToposTheory
