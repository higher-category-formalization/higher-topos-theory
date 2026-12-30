module

public import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusUnitFactorization

import HigherToposTheory.Chapter7.HomotopyCategorySheaves
import HigherToposTheory.Chapter7.SieveSubobjects
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.SimplicialSquareGluing
import all HigherToposTheory.Chapter2.NCategories
import all HigherToposTheory.Chapter6.TopologicalLocalizations.PlusUnitPointwise
import all HigherToposTheory.Chapter6.TopologicalLocalizations.PlusProjectionYoneda
import all HigherToposTheory.Chapter6.TopologicalLocalizations.PlusUnitFactorization
import all HigherToposTheory.Chapter6.SheafPlusUnit
import all HigherToposTheory.Chapter6.SheafPlusCounitMate
import all HigherToposTheory.Chapter6.YonedaPointClasses

/-!
# The plus construction inverts covering monomorphisms

For a Grothendieck topology `J` on a small ∞-category `C` and a covering monomorphism
`i : U_R ⟶ j(c)`, the map `i† : U_R† ⟶ j(c)†` is an equivalence
(`CoveringSievePlus.plusInvertsCoveringMonos`). This is used in the proof of
[HTT Proposition 6.2.2.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=597) (April 2017,
printed p. 579).

Write `H = π_* e^*` for the presheaf on `Cov(C)` in the plus construction `F† = ρ_! H F`.

1. **A local lifting condition** (`CoveringSievePlus.exists_lift_kanRestriction`). For every vertex
   `y = (c, T)` of `Cov(C)` and every component `a` of `H(j(c₀))(y)` there is a covering sieve
   `T' ⊆ T` such that `a`, restricted along the edge `ε : (c, T') ⟶ (c, T)`, lies in the image of
   `H(i)`. With `a` corresponding to `μ : π^* j(y) ⟶ e^* j(c₀)` (`projectionValueEquiv`), `T'` is
   the sieve of those `t ∈ T` at which `μ` lies in `R`. It is a sieve because `R` is one, and it
   covers by the local character of `J`, since its pullback along `t ∈ T` contains the pullback of
   `R` along the value of `μ` at `t`.
2. **Mono plus section.** `ρ^*(i†)` is a monomorphism, and by (1) the unit `η : H(j(c₀)) ⟶ ρ^* ρ_!
   H(j(c₀))` factors through it, componentwise and hence in the homotopy category. The adjoint of
   the factorization is a section of `i†`, so the monomorphism `i†` is an equivalence.

## Main results

- `CoveringSievePlus.plusInvertsCoveringMonos : PlusInvertsCoveringMonos J`, unconditionally.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe v u

namespace HigherToposTheory

noncomputable section

local notation "ho" => SSet.HomotopyCategory.homMk

namespace CoveringSievePlus

variable {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)

/-! ### Generic bookkeeping -/

section Generic

omit [C.Quasicategory]

private theorem arrow_mk_eqToHom_comp_comp {D : Type*} [Category D] {a a' b b' : D} (f : a ⟶ b)
    (h₁ : a' = a) (h₂ : b = b') : Arrow.mk (eqToHom h₁ ≫ f ≫ eqToHom h₂) = Arrow.mk f := by
  subst h₁ h₂
  simp

private theorem arrow_mk_homMk_eq_of_edge_eq {X : SSet.{v}} {x y x' y' : X _⦋0⦌} (e : Edge x y)
    (e' : Edge x' y') (h : e.edge = e'.edge) : Arrow.mk (ho e) = Arrow.mk (ho e') := by
  have hx : x = x' := e.src_eq.symm.trans ((congrArg (X.δ 1) h).trans e'.src_eq)
  have hy : y = y' := e.tgt_eq.symm.trans ((congrArg (X.δ 0) h).trans e'.tgt_eq)
  subst hx hy
  rw [Edge.ext h]

private theorem homMk_eq_of_edge_eq {X : SSet.{v}} {x y y' : X _⦋0⦌} (e : Edge x y)
    (e' : Edge x y') (h : e.edge = e'.edge) :
    ho e' = ho e ≫ eqToHom (congrArg HomotopyCategory.mk
      (e.tgt_eq.symm.trans ((congrArg (X.δ 0) h).trans e'.tgt_eq))) := by
  have hy : y = y' := e.tgt_eq.symm.trans ((congrArg (X.δ 0) h).trans e'.tgt_eq)
  subst hy
  rw [eqToHom_refl, Category.comp_id, Edge.ext h]

end Generic

/-! ### Edges between covering sieves on the same object -/

/-- **The edge `(c, T') ⟶ (c, T)`** of `Cov(C)` given by an inclusion `T' ⊆ T` of covering sieves
on `c` in `hC`. -/
def fiberEdge (c : C _⦋0⦌)
    {T' T : CovCat.Fiber (infinityGrothendieckTopologyEquivHomotopy C J) (HomotopyCategory.mk c)}
    (h : T' ≤ T) : Edge (coverVertex J c T') (coverVertex J c T) :=
  (nerve.edgeMk (homOfLE h)).map (fiberToCov J c)

set_option backward.isDefEq.respectTransparency false in
/-- The edge `(c, T') ⟶ (c, T)` lies over the identity of `c`. -/
theorem fiberEdge_map_covForget (c : C _⦋0⦌)
    {T' T : CovCat.Fiber (infinityGrothendieckTopologyEquivHomotopy C J) (HomotopyCategory.mk c)}
    (h : T' ≤ T) : ((fiberEdge J c h).map (covForget J)).edge = C.σ (0 : Fin 1) c := by
  have hc : SSet.yonedaEquiv (SSet.const c : (Δ[1] : SSet.{u}) ⟶ C) = C.σ (0 : Fin 1) c := by
    have h' : (SSet.const c : (Δ[1] : SSet.{u}) ⟶ C) =
        stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ SSet.yonedaEquiv.symm c := by
      rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    rw [h', SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
    rfl
  have hε : ((fiberEdge J c h).map (covForget J)).edge = (fiberToCov J c ≫ covForget J).app
      (op ⦋1⦌) (ComposableArrows.mk₁ (homOfLE h)) :=
    rfl
  rw [hε, fiberToCov_covForget, const_app_eq, hc]

omit [C.Quasicategory] in
private theorem covCat_eq_pullback_eqToHom {D : Type u} [SmallCategory.{u} D]
    {K : GrothendieckTopology D} (Y : CovCat K) {o : D} (h : Y.obj = o)
    (m : Y.sieve.pullback (eqToHom h.symm) ∈ K o) :
    ((⟨o, Y.sieve.pullback (eqToHom h.symm), m⟩ : CovCat K)) = Y := by
  obtain ⟨o', S, hS⟩ := Y
  dsimp only at h
  subst h
  simp only [eqToHom_refl, Sieve.pullback_id]

set_option backward.isDefEq.respectTransparency false in
/-- Every vertex of `Cov(C)` is the vertex `(c, T)` of a covering sieve `T` on some `c`. -/
theorem exists_eq_coverVertex (y : (covInfinityCat J) _⦋0⦌) :
    ∃ (c : C _⦋0⦌) (T : CovCat.Fiber (infinityGrothendieckTopologyEquivHomotopy C J)
      (HomotopyCategory.mk c)), y = coverVertex J c T := by
  let K := infinityGrothendieckTopologyEquivHomotopy C J
  let m : (chosenCover J y).sieve.pullback (eqToHom (chosenCover_obj J y).symm) ∈
      K (HomotopyCategory.mk ((covForget J).app (op ⦋0⦌) y)) :=
    K.pullback_stable _ (chosenCover J y).mem
  refine ⟨(covForget J).app (op ⦋0⦌) y, ⟨_, m⟩, ?_⟩
  apply covVertex_ext
  · exact (covForget_coverVertex J _ _).symm
  · apply nerveEquiv.injective
    change chosenCover J y = chosenCover J (coverVertex J _ ⟨_, m⟩)
    rw [chosenCover_coverVertex]
    exact (covCat_eq_pullback_eqToHom (chosenCover J y) (chosenCover_obj J y) m).symm

/-! ### Vertices and edges of `C⁺` -/

section PlusSite

open ArrowHomotopyComparison SimplicialSquareGluing MonoidalClosed MonoidalCategory

set_option backward.isDefEq.respectTransparency false in
private theorem arrowInCover_of_edge_eq {p : (arrowPullback J) _⦋0⦌}
    {y : (covInfinityCat J) _⦋0⦌} (hy : cover J p = y) {x₀ : C _⦋0⦌}
    (h₀ : Edge x₀ ((covForget J).app (op ⦋0⦌) y))
    (he : (evaluatedEdge (arrow J p)).edge = h₀.edge)
    (hmem : (chosenCover J y).sieve (ho h₀ ≫ eqToHom (chosenCover_obj J y).symm)) :
    arrowInCover J p := by
  subst hy
  have h := homMk_eq_of_edge_eq (h₀.ofEq ((evaluatedEdge (arrow J p)).src_eq.symm.trans
      ((congrArg (C.δ 1) he).trans h₀.src_eq)).symm rfl) (evaluatedEdge (arrow J p)) he.symm
  have hs := homMk_ofEq_eq h₀ ((evaluatedEdge (arrow J p)).src_eq.symm.trans
      ((congrArg (C.δ 1) he).trans h₀.src_eq)).symm rfl
  unfold arrowInCover
  rw [h, hs]
  simp only [eqToHom_refl, Category.comp_id, Category.assoc, eqToHom_trans]
  exact (chosenCover J (cover J p)).sieve.downward_closed hmem _

set_option backward.isDefEq.respectTransparency false in
/-- **Vertices of `C⁺`.** For a vertex `y` of `Cov(C)` and an edge `h₀ : x₀ ⟶ ρ(y)` whose class lies
in the sieve of `y`, there is a vertex `d = (h₀, y)` of `C⁺` with `π(d) = y` and arrow `h₀`. -/
theorem exists_plusSiteVertex (y : (covInfinityCat J) _⦋0⦌) {x₀ : C _⦋0⦌}
    (h₀ : Edge x₀ ((covForget J).app (op ⦋0⦌) y))
    (hmem : (chosenCover J y).sieve (ho h₀ ≫ eqToHom (chosenCover_obj J y).symm)) :
    ∃ d : (plusSite J) _⦋0⦌, (projection J).app (op ⦋0⦌) d = y ∧
      (evaluatedEdge (arrow J ((fullSubcategory _ (objects J)).ι.app (op ⦋0⦌) d))).edge =
        h₀.edge := by
  let v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌ :=
    SSet.unitHomEquiv _ (curry' (SSet.yonedaEquiv.symm h₀.edge))
  have hv : (evaluatedEdge v).edge = h₀.edge := by
    rw [evaluatedEdge_edge_uncurry, Equiv.symm_apply_apply, uncurry'_curry', Equiv.apply_symm_apply]
  have h₁ : (arrowEndpoint C 1).app (op ⦋0⦌) v = (covForget J).app (op ⦋0⦌) y :=
    (evaluatedEdge v).tgt_eq.symm.trans ((congrArg (C.δ 0) hv).trans h₀.tgt_eq)
  let L : (Δ[0] : SSet.{u}) ⟶ arrowPullback J :=
    pullback.lift (SSet.yonedaEquiv.symm v) (SSet.yonedaEquiv.symm y) (by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact h₁)
  have hp₁ : arrow J (SSet.yonedaEquiv L) = v := by
    change (pullback.fst (arrowEndpoint C 1) (covForget J)).app _ (SSet.yonedaEquiv L) = v
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hp₂ : cover J (SSet.yonedaEquiv L) = y := by
    change (pullback.snd (arrowEndpoint C 1) (covForget J)).app _ (SSet.yonedaEquiv L) = y
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  have he : (evaluatedEdge (arrow J (SSet.yonedaEquiv L))).edge = h₀.edge :=
    (congrArg (fun v ↦ (evaluatedEdge v).edge) hp₁).trans hv
  exact ⟨⟨SSet.yonedaEquiv L, (mem_plusSite_obj_zero J _).2
    (arrowInCover_of_edge_eq J hp₂ h₀ he hmem)⟩, hp₂, he⟩

omit [C.Quasicategory] in
/-- **An edge of `Fun(Δ¹, Q)` with prescribed endpoint edges** (both components). -/
private theorem exists_arrowEdge' {Q : SSet.{u}} {v w : ((ihom (Δ[1] : SSet.{u})).obj Q) _⦋0⦌}
    (left : Q.Edge ((arrowEndpoint Q 0).app _ v) ((arrowEndpoint Q 0).app _ w))
    (right : Q.Edge ((arrowEndpoint Q 1).app _ v) ((arrowEndpoint Q 1).app _ w))
    (diagonalEdge : Q.Edge ((arrowEndpoint Q 0).app _ v) ((arrowEndpoint Q 1).app _ w))
    (c10 : Edge.CompStruct (evaluatedEdge v) right diagonalEdge)
    (c01 : Edge.CompStruct left (evaluatedEdge w) diagonalEdge) :
    ∃ e : ((ihom (Δ[1] : SSet.{u})).obj Q).Edge v w,
      (e.map (arrowEndpoint Q 0)).edge = left.edge ∧
      (e.map (arrowEndpoint Q 1)).edge = right.edge := by
  let t10 := SSet.yonedaEquiv.symm c10.simplex
  let t01 := SSet.yonedaEquiv.symm c01.simplex
  have h : stdSimplex.δ 1 ≫ t10 = stdSimplex.δ 1 ≫ t01 := by
    simp only [t10, t01, stdSimplex.δ_comp_yonedaEquiv_symm, c10.d₁, c01.d₁]
  let square := glue t10 t01 h
  let edge := SSet.yonedaEquiv (MonoidalClosed.curry square)
  have src : ((ihom (Δ[1] : SSet.{u})).obj Q).δ 1 edge = v := by
    dsimp only [edge]
    rw [← stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp]
    rw [show SSet.yonedaEquiv (stdSimplex.δ.{u} (1 : Fin 2)) =
        stdSimplex.obj₀Equiv.symm 0 by
      rw [stdSimplex.δ_one_eq_const, ← Category.id_comp (SSet.const _), SSet.yonedaEquiv_comp]
      simp]
    change (MonoidalClosed.curry square).app _ (stdSimplex.obj₀Equiv.symm 0) = v
    rw [← horizontal_curry]
    change SSet.unitHomEquiv _ (curry' (SSet.ι₀ ≫ square)) = v
    simp only [square, horizontal0_glue, t10, stdSimplex.δ_comp_yonedaEquiv_symm, c10.d₂]
    exact unitHomEquiv_curry'_evaluatedEdge v
  have tgt : ((ihom (Δ[1] : SSet.{u})).obj Q).δ 0 edge = w := by
    dsimp only [edge]
    rw [← stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp]
    rw [show SSet.yonedaEquiv (stdSimplex.δ.{u} (0 : Fin 2)) =
        stdSimplex.obj₀Equiv.symm 1 by
      rw [stdSimplex.δ_zero_eq_const, ← Category.id_comp (SSet.const _), SSet.yonedaEquiv_comp]
      simp]
    change (MonoidalClosed.curry square).app _ (stdSimplex.obj₀Equiv.symm 1) = w
    rw [← horizontal_curry]
    change SSet.unitHomEquiv _ (curry' (SSet.ι₁ ≫ square)) = w
    simp only [square, horizontal1_glue, t01, stdSimplex.δ_comp_yonedaEquiv_symm, c01.d₀]
    exact unitHomEquiv_curry'_evaluatedEdge w
  refine ⟨Edge.mk edge src tgt, ?_, ?_⟩
  · change (arrowEndpoint Q 0).app _ (SSet.yonedaEquiv (MonoidalClosed.curry square)) = left.edge
    rw [← SSet.yonedaEquiv_comp, curry_arrowEndpoint]
    simp only [square, vertical0_glue, t01, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
      c01.d₂]
  · change (arrowEndpoint Q 1).app _ (SSet.yonedaEquiv (MonoidalClosed.curry square)) = right.edge
    rw [← SSet.yonedaEquiv_comp, curry_arrowEndpoint]
    simp only [square, vertical1_glue, t10, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
      c10.d₀]

set_option backward.isDefEq.respectTransparency false in
/-- **Edges of `C⁺` with prescribed components.** Let `d, d'` be vertices of `C⁺`, `B : π(d) ⟶ π(d')`
an edge of `Cov(C)` and `left` an edge between their sources. If the square formed by the arrows of
`d, d'`, `left` and `ρ(B)` commutes in `hC`, then there is an edge `m : d ⟶ d'` of `C⁺` with
`π(m) = B` and `e(m) = left`. -/
theorem exists_plusSiteEdge' {d d' : (plusSite J) _⦋0⦌}
    (B : Edge ((projection J).app (op ⦋0⦌) d) ((projection J).app (op ⦋0⦌) d'))
    (left : Edge ((source J).app (op ⦋0⦌) d) ((source J).app (op ⦋0⦌) d'))
    (h : ho (evaluatedEdge (arrow J ((fullSubcategory _ (objects J)).ι.app _ d))) ≫
        ho ((B.map (covForget J)).ofEq (arrow_target J _).symm (arrow_target J _).symm) =
      ho left ≫ ho (evaluatedEdge (arrow J ((fullSubcategory _ (objects J)).ι.app _ d')))) :
    ∃ m : Edge d d', (m.map (projection J)).edge = B.edge ∧
      (m.map (source J)).edge = left.edge := by
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let right := (B.map (covForget J)).ofEq (arrow_target J _).symm (arrow_target J _).symm
  obtain ⟨δ, hδ⟩ := exists_edge_of_homotopyCategory_hom (ho (evaluatedEdge
    (arrow J ((fullSubcategory _ (objects J)).ι.app _ d))) ≫ ho right)
  obtain ⟨c10⟩ := compStruct_of_homMk_comp_eq hδ.symm
  obtain ⟨c01⟩ := compStruct_of_homMk_comp_eq (h.symm.trans hδ.symm)
  obtain ⟨A, hA₀, hA⟩ := exists_arrowEdge' left right δ c10 c01
  obtain ⟨e, he₁, he₂⟩ := exists_pullbackEdge (arrowEndpoint C 1) (covForget J) A B hA
  obtain ⟨m, hm⟩ := exists_fullSubcategoryEdge (objects J) e
  refine ⟨m, ?_, ?_⟩
  · change (pullback.snd (arrowEndpoint C 1) (covForget J)).app _
      (m.map (fullSubcategory _ (objects J)).ι).edge = _
    rw [hm]
    exact he₂
  · change (arrowEndpoint C 0).app _
      ((pullback.fst (arrowEndpoint C 1) (covForget J)).app _
        (m.map (fullSubcategory _ (objects J)).ι).edge) = _
    rw [hm]
    exact (congrArg _ he₁).trans hA₀

end PlusSite

/-! ### Yoneda maps in `P(C⁺)` -/

section Yoneda

attribute [local instance] quasicategory_covInfinityCat

open presheaves SiteSheaves ArrowHomotopyComparison

/-- For a vertex `d` of `C⁺` and an edge `w : π(d) ⟶ y` of `Cov(C)`, the map `j(d) ⟶ π^* j(y)`
classifying the component of `w` in `(π^* j(y))(d) = j(y)(π(d))`. -/
def plusPointYoneda {y : (covInfinityCat J) _⦋0⦌} (d : (plusSite J) _⦋0⦌)
    (w : Edge ((projection J).app (op ⦋0⦌) d) y) :
    HomotopyCategory.mk (X := presheaves (plusSite J)) (printedYonedaVertex d) ⟶
      HomotopyCategory.mk ((projectionRestriction J).app (op ⦋0⦌) (printedYonedaVertex y)) :=
  let : (plusSite J).Quasicategory := plusSite_quasicategory J
  (yonedaClassEquiv _ _).symm (cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj)
    (kanValue_restrict (projection J) (printedYonedaVertex y) d).symm)
    (yonedaClass (ho (yonedaEdge w))))

theorem yonedaClass_plusPointYoneda {y : (covInfinityCat J) _⦋0⦌} (d : (plusSite J) _⦋0⦌)
    (w : Edge ((projection J).app (op ⦋0⦌) d) y) :
    yonedaClass (plusPointYoneda J d w) = cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj)
      (kanValue_restrict (projection J) (printedYonedaVertex y) d).symm)
      (yonedaClass (ho (yonedaEdge w))) :=
  let : (plusSite J).Quasicategory := plusSite_quasicategory J
  (yonedaClassEquiv _ _).apply_symm_apply _

/-- `plusPointYoneda` is natural in the vertex of `C⁺`. -/
theorem yonedaEdge_comp_plusPointYoneda {d' d : (plusSite J) _⦋0⦌} (m : Edge d' d)
    {y : (covInfinityCat J) _⦋0⦌} (w : Edge ((projection J).app (op ⦋0⦌) d) y)
    (w' : Edge ((projection J).app (op ⦋0⦌) d') y)
    (h : ho (m.map (projection J)) ≫ ho w = ho w') :
    let : (plusSite J).Quasicategory := plusSite_quasicategory J
    ho (yonedaEdge m) ≫ plusPointYoneda J d w = plusPointYoneda J d' w' := by
  let : (plusSite J).Quasicategory := plusSite_quasicategory J
  apply (bijective_yonedaClass d' _).1
  rw [yonedaClass_yonedaEdge_comp, yonedaClass_plusPointYoneda, yonedaClass_plusPointYoneda]
  refine (mapπ₀_kanRestriction_restrict_edge (projection J) _ m _).trans (congrArg _ ?_)
  exact (yonedaClass_yonedaEdge_comp _ _).symm.trans
    (congrArg yonedaClass (homMk_yonedaEdge_comp_iff.2 h))

/-- `plusPointYoneda` is natural in the vertex of `Cov(C)`. -/
theorem plusPointYoneda_comp_map (d : (plusSite J) _⦋0⦌) {y' y : (covInfinityCat J) _⦋0⦌}
    (w : Edge ((projection J).app (op ⦋0⦌) d) y') (ε : Edge y' y)
    (b : Edge ((projection J).app (op ⦋0⦌) d) y) (h : ho w ≫ ho ε = ho b) :
    plusPointYoneda J d w ≫ ho ((yonedaEdge ε).map (projectionRestriction J)) =
      plusPointYoneda J d b := by
  let : (plusSite J).Quasicategory := plusSite_quasicategory J
  apply (bijective_yonedaClass d _).1
  rw [yonedaClass_comp, yonedaClass_plusPointYoneda, yonedaClass_plusPointYoneda]
  have h' := mapπ₀_kanValueMap_restrict (projection J) (yonedaEdge ε) d
    (cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj)
      (kanValue_restrict (projection J) (printedYonedaVertex y') d).symm)
      (yonedaClass (ho (yonedaEdge w))))
  rw [eq_cast_iff_heq]
  refine (cast_heq _ _).symm.trans (heq_of_eq (h'.trans ?_))
  rw [cast_cast, cast_eq]
  exact (yonedaClass_comp _ _).symm.trans (congrArg yonedaClass (homMk_yonedaEdge_comp_iff.2 h))

/-- The covering monomorphism `i : U_R ⟶ j(c₀)` of a sieve `R` on `c₀`. -/
abbrev sieveMonoEdge {c₀ : C _⦋0⦌} (R : ObjectSieve c₀) :
    Edge (edgeSource (monoOfSieve R)) (printedYonedaVertex c₀) :=
  (coveringEdge (monoOfSieve R)).ofEq rfl (monoOfSieve_target R)

/-- A map `θ : j(d) ⟶ e^* j(c₀)` whose class is the class of an edge `f : e(d) ⟶ c₀` in `R` factors
through `e^*(i) : e^* U_R ⟶ e^* j(c₀)`. -/
theorem exists_comp_of_yonedaClass {c₀ : C _⦋0⦌} (R : ObjectSieve c₀) (d : (plusSite J) _⦋0⦌)
    (θ : HomotopyCategory.mk (X := presheaves (plusSite J)) (printedYonedaVertex d) ⟶
      HomotopyCategory.mk ((sourceRestriction J).app (op ⦋0⦌) (printedYonedaVertex c₀)))
    (f : Edge ((source J).app (op ⦋0⦌) d) c₀)
    (hθ : yonedaClass θ = cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj)
      (kanValue_restrict (source J) (printedYonedaVertex c₀) d).symm)
      (yonedaClass (ho (yonedaEdge f))))
    (hf : ((sieveEquivObjectSieve c₀).symm R).arrows (ho f)) :
    ∃ ψ, ψ ≫ ho ((sieveMonoEdge R).map (sourceRestriction J)) = θ := by
  let : (plusSite J).Quasicategory := plusSite_quasicategory J
  rw [exists_comp_eq_iff_yonedaClass_mem_range, hθ]
  obtain ⟨k, hk⟩ := exists_comp_monoOfSieve c₀ R f hf
  obtain ⟨s₀, hs₀⟩ := (exists_comp_eq_iff_yonedaClass_mem_range (sieveMonoEdge R) _).1 ⟨k, hk⟩
  refine ⟨cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj)
    (kanValue_restrict (source J) (edgeSource (monoOfSieve R)) d).symm) s₀, ?_⟩
  have h := mapπ₀_kanValueMap_restrict (source J) (sieveMonoEdge R) d
    (cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj)
      (kanValue_restrict (source J) (edgeSource (monoOfSieve R)) d).symm) s₀)
  rw [eq_cast_iff_heq]
  exact (cast_heq _ _).symm.trans (heq_of_eq (h.trans
    ((congrArg _ ((cast_cast _ _ _).trans (cast_eq _ _))).trans hs₀)))

/-- The class in `hC` of the arrow of a vertex `d` of `C⁺`, followed by `ρ(w)` for an edge
`w : π(d) ⟶ y`. -/
abbrev plusArrowHom {y : (covInfinityCat J) _⦋0⦌} (d : (plusSite J) _⦋0⦌)
    (w : Edge ((projection J).app (op ⦋0⦌) d) y) :
    HomotopyCategory.mk ((source J).app (op ⦋0⦌) d) ⟶
      HomotopyCategory.mk ((covForget J).app (op ⦋0⦌) y) :=
  ho (evaluatedEdge (arrow J ((fullSubcategory _ (objects J)).ι.app (op ⦋0⦌) d))) ≫
    ho ((w.map (covForget J)).ofEq (arrow_target J _).symm rfl)

omit [C.Quasicategory] in
private theorem arrow_mk_comp_eqToHom_bookkeeping {D : Type*} [Category D] {a b b' c d d' d'' : D}
    (f : a ⟶ b) (p₁ : b = b') (h : b' ⟶ c) (p₂ : b = b') (q : c = d) (q₁ : c = d')
    (q₂ : d' = d'') :
    Arrow.mk (f ≫ eqToHom p₁ ≫ h ≫ eqToHom q) = Arrow.mk (((f ≫ eqToHom p₂) ≫ h ≫ eqToHom q₁) ≫
      eqToHom q₂) := by
  subst p₁ q q₁ q₂
  simp

omit [C.Quasicategory] in
private theorem arrow_mk_comp_comp_eqToHom {D : Type*} [Category D] {a b c c' : D} (f : a ⟶ b)
    (g : b ⟶ c) (h : c = c') : Arrow.mk (f ≫ g ≫ eqToHom h) = Arrow.mk (f ≫ g) := by
  subst h
  simp

/-- The arrow class of `d`, followed by `ρ` of a degenerate edge, is the arrow class of `d`. -/
theorem arrow_mk_plusArrowHom_id {y : (covInfinityCat J) _⦋0⦌} (d : (plusSite J) _⦋0⦌)
    (hπ : (projection J).app (op ⦋0⦌) d = y) :
    Arrow.mk (plusArrowHom J d ((Edge.id y).ofEq hπ.symm rfl)) =
      Arrow.mk (ho (evaluatedEdge (arrow J ((fullSubcategory _ (objects J)).ι.app (op ⦋0⦌) d)))) := by
  have hdeg : ((((Edge.id y).ofEq hπ.symm rfl).map (covForget J)).ofEq
      (arrow_target J _).symm rfl).edge = C.σ 0 ((covForget J).app (op ⦋0⦌) y) := by
    change (covForget J).app (op ⦋1⦌) ((covInfinityCat J).σ 0 y) = _
    exact SSet.σ_naturality_apply _ _ _
  rw [plusArrowHom, homMk_eq_eqToHom_of_degenerate _ _ hdeg]
  exact Arrow.arrow_mk_comp_eqToHom _ _

end Yoneda

/-! ### The refined sieve -/

section Refinement

attribute [local instance] quasicategory_covInfinityCat

open presheaves SiteSheaves ArrowHomotopyComparison

omit [C.Quasicategory] in
private theorem homMk_eq_eqToHom_comp {X : SSet.{v}} {x y x' y' : X _⦋0⦌} (e : Edge x y)
    (e' : Edge x' y') (h : e.edge = e'.edge) :
    ho e = eqToHom (congrArg HomotopyCategory.mk
        (e.src_eq.symm.trans ((congrArg (X.δ 1) h).trans e'.src_eq))) ≫ ho e' ≫
      eqToHom (congrArg HomotopyCategory.mk
        (e.tgt_eq.symm.trans ((congrArg (X.δ 0) h).trans e'.tgt_eq))).symm := by
  have hx : x = x' := e.src_eq.symm.trans ((congrArg (X.δ 1) h).trans e'.src_eq)
  have hy : y = y' := e.tgt_eq.symm.trans ((congrArg (X.δ 0) h).trans e'.tgt_eq)
  subst hx hy
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, Edge.ext h]

omit [C.Quasicategory] in
private theorem square_bookkeeping {D : Type*} [Category D] {z x c b' a b q : D} (s : z ⟶ x)
    (t : x ⟶ c) (F : z ⟶ b') (G : b' ⟶ q) (H : a ⟶ b) (H₀ : x ⟶ q) (hqc : q = c)
    (hF : F ≫ G = (s ≫ t) ≫ eqToHom hqc.symm) (hxa : x = a) (hqb : q = b)
    (hH : H = eqToHom hxa.symm ≫ H₀ ≫ eqToHom hqb) (hH₀ : H₀ = t ≫ eqToHom hqc.symm) :
    F ≫ G ≫ eqToHom hqb = (s ≫ eqToHom hxa) ≫ H := by
  subst hxa hqb hqc hH hH₀
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hF ⊢
  exact hF

/-- **A vertex of `C⁺` over an arrow of a covering sieve.** For `t : x₀ ⟶ c` in the covering sieve
`T`, there is a vertex `d` of `C⁺` over `(c, T)` with arrow class `t`, and every vertex `d'` with an
edge `w' : π(d') ⟶ (c, T)` such that `ρ(w')` composed with the arrow of `d'` is `s ≫ t` has an edge
`m : d' ⟶ d` of `C⁺` with `π(m) = w'` and `e(m) = s`. -/
theorem exists_plusVertex_over (c : C _⦋0⦌)
    (T : CovCat.Fiber (infinityGrothendieckTopologyEquivHomotopy C J) (HomotopyCategory.mk c))
    {x₀ : C _⦋0⦌} (t : HomotopyCategory.mk x₀ ⟶ HomotopyCategory.mk c) (ht : T.1 t) :
    ∃ (d : (plusSite J) _⦋0⦌) (hπ : (projection J).app (op ⦋0⦌) d = coverVertex J c T)
      (hx : (source J).app (op ⦋0⦌) d = x₀),
      Arrow.mk (ho (evaluatedEdge (arrow J ((fullSubcategory _ (objects J)).ι.app (op ⦋0⦌) d)))) =
        Arrow.mk t ∧
      ∀ {z : C.HomotopyCategory} (s : z ⟶ HomotopyCategory.mk x₀) (d' : (plusSite J) _⦋0⦌)
        (w' : Edge ((projection J).app (op ⦋0⦌) d') (coverVertex J c T)),
        Arrow.mk (plusArrowHom J d' w') = Arrow.mk (s ≫ t) →
        ∃ m : Edge d' d, ho (m.map (projection J)) = ho w' ≫ eqToHom (congrArg _ hπ.symm) ∧
          Arrow.mk (ho (m.map (source J))) = Arrow.mk (s ≫ eqToHom (congrArg _ hx.symm)) := by
  let y := coverVertex J c T
  have hc : (covForget J).app (op ⦋0⦌) y = c := covForget_coverVertex J c T
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : Edge x₀ ((covForget J).app (op ⦋0⦌) y),
      ho h₀ = t ≫ eqToHom (congrArg HomotopyCategory.mk hc.symm) :=
    exists_edge_of_homotopyCategory_hom (t ≫ eqToHom (congrArg HomotopyCategory.mk hc.symm))
  have hmem : (chosenCover J y).sieve (ho h₀ ≫ eqToHom (chosenCover_obj J y).symm) := by
    rw [hh₀, Category.assoc, eqToHom_trans]
    exact sieve_of_eq (chosenCover_coverVertex J c T).symm t ht
  obtain ⟨d, hπ, hedge⟩ := exists_plusSiteVertex J y h₀ hmem
  have hx : (source J).app (op ⦋0⦌) d = x₀ :=
    (evaluatedEdge _).src_eq.symm.trans ((congrArg (C.δ 1) hedge).trans h₀.src_eq)
  have hA : Arrow.mk (ho (evaluatedEdge (arrow J ((fullSubcategory _ (objects J)).ι.app (op ⦋0⦌)
      d)))) = Arrow.mk t := by
    rw [arrow_mk_homMk_eq_of_edge_eq _ h₀ hedge, hh₀]
    exact Arrow.arrow_mk_comp_eqToHom _ _
  refine ⟨d, hπ, hx, hA, fun {z} s d' w' hA' ↦ ?_⟩
  obtain ⟨hz, hY, hF⟩ := (Arrow.mk_eq_mk_iff _ _).1 hA'
  subst hz
  obtain ⟨left, hleft⟩ : ∃ left : Edge ((source J).app (op ⦋0⦌) d') ((source J).app (op ⦋0⦌) d),
      ho left = s ≫ eqToHom (congrArg HomotopyCategory.mk hx.symm) :=
    exists_edge_of_homotopyCategory_hom (s ≫ eqToHom (congrArg HomotopyCategory.mk hx.symm))
  let B := w'.ofEq rfl hπ.symm
  have hsq : ho (evaluatedEdge (arrow J ((fullSubcategory _ (objects J)).ι.app _ d'))) ≫
      ho ((B.map (covForget J)).ofEq (arrow_target J _).symm (arrow_target J _).symm) =
      ho left ≫ ho (evaluatedEdge (arrow J ((fullSubcategory _ (objects J)).ι.app _ d))) := by
    rw [homMk_eq_of_edge_eq ((w'.map (covForget J)).ofEq (arrow_target J _).symm rfl)
      ((B.map (covForget J)).ofEq (arrow_target J _).symm (arrow_target J _).symm) rfl,
      hleft]
    erw [homMk_eq_eqToHom_comp _ h₀ hedge]
    rw [hh₀]
    exact square_bookkeeping s t _ _ _ _ hY (by rw [eqToHom_refl, Category.id_comp] at hF; exact hF) _ _ rfl rfl
  obtain ⟨m, hm₁, hm₂⟩ := exists_plusSiteEdge' J B left hsq
  refine ⟨m, ?_, ?_⟩
  · rw [show m.map (projection J) = B from Edge.ext hm₁, homMk_ofEq_eq]
    simp
  · rw [show m.map (source J) = left from Edge.ext hm₂, hleft]

/-- **The sieve `T'` of HTT Proposition 6.2.2.7.** For a covering sieve `T` on `c` and a map
`μ : π^* j(c, T) ⟶ e^* j(c₀)`, the arrows `t ∈ T` such that for every vertex `d` of `C⁺` and edge
`w : π(d) ⟶ (c, T)` presenting `t` (as `ρ(w)` composed with the arrow of `d`), the composite
`j(d) ⟶ π^* j(c, T) ⟶ e^* j(c₀)` factors through `e^*(i)` for the covering monomorphism
`i : U_R ⟶ j(c₀)`. -/
def refinedSieve {c₀ : C _⦋0⦌} (R : ObjectSieve c₀) (c : C _⦋0⦌)
    (T : CovCat.Fiber (infinityGrothendieckTopologyEquivHomotopy C J) (HomotopyCategory.mk c))
    (μ : HomotopyCategory.mk (X := presheaves (plusSite J))
        ((projectionRestriction J).app (op ⦋0⦌) (printedYonedaVertex (coverVertex J c T))) ⟶
      HomotopyCategory.mk ((sourceRestriction J).app (op ⦋0⦌) (printedYonedaVertex c₀))) :
    Sieve (HomotopyCategory.mk c) where
  arrows {x} t := T.1 t ∧ ∀ (d : (plusSite J) _⦋0⦌)
    (w : Edge ((projection J).app (op ⦋0⦌) d) (coverVertex J c T)),
    Arrow.mk (plusArrowHom J d w) = Arrow.mk t →
      ∃ ψ, ψ ≫ ho ((sieveMonoEdge R).map (sourceRestriction J)) = plusPointYoneda J d w ≫ μ
  downward_closed := by
    rintro x z t ⟨ht, hgood⟩ s
    refine ⟨T.1.downward_closed ht s, fun d' w' hA' ↦ ?_⟩
    induction x using SSet.HomotopyCategory.rec with | mk x₀ => ?_
    obtain ⟨d, hπ, hx, hA, hm⟩ := exists_plusVertex_over J c T t ht
    obtain ⟨ψ, hψ⟩ := hgood d ((Edge.id _).ofEq hπ.symm rfl)
      ((arrow_mk_plusArrowHom_id J d hπ).trans hA)
    obtain ⟨m, hmπ, -⟩ := hm s d' w' hA'
    let : (plusSite J).Quasicategory := plusSite_quasicategory J
    refine ⟨ho (yonedaEdge m) ≫ ψ, ?_⟩
    rw [Category.assoc, hψ, ← Category.assoc]
    refine congrArg (· ≫ μ) (yonedaEdge_comp_plusPointYoneda J m _ w' ?_)
    rw [hmπ, homMk_eq_eqToHom_of_degenerate ((Edge.id (coverVertex J c T)).ofEq hπ.symm rfl)
      (coverVertex J c T) rfl]
    simp

/-- **The refined sieve covers.** For `k ∈ T`, let `d` be a vertex of `C⁺` over `(c, T)` with arrow
class `k`, and let `f : e(d) ⟶ c₀` represent the value of `μ` at `d`. The pullback of the refined
sieve along `k` contains the pullback of `R` along `f`, which covers. So the refined sieve covers by
the local character of the topology. -/
theorem refinedSieve_mem {c₀ : C _⦋0⦌} (R : ObjectSieve c₀) (hR : R ∈ J.sieves c₀) (c : C _⦋0⦌)
    (T : CovCat.Fiber (infinityGrothendieckTopologyEquivHomotopy C J) (HomotopyCategory.mk c))
    (μ : HomotopyCategory.mk (X := presheaves (plusSite J))
        ((projectionRestriction J).app (op ⦋0⦌) (printedYonedaVertex (coverVertex J c T))) ⟶
      HomotopyCategory.mk ((sourceRestriction J).app (op ⦋0⦌) (printedYonedaVertex c₀))) :
    refinedSieve J R c T μ ∈
      infinityGrothendieckTopologyEquivHomotopy C J (HomotopyCategory.mk c) := by
  let K := infinityGrothendieckTopologyEquivHomotopy C J
  let : (plusSite J).Quasicategory := plusSite_quasicategory J
  have hR' : (sieveEquivObjectSieve c₀).symm R ∈ K (HomotopyCategory.mk c₀) :=
    (coverFiber J c₀ R hR).2
  refine K.transitive T.2 _ (fun x k hk ↦ ?_)
  induction x using SSet.HomotopyCategory.rec with | mk x₀ => ?_
  obtain ⟨d, hπ, hx, -, hm⟩ := exists_plusVertex_over J c T k hk
  let wid := (Edge.id (coverVertex J c T)).ofEq hπ.symm rfl
  obtain ⟨f, hf⟩ : ∃ f : Edge ((source J).app (op ⦋0⦌) d) c₀,
      yonedaClass (plusPointYoneda J d wid ≫ μ) = cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj)
        (kanValue_restrict (source J) (printedYonedaVertex c₀) d).symm)
        (yonedaClass (ho (yonedaEdge f))) := by
    obtain ⟨φ, hφ⟩ := (bijective_yonedaClass _ _).2 (cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj)
      (kanValue_restrict (source J) (printedYonedaVertex c₀) d))
      (yonedaClass (plusPointYoneda J d wid ≫ μ)))
    obtain ⟨f, rfl⟩ := SieveSubobjects.exists_homMk_yonedaEdge_eq φ
    refine ⟨f, ?_⟩
    change _ = cast _ (yonedaClass (ho (SieveSubobjects.yonedaEdge f)))
    rw [hφ, cast_cast, cast_eq]
  let f' : HomotopyCategory.mk x₀ ⟶ HomotopyCategory.mk c₀ :=
    eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫ ho f
  refine K.superset_covering ?_ (K.pullback_stable f' hR')
  intro z s hs
  refine ⟨T.1.downward_closed hk s, fun d' w' hA' ↦ ?_⟩
  obtain ⟨m, hmπ, hms⟩ := hm s d' w' hA'
  have hK := yonedaEdge_comp_plusPointYoneda J m wid w' (by
    rw [hmπ, homMk_eq_eqToHom_of_degenerate wid (coverVertex J c T) rfl]
    simp)
  obtain ⟨f'', hf''⟩ : ∃ f'' : Edge ((source J).app (op ⦋0⦌) d') c₀,
      ho f'' = ho (m.map (source J)) ≫ ho f :=
    exists_edge_of_homotopyCategory_hom (ho (m.map (source J)) ≫ ho f)
  refine exists_comp_of_yonedaClass J R d' _ f'' ?_ ?_
  · rw [← hK, Category.assoc, yonedaClass_yonedaEdge_comp, hf]
    refine (mapπ₀_kanRestriction_restrict_edge (source J) _ m _).trans (congrArg _ ?_)
    exact (yonedaClass_yonedaEdge_comp _ _).symm.trans
      (congrArg yonedaClass (homMk_yonedaEdge_comp_iff.2 hf''.symm))
  · obtain ⟨hz, hY, hE⟩ := (Arrow.mk_eq_mk_iff _ _).1 hms
    subst hz
    have hs' : ((sieveEquivObjectSieve c₀).symm R).arrows (s ≫ f') := hs
    rw [hf'', hE]
    refine (congrArg (fun φ ↦ ((sieveEquivObjectSieve c₀).symm R).arrows φ) ?_).mpr hs'
    simp [f']

/-- **The local refinement (generalized lifting condition).** For a covering sieve `T` on `c`, a
covering monomorphism `i : U_R ⟶ j(c₀)` and any `μ : π^* j(c, T) ⟶ e^* j(c₀)`, there is a covering
sieve `T' ⊆ T` such that `μ ∘ π^* j(ε)`, for the edge `ε : (c, T') ⟶ (c, T)`, factors through
`e^*(i)` in the homotopy category of `P(C⁺)`. -/
theorem exists_refinement {c₀ : C _⦋0⦌} (R : ObjectSieve c₀) (hR : R ∈ J.sieves c₀) (c : C _⦋0⦌)
    (T : CovCat.Fiber (infinityGrothendieckTopologyEquivHomotopy C J) (HomotopyCategory.mk c))
    (μ : HomotopyCategory.mk (X := presheaves (plusSite J))
        ((projectionRestriction J).app (op ⦋0⦌) (printedYonedaVertex (coverVertex J c T))) ⟶
      HomotopyCategory.mk ((sourceRestriction J).app (op ⦋0⦌) (printedYonedaVertex c₀))) :
    ∃ (T' : CovCat.Fiber (infinityGrothendieckTopologyEquivHomotopy C J) (HomotopyCategory.mk c))
      (h : T' ≤ T) (ψ : HomotopyCategory.mk (X := presheaves (plusSite J))
        ((projectionRestriction J).app (op ⦋0⦌) (printedYonedaVertex (coverVertex J c T'))) ⟶
        HomotopyCategory.mk ((sourceRestriction J).app (op ⦋0⦌) (edgeSource (monoOfSieve R)))),
      ψ ≫ ho ((sieveMonoEdge R).map (sourceRestriction J)) =
        ho ((yonedaEdge (fiberEdge J c h)).map (projectionRestriction J)) ≫ μ := by
  let : (plusSite J).Quasicategory := plusSite_quasicategory J
  let T' : CovCat.Fiber (infinityGrothendieckTopologyEquivHomotopy C J) (HomotopyCategory.mk c) :=
    ⟨refinedSieve J R c T μ, refinedSieve_mem J R hR c T μ⟩
  have hle : T' ≤ T := fun _ _ ht ↦ ht.1
  refine ⟨T', hle, ?_⟩
  let y' := coverVertex J c T'
  let ε := fiberEdge J c hle
  have hi : IsMonomorphism (sieveMonoEdge R) :=
    isMonomorphism_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (monoOfSieve R))) _ rfl
      (isMonomorphism_monoOfSieve R)
  have hm : IsMonomorphism ((sieveMonoEdge R).map (sourceRestriction J)) :=
    HomotopyCategorySheaves.isMonomorphism_restrict (source J) hi
  refine SieveSubobjects.exists_factorization_of_yoneda hm _ fun d g ↦ ?_
  obtain ⟨w, rfl⟩ : ∃ w : Edge ((projection J).app (op ⦋0⦌) d) y', plusPointYoneda J d w = g := by
    obtain ⟨φ, hφ⟩ := (bijective_yonedaClass _ _).2 (cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj)
      (kanValue_restrict (projection J) (printedYonedaVertex y') d)) (yonedaClass g))
    obtain ⟨w, rfl⟩ := SieveSubobjects.exists_homMk_yonedaEdge_eq φ
    refine ⟨w, (bijective_yonedaClass d _).1 ?_⟩
    rw [yonedaClass_plusPointYoneda]
    change cast _ (yonedaClass (ho (SieveSubobjects.yonedaEdge w))) = _
    rw [hφ, cast_cast, cast_eq]
  obtain ⟨b, hb⟩ : ∃ b : Edge ((projection J).app (op ⦋0⦌) d) (coverVertex J c T),
      ho b = ho w ≫ ho ε :=
    exists_edge_of_homotopyCategory_hom (ho w ≫ ho ε)
  rw [← Category.assoc, plusPointYoneda_comp_map J d w ε b hb.symm]
  -- `ρ(w)` composed with the arrow of `d` lies in `T'`.
  let x := (fullSubcategory _ (objects J)).ι.app (op ⦋0⦌) d
  have hd : arrowInCover J x := (mem_fullSubcategory_obj_zero (objects J) _).1 d.2
  let t := ho (evaluatedEdge (arrow J x)) ≫ eqToHom (congrArg HomotopyCategory.mk (arrow_target J x))
  have ht : (chosenCover J (cover J x)).sieve
      (t ≫ eqToHom (chosenCover_obj J (cover J x)).symm) := by
    rw [Category.assoc, eqToHom_trans]
    exact hd
  have h₁ := chosenCover_sieve_comp J w t ht
  obtain ⟨-, hgood⟩ := sieve_of_eq (chosenCover_coverVertex J c T') _ h₁
  refine hgood d b ?_
  have hbρ : ho (b.map (covForget J)) = ho (w.map (covForget J)) ≫ ho (ε.map (covForget J)) := by
    obtain ⟨cs⟩ := compStruct_of_homMk_comp_eq hb.symm
    exact (HomotopyCategory.homMk_comp_homMk (cs.map (covForget J))).symm
  change Arrow.mk (ho (evaluatedEdge (arrow J x)) ≫
    ho ((b.map (covForget J)).ofEq (arrow_target J _).symm rfl)) = _
  erw [homMk_ofEq_eq]
  rw [hbρ,
    homMk_eq_eqToHom_of_degenerate _ c (fiberEdge_map_covForget J c hle)]
  simp only [eqToHom_refl, Category.comp_id, t]
  exact arrow_mk_comp_eqToHom_bookkeeping _ _ _ _ _ _ _

/-- **The local lifting condition for covering monomorphisms.** Write `H = π_* e^*`. For a covering
monomorphism `i : U_R ⟶ j(c₀)`, every vertex `y` of `Cov(C)` and every component
`a ∈ π₀ H(j(c₀))(y)`, there is an edge `ε : y' ⟶ y` of `Cov(C)` over the identity of `ρ(y)` such that
`ε^* a` lies in the image of `H(i)`. -/
theorem exists_lift_kanRestriction {c₀ : C _⦋0⦌} (R : ObjectSieve c₀) (hR : R ∈ J.sieves c₀)
    (y : (covInfinityCat J) _⦋0⦌)
    (a : π₀ (kanValue ((sourceRestriction J ≫ projectionRightExtension J).app (op ⦋0⦌)
      (printedYonedaVertex c₀)) y).obj) :
    ∃ (y' : (covInfinityCat J) _⦋0⦌) (ε : Edge y' y),
      (ε.map (covForget J)).edge = C.σ 0 ((covForget J).app (op ⦋0⦌) y) ∧
      (covForget J).app (op ⦋0⦌) y' = (covForget J).app (op ⦋0⦌) y ∧
      ∃ q : π₀ (kanValue ((sourceRestriction J ≫ projectionRightExtension J).app (op ⦋0⦌)
        (edgeSource (monoOfSieve R))) y').obj,
        mapπ₀ (kanValueMap ((sieveMonoEdge R).map
          (sourceRestriction J ≫ projectionRightExtension J)) y').hom q =
          mapπ₀ (kanRestriction ((sourceRestriction J ≫ projectionRightExtension J).app (op ⦋0⦌)
            (printedYonedaVertex c₀)) ε).hom a := by
  obtain ⟨c, T, rfl⟩ := exists_eq_coverVertex J y
  obtain ⟨T', h, ψ, hψ⟩ := exists_refinement J R hR c T (projectionValueEquiv J _ _ a)
  refine ⟨coverVertex J c T', fiberEdge J c h, ?_, ?_, (projectionValueEquiv J _ _).symm ψ,
    (projectionValueEquiv J _ _).injective ?_⟩
  · rw [fiberEdge_map_covForget, covForget_coverVertex]
  · rw [covForget_coverVertex, covForget_coverVertex]
  · refine ((projectionValueEquiv_naturality J ((sieveMonoEdge R).map (sourceRestriction J)) _
      _).trans ?_).trans (projectionValueEquiv_kanRestriction J _ (fiberEdge J c h) a).symm
    exact (congrArg (· ≫ _) ((projectionValueEquiv J _ _).apply_symm_apply ψ)).trans hψ

end Refinement

/-! ### Mono plus section -/

section Inversion

attribute [local instance] quasicategory_covInfinityCat

open presheaves SiteSheaves

/-- **`e†` is an equivalence once it is a monomorphism and `H(e)` lifts locally.** Write
`H = π_* e^*`, so that `e† = ρ_! H(e)`. Suppose `e†` is a monomorphism and every component of
`H(X)(y)` restricts, along some edge of `Cov(C)` over an identity, into the image of `H(e)`. Then the
unit `η : H(X) ⟶ ρ^* ρ_! H(X)` factors through the monomorphism `ρ^*(e†)`; the adjoint of the
factorization is a section of `e†`, so `e†` is an equivalence. -/
theorem isIso_plus_map_of_lift {U X : (presheaves C) _⦋0⦌} (e : Edge U X)
    (hm : IsMonomorphism (e.map (plus J)))
    (h : ∀ (y : (covInfinityCat J) _⦋0⦌)
      (a : π₀ (kanValue ((sourceRestriction J ≫ projectionRightExtension J).app (op ⦋0⦌) X) y).obj),
      ∃ (y' : (covInfinityCat J) _⦋0⦌) (ε : Edge y' y),
        (ε.map (covForget J)).edge = C.σ 0 ((covForget J).app (op ⦋0⦌) y) ∧
        (covForget J).app (op ⦋0⦌) y' = (covForget J).app (op ⦋0⦌) y ∧
        ∃ q : π₀ (kanValue ((sourceRestriction J ≫ projectionRightExtension J).app (op ⦋0⦌) U)
          y').obj,
          mapπ₀ (kanValueMap (e.map (sourceRestriction J ≫ projectionRightExtension J)) y').hom q =
            mapπ₀ (kanRestriction ((sourceRestriction J ≫ projectionRightExtension J).app (op ⦋0⦌)
              X) ε).hom a) :
    IsIso (ho (e.map (plus J))) := by
  let H := sourceRestriction J ≫ projectionRightExtension J
  let η := (forgetAdjunctionUnit J).val
  let eH := e.map H
  let mR := (eH.map (forgetLeftExtension J)).map (forgetRestriction J)
  have hmR : IsMonomorphism mR :=
    HomotopyCategorySheaves.isMonomorphism_restrict (covForget J) (m := eH.map
      (forgetLeftExtension J)) hm
  have hnat : ho eH ≫ ho (η.component (H.app (op ⦋0⦌) X)) =
      ho (η.component (H.app (op ⦋0⦌) U)) ≫ ho mR :=
    forgetAdjunctionUnit_naturality J eH
  obtain ⟨φ, hφ⟩ : ∃ φ, φ ≫ ho mR = ho (η.component (H.app (op ⦋0⦌) X)) := by
    refine SieveSubobjects.exists_factorization_of_yoneda hmR _ fun y g ↦ ?_
    rw [exists_comp_eq_iff_yonedaClass_mem_range, yonedaClass_comp]
    obtain ⟨y', ε, hε, hy, q, hq⟩ := h y (yonedaClass g)
    let A := (forgetLeftExtension J).app (op ⦋0⦌) (H.app (op ⦋0⦌) U)
    let B := (forgetLeftExtension J).app (op ⦋0⦌) (H.app (op ⦋0⦌) X)
    have h₁ : π₀ (kanValue ((forgetRestriction J).app (op ⦋0⦌) A) y').obj =
        π₀ (kanValue ((forgetRestriction J).app (op ⦋0⦌) A) y).obj :=
      congrArg (fun K : KanCat.{u} ↦ π₀ K.obj) (((kanValue_restrict (covForget J) A y').trans
        (congrArg (kanValue A) hy)).trans (kanValue_restrict (covForget J) A y).symm)
    refine ⟨cast h₁ (mapπ₀ (kanValueMap (η.component (H.app (op ⦋0⦌) U)) y').hom q), ?_⟩
    apply (cast_inj (h := congrArg (fun K : KanCat.{u} ↦ π₀ K.obj)
      ((kanValue_restrict (covForget J) B y).trans (congrArg (kanValue B)
        (rfl : (covForget J).app (op ⦋0⦌) y = (covForget J).app (op ⦋0⦌) y))))).1
    refine (mapπ₀_kanValueMap_restrict' (covForget J) (eH.map (forgetLeftExtension J)) y rfl
      _).trans ?_
    rw [cast_cast]
    refine (mapπ₀_kanValueMap_restrict' (covForget J) (eH.map (forgetLeftExtension J)) y' hy
      _).symm.trans ?_
    rw [← mapπ₀_kanValueMap_square hnat y' q, hq, ← mapπ₀_kanRestriction_kanValueMap]
    exact mapπ₀_kanRestriction_restrict (covForget J) B ε hε rfl hy _
  have hη := (forgetAdjunctionUnit J).property
  obtain ⟨f, hf⟩ := (isUnit_bijective η hη (H.app (op ⦋0⦌) X)
    ((forgetLeftExtension J).app (op ⦋0⦌) (H.app (op ⦋0⦌) U))).2 φ
  have hsec : f ≫ ho (eH.map (forgetLeftExtension J)) = 𝟙 _ := by
    apply (isUnit_bijective η hη (H.app (op ⦋0⦌) X)
      ((forgetLeftExtension J).app (op ⦋0⦌) (H.app (op ⦋0⦌) X))).1
    have e₁ : (mapHomotopyCategory (forgetRestriction J)).map
        (f ≫ ho (eH.map (forgetLeftExtension J))) =
        (mapHomotopyCategory (forgetRestriction J)).map f ≫ ho mR := by
      rw [Functor.map_comp, mapHomotopyCategory_map_homMk]
      rfl
    dsimp only
    rw [e₁, CategoryTheory.Functor.map_id]
    exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ho mR) hf).trans hφ)).trans
      (Category.comp_id _).symm
  have hsec' : f ≫ ho (e.map (plus J)) = 𝟙 _ := hsec
  refine ⟨⟨f, ?_, hsec'⟩⟩
  apply IsTruncatedMorphism.homMk_cancel hm
  exact (Category.assoc _ _ _).trans ((congrArg _ hsec').trans
    ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- **The plus construction inverts covering monomorphisms**, a step of the proof of HTT
Proposition 6.2.2.7. For every
Grothendieck topology `J` on `C` and every covering monomorphism `i : U ⟶ j(c)`, the map
`i† : U† ⟶ j(c)†` is an equivalence. -/
theorem plusInvertsCoveringMonos : PlusInvertsCoveringMonos J := by
  rintro i ⟨c₀, R, hR, rfl⟩
  have hm := isMonomorphism_plus_map_coveringEdge J ⟨c₀, R, hR, rfl⟩
  have key : ∀ {Y : (presheaves C) _⦋0⦌} (hY : Y = printedYonedaVertex c₀)
      {U : (presheaves C) _⦋0⦌} (e : Edge U Y), IsMonomorphism (e.map (plus J)) →
      (∀ (y : (covInfinityCat J) _⦋0⦌)
        (a : π₀ (kanValue ((sourceRestriction J ≫ projectionRightExtension J).app (op ⦋0⦌)
          (printedYonedaVertex c₀)) y).obj),
        ∃ (y' : (covInfinityCat J) _⦋0⦌) (ε : Edge y' y),
          (ε.map (covForget J)).edge = C.σ 0 ((covForget J).app (op ⦋0⦌) y) ∧
          (covForget J).app (op ⦋0⦌) y' = (covForget J).app (op ⦋0⦌) y ∧
          ∃ q : π₀ (kanValue ((sourceRestriction J ≫ projectionRightExtension J).app (op ⦋0⦌) U)
            y').obj,
            mapπ₀ (kanValueMap ((e.ofEq rfl hY).map
              (sourceRestriction J ≫ projectionRightExtension J)) y').hom q =
              mapπ₀ (kanRestriction ((sourceRestriction J ≫ projectionRightExtension J).app
                (op ⦋0⦌) (printedYonedaVertex c₀)) ε).hom a) →
      IsIso (ho (e.map (plus J))) := by
    intro Y hY U e hm h
    subst hY
    exact isIso_plus_map_of_lift J e hm h
  exact key (monoOfSieve_target R) (coveringEdge (monoOfSieve R)) hm
    (exists_lift_kanRestriction J R hR)

end Inversion

end CoveringSievePlus

end

end HigherToposTheory
