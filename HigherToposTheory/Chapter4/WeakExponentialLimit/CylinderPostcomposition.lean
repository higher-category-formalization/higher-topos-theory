module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.ParameterizedTranspose
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ParameterizedTranspose
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ParameterizedUnitDiagonals
import all HigherToposTheory.Chapter4.WeakExponentialLimit.GeneralCoherentMateFibers
import HigherToposTheory.Chapter4.FatJoin
import all LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
import all LeanFormalizations.Quasicategories.RightMappingSpaces
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction

/-!
# Comparing postcomposition on right and cylinder mapping spaces

Read the cone used by the chosen right mapping-space postcomposition as a
square of cylinders. The two endpoint restrictions are the actual comparison
maps, not just the corresponding functions on components.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.IntervalCorrespondence LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C U V : SSet.{u}}

local notation "I" => Δ[1]
local notation "RMap" => LeanFormalizations.Quasicategories.rightMappingSpace
local notation "J" => LeanFormalizations.Quasicategories.simplicialJoinBifunctor
local notation "prism(" p ")" => Iso.hom (β_ _ I) ≫ Subtype.val (cylinderMappingFiberHomEquiv _ _ p)

private theorem simplex_prism (n : ℕ) :
    (lift (𝟙 (Δ[n] : SSet.{u})) (stdSimplex.isTerminalObj₀.from _) ▷ I) ≫
      fatJoinCylinderComparison Δ[n] Δ[0] = (β_ _ _).hom ≫ cylinderToSuffixPointJoin n := by
  apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso n 0).hom).mp
  apply stdSimplex_hom_ext_on_vertices
  rintro ⟨a, t⟩
  have ht (i : Fin 2) (h : t 0 = i) :
      (intervalFace (Δ[n] : SSet.{u}) i).app (op ⦋0⦌) a = (a, t) := by
    apply Prod.ext
    · rfl
    · apply stdSimplex.ext
      intro j
      have : j = 0 := by omega
      subst j
      exact h.symm
  rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) (t 0) with h | h
  · rw [← ht 0 h]
    suffices eq : intervalFace (Δ[n] : SSet.{u}) 0 ≫
          (lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ▷ I) ≫
            fatJoinCylinderComparison Δ[n] Δ[0] =
          intervalFace _ 0 ≫ (β_ _ _).hom ≫ cylinderToSuffixPointJoin n by
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (· ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso n 0).hom) eq)
        (op ⦋0⦌)) a
    change SSet.ι₀ ≫ _ = SSet.ι₀ ≫ _
    rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, ι₀_fatJoinCylinderComparison,
      lift_fst_assoc, Category.id_comp, ← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint,
      (cylinderToSuffixPointJoin_endpoints n).1]
    rfl
  · rw [← ht 1 h]
    suffices eq : intervalFace (Δ[n] : SSet.{u}) 1 ≫
          (lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ▷ I) ≫
            fatJoinCylinderComparison Δ[n] Δ[0] =
          intervalFace _ 1 ≫ (β_ _ _).hom ≫ cylinderToSuffixPointJoin n by
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (· ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso n 0).hom) eq)
        (op ⦋0⦌)) a
    change SSet.ι₁ ≫ _ = SSet.ι₁ ≫ _
    rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, ι₁_fatJoinCylinderComparison,
      lift_snd_assoc, ← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint,
      (cylinderToSuffixPointJoin_endpoints n).2]
    exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)

private theorem prism_pre {x y : C _⦋0⦌} (p : V ⟶ cylinderMappingFiber x y) (u : U ⟶ V) :
    (u ▷ I) ≫ (prism(p)) = (prism(u ≫ p)) := by
  rw [cylinderMappingFiberHomEquiv_naturality, ← Category.assoc, ← Category.assoc]
  rfl

private theorem cone_face {x y : C _⦋0⦌} (e : (Δ[1] : SSet.{u}) ⟶ C)
    (i : (Δ[0] : SSet.{u}) ⟶ I) (hi : i ≫ e = SSet.const y)
    (W : (LeanFormalizations.Quasicategories.simplicialJoinUnderRight I).obj U ⟶ Under.mk e)
    (p : U ⟶ RMap x y)
    (hp : p ≫ pullback.fst _ _ =
      (simplicialJoinUnderRightAdjunction I).homEquiv U (Under.mk e) W ≫
        leftJoinExtensionsRestrict i e ≫ eqToHom (congrArg leftJoinExtensions hi)) :
    (lift (𝟙 U) (stdSimplex.isTerminalObj₀.from U ≫ i) ▷ I) ≫
      fatJoinCylinderComparison U I ≫ W.right =
        (prism(p ≫ rightMappingSpaceToCylinderFiber x y)) := by
  suffices h : ∀ {n : ℕ} (k : (Δ[n] : SSet.{u}) ⟶ U),
      (k ▷ I) ≫ (lift (𝟙 U) (stdSimplex.isTerminalObj₀.from U ≫ i) ▷ I) ≫
        fatJoinCylinderComparison U I ≫ W.right =
          (k ▷ I) ≫ (prism(p ≫ rightMappingSpaceToCylinderFiber x y)) by
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    rintro ⟨a,t⟩
    have he := ConcreteCategory.congr_hom
      (NatTrans.congr_app (h (SSet.yonedaEquiv.symm a)) (op ⦋n⦌))
      ((SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})), t) : ((Δ[n] : SSet.{u}) ⊗ I) _⦋n⦌)
    have hgen : (SSet.yonedaEquiv.symm a ▷ I).app (op ⦋n⦌)
        (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})), t) = (a, t) := by
      apply Prod.ext
      · exact SSet.yonedaEquiv_symm_app_id a
      · rfl
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, hgen] at he
    exact he
  intro n k
  let a := SSet.yonedaEquiv k
  have r : (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv Δ[n] x y
      (k ≫ p)).val = (J).map (k ×ₘ i) ≫ W.right := by
    have hr := rightMappingConeSimplex x (p.app (op ⦋n⦌) a)
    rw [← SSet.yonedaEquiv_symm_comp, show SSet.yonedaEquiv.symm a = k from
      Equiv.symm_apply_apply _ _] at hr
    rw [← hr]
    change ((p ≫ pullback.fst _ _).app (op ⦋n⦌) a).right = _
    rw [hp]
    change ((leftJoinExtensionsRestrictTo i hi).app (op ⦋n⦌)
      ((((simplicialJoinUnderRightAdjunction I).homEquiv U (Under.mk e)) W).app _ a)).right = _
    rw [leftJoinExtensionsRestrictTo_app_right, simplicialJoinUnderRight_homEquiv_app_right,
      ← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp,
      Category.comp_id, show SSet.yonedaEquiv.symm a = k from Equiv.symm_apply_apply _ _]
  have he : k ≫ lift (𝟙 U) (stdSimplex.isTerminalObj₀.from U ≫ i) =
      lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ (k ⊗ₘ i) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp only [Category.assoc, tensorHom_fst,
      tensorHom_snd, lift_fst, lift_snd, lift_fst_assoc, lift_snd_assoc, Category.comp_id,
      Category.id_comp]
    rw [← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (k ≫ _) (stdSimplex.isTerminalObj₀.from _)]
  rw [prism_pre, ← Category.assoc k p, rightMappingSpaceToCylinderFiber_computation, r,
    ← Category.assoc, ← comp_whiskerRight, he, comp_whiskerRight, Category.assoc,
    ← Category.assoc ((k ⊗ₘ i) ▷ I), fatJoinCylinderComparison_naturality,
    Category.assoc, ← Category.assoc, simplex_prism, Category.assoc]
  rfl

private def prismEdge {x y : C _⦋0⦌} (p : U ⟶ cylinderMappingFiber x y) :=
  diagramEdge (prism(p)) (prism_start p) (prism_end p)

private theorem prismEdge_curry {x y : C _⦋0⦌} (p : U ⟶ cylinderMappingFiber x y) :
    curry (prism(p)) = SSet.yonedaEquiv.symm (prismEdge p).edge :=
  (Equiv.symm_apply_apply _ _).symm

/-- The actual right mapping-space postcomposition extends the pair of
cylinders to a triangle over the entire right mapping space. -/
theorem rightMappingSpacePostcompose_composesOver [C.Quasicategory] (x : C _⦋0⦌)
    {y z : C _⦋0⦌} (e : C.Edge y z) :
    ComposesOver (prism(rightMappingSpaceToCylinderFiber x y))
      (snd _ I ≫ SSet.yonedaEquiv.symm e.edge)
      (prism(rightMappingSpacePostcompose x e ≫ rightMappingSpaceToCylinderFiber x z)) := by
  let U := RMap x y
  let d := SSet.yonedaEquiv.symm e.edge
  let E := (simplicialJoinUnderRightAdjunction I).homEquiv U (Under.mk d)
  let W := E.symm (unitEdgeCone x e)
  let s := fatJoinCylinderComparison U I ≫ W.right
  have h₀ : intervalFace (U ⊗ I) 0 ≫ s = SSet.const x := by
    have h := simplicialJoinUnderRight_homEquiv_projection (U := U) (p := Under.mk d) W
    rw [show E W = _ from E.apply_symm_apply (unitEdgeCone x e)] at h
    change SSet.ι₀ ≫ fatJoinCylinderComparison U I ≫ W.right = _
    rw [← Category.assoc, ι₀_fatJoinCylinderComparison, Category.assoc]
    change fst U I ≫ LeanFormalizations.Quasicategories.simplicialJoinInl U I ≫ W.right = _
    rw [← h, unitEdgeCone, Category.assoc]
    have t : (pullback.fst (leftJoinExtensionsProjection (unitEdgeDiagram e))
        (SSet.const x) : rightMappingSpaceOverEdge x e ⟶ _) ≫
        leftJoinExtensionsProjection (Under.mk d).hom =
        pullback.snd (leftJoinExtensionsProjection (unitEdgeDiagram e)) (SSet.const x) ≫
          SSet.const x := pullback.condition
    rw [t, SSet.comp_const, SSet.comp_const, SSet.comp_const]
  have h₁ : intervalFace (U ⊗ I) 1 ≫ s = snd U I ≫ d := by
    change SSet.ι₁ ≫ fatJoinCylinderComparison U I ≫ W.right = _
    rw [← Category.assoc, ι₁_fatJoinCylinderComparison, Category.assoc]
    exact congrArg (snd U I ≫ ·) (Under.w W)
  have hf : (intervalFace U 0 ▷ I) ≫ s = (prism(rightMappingSpaceToCylinderFiber x y)) := by
    have t := cone_face d _ (e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero y))
      W (𝟙 (RMap x y)) (by
        rw [show E W = _ from E.apply_symm_apply (unitEdgeCone x e), unitEdgeCone,
          Category.assoc, ← rightMappingSpaceOverEdgeToSource_cone, ← Category.assoc,
          rightMappingSpaceOverEdgeSection_comp])
    rw [Category.id_comp, stdSimplex.δ_one_eq_const, SSet.comp_const] at t
    exact t
  have hg : (intervalFace U 1 ▷ I) ≫ s =
      (prism(rightMappingSpacePostcompose x e ≫ rightMappingSpaceToCylinderFiber x z)) := by
    have t := cone_face d _ (e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero z))
      W (rightMappingSpacePostcompose x e) (by
        rw [show E W = _ from E.apply_symm_apply (unitEdgeCone x e), unitEdgeCone,
          Category.assoc, ← rightMappingSpaceOverEdgeToTarget_cone, ← Category.assoc]; rfl)
    rw [stdSimplex.δ_zero_eq_const, SSet.comp_const] at t
    exact t
  let f := prismEdge (rightMappingSpaceToCylinderFiber x y)
  let g := prismEdge (rightMappingSpacePostcompose x e ≫ rightMappingSpaceToCylinderFiber x z)
  let k := e.map (constantDiagrams U C)
  apply (comp_iff f k g (prismEdge_curry _) (constant_side U e) (prismEdge_curry _)).mpr
  have H := diagram_square (Edge.id _) g f k s
    (by rw [h₀, Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm,
          ← SSet.yonedaEquiv_symm_comp, ← curry_constantDiagrams, SSet.yonedaEquiv_symm_zero,
          SSet.comp_const, ← curry_natural_left, SSet.comp_const])
    (by rw [hg]; exact prismEdge_curry _) (by rw [hf]; exact prismEdge_curry _)
    (by rw [h₁]; exact constant_side U e)
  simpa using H.symm

-- Sweep a right homotopy of diagram edges into a homotopy of cylinders,
-- as in `PointedYonedaTriangles`, keeping both endpoints fixed.
private def sweepOrder : Fin 2 × Fin 2 →o Fin 3 where
  toFun p := if p.1 = 0 then 0 else p.2.succ
  monotone' p q h := by
    have hp := h.1
    have hq := h.2
    dsimp only
    split_ifs <;> simp_all

private def sweep : (Δ[1] : SSet.{u}) ⊗ I ⟶ Δ[2] where
  app _ := ↾fun t ↦ stdSimplex.objMk (sweepOrder.comp
    ((stdSimplex.asOrderHom t.1).prod (stdSimplex.asOrderHom t.2)))
  naturality _ _ _ := rfl

private def sweepFamily (U : SSet.{u}) : I ⊗ (U ⊗ I) ⟶ U ⊗ Δ[2] :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ sweep)

private theorem sweep_side (U : SSet.{u}) (i : Fin 2) (j : Fin 3)
    (h : ∀ k : Fin 2, sweepOrder (k,i) = (SimplexCategory.δ j).toOrderHom k) :
    I ◁ intervalFace U i ≫ sweepFamily U = (β_ I U).hom ≫ U ◁ stdSimplex.δ j := by
  apply CartesianMonoidalCategory.hom_ext
  · rfl
  · apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro t
    apply stdSimplex.ext
    intro k
    exact h (t.1 k)

private theorem prism_eq [C.Quasicategory] {x y : C _⦋0⦌}
    (p q : U ⟶ cylinderMappingFiber x y) (h : homMk (prismEdge p) = homMk (prismEdge q)) :
    toKanHomotopyCategory.map p = toKanHomotopyCategory.map q := by
  have he : curry (SSet.const y : U ⊗ I ⟶ C) =
      SSet.yonedaEquiv.symm (Edge.id ((constantDiagrams U C).app (op ⦋0⦌) y)).edge := by
    rw [Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm,
      ← SSet.yonedaEquiv_symm_comp, ← curry_constantDiagrams, SSet.yonedaEquiv_symm_zero,
      SSet.comp_const, ← curry_natural_left, SSet.comp_const]
  obtain ⟨s, h₂, h₀, h₁⟩ := (comp_iff (prismEdge p) (Edge.id _) (prismEdge q)
    (prismEdge_curry p) he (prismEdge_curry q)).mpr (by simpa using h)
  let m := sweepFamily U ≫ s
  have hm₀ : leftCylinderEndpoint 0 (U ⊗ I) ≫ m = SSet.const x := by
    have e : leftCylinderEndpoint 0 (U ⊗ I) ≫ sweepFamily U =
        fst _ _ ≫ intervalFace U 0 ≫ U ◁ stdSimplex.δ (2 : Fin 3) := by
      apply CartesianMonoidalCategory.hom_ext
      · rfl
      · apply stdSimplex_hom_ext_on_vertices; intro; rfl
    dsimp only [m]
    rw [← Category.assoc, e,
      Category.assoc, Category.assoc, h₂, prism_start, SSet.comp_const]
  have hm₁ : leftCylinderEndpoint 1 (U ⊗ I) ≫ m = SSet.const y := by
    have e : leftCylinderEndpoint 1 (U ⊗ I) ≫ sweepFamily U = U ◁ stdSimplex.δ (0 : Fin 3) := by
      apply CartesianMonoidalCategory.hom_ext
      · rfl
      · apply stdSimplex_hom_ext_on_vertices; intro; rfl
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s) e).trans h₀)
  let H := (cylinderMappingFiberHomEquiv x y).symm ⟨m, hm₀, hm₁⟩
  have hH (i : Fin 2) (j : Fin 3)
      (hij : ∀ k : Fin 2, sweepOrder (k,i) = (SimplexCategory.δ j).toOrderHom k)
      (v : U ⟶ cylinderMappingFiber x y) (hv : U ◁ stdSimplex.δ j ≫ s = prism(v)) :
      intervalFace U i ≫ H = v := by
    apply (cylinderMappingFiberHomEquiv x y).injective
    apply Subtype.ext
    rw [cylinderMappingFiberHomEquiv_naturality, show (cylinderMappingFiberHomEquiv x y H).val = m
      by dsimp only [H]; rw [Equiv.apply_symm_apply]]
    dsimp only [m]
    rw [ ← Category.assoc, sweep_side U i j hij,
      Category.assoc, hv, SymmetricCategory.symmetry_assoc]
  exact map_eq_of_homotopy_of_inverts_anodyneExtensions toKanHomotopyCategory
    (fun _ _ _ hi ↦ isIso_toKanHomotopyCategory_map_of_anodyneExtensions hi)
    (homotopy_fromCylinder H (hH 0 2 (by intro k; fin_cases k <;> rfl) p h₂)
      (hH 1 1 (by intro k; fin_cases k <;> rfl) q h₁))

private theorem post_eq [C.Quasicategory] {x y z : C _⦋0⦌}
    {f : U ⟶ cylinderMappingFiber x y} {e : C.Edge y z}
    {p q : U ⟶ cylinderMappingFiber x z}
    (hp : ComposesOver (prism(f)) (snd U I ≫ SSet.yonedaEquiv.symm e.edge) (prism(p)))
    (hq : ComposesOver (prism(f)) (snd U I ≫ SSet.yonedaEquiv.symm e.edge) (prism(q))) :
    toKanHomotopyCategory.map p = toKanHomotopyCategory.map q := by
  have aux (k : U ⟶ cylinderMappingFiber x z) :=
    comp_iff (prismEdge f) (e.map (constantDiagrams U C)) (prismEdge k)
      (prismEdge_curry f) (constant_side U e) (prismEdge_curry k)
  exact prism_eq p q (((aux p).mp hp).symm.trans ((aux q).mp hq))

local notation "RM" => LeanFormalizations.Quasicategories.rightMappingSpaceMap

/-- The comparison square for an arbitrary cylinder realization of
`h ↦ e ∘ m(h)`, with the chosen right mapping-space action on top. -/
theorem ComposesOver.postcompose_map [C.Quasicategory] (m : V ⟶ C) {a b : V _⦋0⦌}
    {z : C _⦋0⦌} (e : C.Edge (m.app (op ⦋0⦌) b) z)
    (q : cylinderMappingFiber a b ⟶ cylinderMappingFiber (m.app (op ⦋0⦌) a) z)
    (hq : ComposesOver ((prism(𝟙 (cylinderMappingFiber a b))) ≫ m)
      (snd _ I ≫ SSet.yonedaEquiv.symm e.edge) (prism(q))) :
    toKanHomotopyCategory.map (rightMappingSpaceToCylinderFiber a b ≫ q) =
      toKanHomotopyCategory.map ((RM m a b ≫ rightMappingSpacePostcompose _ e) ≫
        rightMappingSpaceToCylinderFiber _ z) := by
  have h := hq.whisker (rightMappingSpaceToCylinderFiber a b) (𝟙 C)
  simp only [Category.comp_id] at h
  rw [← Category.assoc, prism_pre, Category.comp_id, ← Category.assoc _ (snd _ _),
    whiskerRight_snd, prism_pre] at h
  have k := (rightMappingSpacePostcompose_composesOver (m.app (op ⦋0⦌) a) e).whisker
    (RM m a b) (𝟙 C)
  simp only [Category.comp_id] at k
  rw [prism_pre, ← Category.assoc _ (snd _ _), whiskerRight_snd, prism_pre,
    ← Category.assoc (RM _ _ _) (rightMappingSpacePostcompose _ _)] at k
  rw [← rightMappingSpaceToCylinderFiber_naturality] at k
  apply post_eq (e := e) (f := rightMappingSpaceToCylinderFiber a b ≫
    cylinderMappingFiberMap m a b) _ k
  rw [cylinderMappingFiberMap_homEquiv, ← Category.assoc]
  exact h

private theorem cylinderComparison_iso [C.Quasicategory] (a b : C _⦋0⦌) :
    IsIso (toKanHomotopyCategory.map (rightMappingSpaceToCylinderFiber a b)) := by
  let : (RMap a b).KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex a b
  let : (cylinderMappingFiber a b).KanComplex := cylinderMappingFiber_kanComplex a b
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber a b)

private theorem cancel_iso_square {A B D E : SSet.{u}} {i : A ⟶ B} {j : D ⟶ E}
    {f : A ⟶ D} {g : B ⟶ E} (hi : IsIso (toKanHomotopyCategory.map i))
    (hj : IsIso (toKanHomotopyCategory.map j))
    (h : toKanHomotopyCategory.map (i ≫ g) = toKanHomotopyCategory.map (f ≫ j)) :
    IsIso (toKanHomotopyCategory.map g) ↔ IsIso (toKanHomotopyCategory.map f) := by
  rw [Functor.map_comp, Functor.map_comp] at h
  constructor
  · intro hg
    have : IsIso (toKanHomotopyCategory.map f ≫ toKanHomotopyCategory.map j) := h ▸ inferInstance
    exact IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map j)
  · intro hf
    have : IsIso (toKanHomotopyCategory.map i ≫ toKanHomotopyCategory.map g) :=
      h.symm ▸ inferInstance
    exact IsIso.of_isIso_comp_left (toKanHomotopyCategory.map i) _

/-- The parameter can also be any space mapping by a weak equivalence to
the cylinder mapping space. This allows pulling back along a twisted projection. -/
theorem ComposesOver.postcompose_iso_iff [C.Quasicategory] [V.Quasicategory]
    (m : V ⟶ C) {a b : V _⦋0⦌} {z : C _⦋0⦌} (e : C.Edge (m.app (op ⦋0⦌) b) z)
    (p : U ⟶ cylinderMappingFiber a b) (q : U ⟶ cylinderMappingFiber (m.app (op ⦋0⦌) a) z)
    (hp : IsIso (toKanHomotopyCategory.map p))
    (hq : ComposesOver ((prism(p)) ≫ m) (snd _ I ≫ SSet.yonedaEquiv.symm e.edge) (prism(q))) :
    IsIso (toKanHomotopyCategory.map q) ↔ IsIso (toKanHomotopyCategory.map
      (RM m a b ≫ rightMappingSpacePostcompose _ e)) := by
  let W := cylinderMappingFiber a b
  obtain ⟨r, hr⟩ := exists_cylinder_composite ((prism(𝟙 W)) ≫ m)
    (snd W I ≫ SSet.yonedaEquiv.symm e.edge) (a := m.app (op ⦋0⦌) a) (c := z)
    (by rw [← Category.assoc, prism_start, SSet.const_comp])
    (by rw [← Category.assoc, prism_end, SSet.const_comp, intervalFace, lift_snd_assoc,
          ← SSet.comp_const (stdSimplex.isTerminalObj₀.from W) (stdSimplex.obj₀Equiv.symm 0),
          Category.assoc,
          ← stdSimplex.δ_one_eq_const, e.δ_one_yonedaEquiv_symm,
          SSet.yonedaEquiv_symm_zero, SSet.comp_const])
    (by rw [intervalFace, lift_snd_assoc,
          ← SSet.comp_const (stdSimplex.isTerminalObj₀.from W), Category.assoc,
          ← stdSimplex.δ_zero_eq_const, e.δ_zero_yonedaEquiv_symm,
          SSet.yonedaEquiv_symm_zero, SSet.comp_const])
  have h := hr.whisker p (𝟙 C)
  simp only [Category.comp_id] at h
  rw [← Category.assoc, prism_pre, Category.comp_id, ← Category.assoc _ (snd _ _),
    whiskerRight_snd, prism_pre] at h
  have heq : toKanHomotopyCategory.map q = toKanHomotopyCategory.map (p ≫ r) := by
    apply post_eq (f := p ≫ cylinderMappingFiberMap m a b) (e := e) <;>
      rw [cylinderMappingFiberMap_homEquiv, ← Category.assoc]
    · exact hq
    · exact h
  rw [heq, Functor.map_comp, ← cancel_iso_square (cylinderComparison_iso a b)
    (cylinderComparison_iso _ _) (hr.postcompose_map m e r)]
  exact ⟨fun _ ↦ IsIso.of_isIso_comp_left (toKanHomotopyCategory.map p) _,
    fun _ ↦ inferInstance⟩
