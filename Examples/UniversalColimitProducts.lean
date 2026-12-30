module

import HigherToposTheory.Chapter5.OrdinarySiftedCategories
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter7.UniversalColimitProducts
import Mathlib.LinearAlgebra.Prod

/-!
# Products and coproducts

Examples for HTT Remark 5.5.8.12, with colimits indexed by two points. This shape is not sifted.

* In an ∞-topos, `(A ⊔ B) × Y` is the coproduct of `A × Y` and `B × Y`.
* The lattice of subspaces of the plane `ℚ²` has products (intersections) and coproducts (sums).
  They do not distribute: for three distinct lines, `(A + B) ∩ C = C`, while `A ∩ C = B ∩ C = 0`.
  So in its nerve products do not preserve colimits separately in each variable.
-/

open CategoryTheory Limits Opposite HigherToposTheory SSet MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory
open scoped Simplicial

universe u

namespace UniversalColimitProductsExamples

noncomputable section

/-- The product of two objects, for a choice `b` of binary products. -/
abbrev prodObj {X : SSet.{u}} (b : X ⊗ X ⟶ (ihom (simplicialLeftCone binaryProductShape)).obj X)
    (x y : X _⦋0⦌) : X _⦋0⦌ :=
  (b ≫ evalAtVertex (simplicialLeftConeVertex binaryProductShape) X).app (op ⦋0⦌) (x, y)

theorem prodCone_app {K X : SSet.{u}}
    (b : X ⊗ X ⟶ (ihom (simplicialLeftCone binaryProductShape)).obj X)
    (c : simplicialRightCone K ⟶ X) (Y : X _⦋0⦌) (v : (simplicialRightCone K) _⦋0⦌) :
    (c ≫ lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X ≫ SSet.yonedaEquiv.symm Y) ≫ b ≫
      evalAtVertex (simplicialLeftConeVertex binaryProductShape) X).app (op ⦋0⦌) v =
        prodObj b (c.app (op ⦋0⦌) v) Y := by
  have hY : stdSimplex.isTerminalObj₀.from X ≫ SSet.yonedaEquiv.symm Y = SSet.const Y := by
    rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from X)]
    congr 1
    exact SSet.yonedaEquiv.injective (by simp)
  rw [hY]
  have hv : (SSet.const Y : X ⟶ X).app (op ⦋0⦌) (c.app (op ⦋0⦌) v) = Y := by
    change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op Y = Y
    rw [SimplexCategory.const_eq_id, op_id, X.map_id_apply]
  exact congrArg (prodObj b (c.app (op ⦋0⦌) v)) hv

/-- Two points. -/
abbrev TwoPoints : SSet.{u} := nerve (Discrete (ULift.{u} Bool))

theorem not_isSifted_twoPoints : ¬ HigherToposTheory.IsSifted TwoPoints.{u} := by
  intro h
  have := isSifted_of_isSifted_nerve h
  exact Bool.false_ne_true (constant_of_preserves_morphisms
    (fun x : Discrete (ULift.{u} Bool) ↦ x.as.down)
    (fun _ _ f ↦ congrArg ULift.down (Discrete.eq_of_hom f)) ⟨⟨false⟩⟩ ⟨⟨true⟩⟩)

theorem small_twoPoints : FunctorToTypes.Small.{u} TwoPoints.{u + 1} := fun d ↦ by
  refine small_of_injective (β := Bool) (f := fun F ↦ (F.obj 0).as.down) fun F G h ↦ ?_
  have hF (i) : F.obj i = F.obj 0 := (Discrete.ext (Discrete.eq_of_hom (F.map' 0 i))).symm
  have hG (i) : G.obj i = G.obj 0 := (Discrete.ext (Discrete.eq_of_hom (G.map' 0 i))).symm
  exact CategoryTheory.Functor.ext
    (fun i ↦ (hF i).trans ((Discrete.ext (ULift.down_injective h)).trans (hG i).symm))
    fun _ _ _ ↦ Subsingleton.elim _ _

/-- In an ∞-topos, coproducts distribute over products. If `c` is a coproduct diagram, there is a
coproduct diagram with the value `c v × Y` at each vertex `v` of the cone. In particular its cone
point is `(A ⊔ B) × Y`. -/
theorem exists_coproductDiagram_prod {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {b : X ⊗ X ⟶ (ihom (simplicialLeftCone binaryProductShape)).obj X}
    (hb : IsBinaryProductFamily b) (Y : X _⦋0⦌) (c : simplicialRightCone TwoPoints.{u + 1} ⟶ X)
    (hc : IsColimitDiagram c) :
    ∃ c' : simplicialRightCone TwoPoints.{u + 1} ⟶ X, IsColimitDiagram c' ∧
      ∀ v, c'.app (op ⦋0⦌) v = prodObj b (c.app (op ⦋0⦌) v) Y := by
  have : FunctorToTypes.Small.{u} TwoPoints.{u + 1} := small_twoPoints
  exact ⟨_, (hX.binaryProductPreservesColimitsSeparately hb).1 (SSet.yonedaEquiv.symm Y) c hc,
    prodCone_app b c Y⟩

section Lattice

variable {P : Type u} [PartialOrder P]

/-- In the nerve of a poset, binary products are greatest lower bounds. -/
theorem isGLB_prodObj {b : nerve P ⊗ nerve P ⟶
      (ihom (simplicialLeftCone binaryProductShape)).obj (nerve P)}
    (hb : IsBinaryProductFamily b) (x y : P) :
    IsGLB {x, y} (nerveEquiv (prodObj b (nerveEquiv.symm x) (nerveEquiv.symm y))) := by
  let z : (nerve P ⊗ nerve P) _⦋0⦌ := (nerveEquiv.symm x, nerveEquiv.symm y)
  let E := functorSimplicialSetVertexEquiv _ (nerve P) (b.app (op ⦋0⦌) z)
  have hE (v : (simplicialLeftCone binaryProductShape.{u}) _⦋0⦌) :
      E.app (op ⦋0⦌) v = (b ≫ evalAtVertex v (nerve P)).app (op ⦋0⦌) z := by
    have h := evalAtVertex_app_functionSpaceVertexEquiv E v
    rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at h
    exact h.symm.trans (congrArg ((evalAtVertex v (nerve P)).app (op ⦋0⦌))
      ((functorSimplicialSetVertexEquiv _ (nerve P)).symm_apply_apply _))
  have hfoot (i : Bool) :
      posetNerveEval (simplicialJoinInr (Δ[0] : SSet.{u}) binaryProductShape ≫ E)
      (SSet.yonedaEquiv (if i then coprod.inr else coprod.inl)) = if i then y else x := by
    have h : E.app (op ⦋0⦌) (binaryProductFoot i) = nerveEquiv.symm (if i then y else x) := by
      rw [hE]
      cases i
      · exact congrArg (fun f : nerve P ⊗ nerve P ⟶ nerve P ↦ f.app (op ⦋0⦌) z) hb.fst_eq
      · exact congrArg (fun f : nerve P ⊗ nerve P ⟶ nerve P ↦ f.app (op ⦋0⦌) z) hb.snd_eq
    rw [binaryProductFoot, SSet.yonedaEquiv_comp] at h
    exact (congrArg nerveEquiv h).trans (Equiv.apply_symm_apply _ _)
  have hlim := (isLimitDiagram_nerve_iff E).1 (hb.isLimit z)
  have hapex :
      leftConeApex E = nerveEquiv (prodObj b (nerveEquiv.symm x) (nerveEquiv.symm y)) := by
    have hv : (simplicialJoinInl (Δ[0] : SSet.{u}) binaryProductShape).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) = simplicialLeftConeVertex binaryProductShape := by
      refine congrArg ((simplicialJoinInl (Δ[0] : SSet.{u}) binaryProductShape).app (op ⦋0⦌)) ?_
      apply stdSimplex.ext
      intro i
      exact Subsingleton.elim (α := Fin 1) _ _
    exact congrArg nerveEquiv ((congrArg (E.app (op ⦋0⦌)) hv).trans (hE _))
  rw [hapex] at hlim
  refine ⟨?_, fun w hw ↦ hlim.2 ?_⟩
  · rintro _ (rfl | rfl)
    · exact hlim.1 ⟨_, hfoot false⟩
    · exact hlim.1 ⟨_, hfoot true⟩
  · -- A lower bound `w` of `x` and `y`: the diagram factors through the elements above `w`.
    have hx : w ≤ x := hw (Set.mem_insert _ _)
    have hy : w ≤ y := hw (Set.mem_insert_of_mem _ rfl)
    let x' : (nerve (Set.Ici w)) _⦋0⦌ := nerveEquiv.symm ⟨x, hx⟩
    let y' : (nerve (Set.Ici w)) _⦋0⦌ := nerveEquiv.symm ⟨y, hy⟩
    let m : binaryProductShape.{u} ⟶ nerve (Set.Ici w) :=
      coprod.desc (SSet.const x') (SSet.const y')
    let j : nerve (Set.Ici w) ⟶ nerve P :=
      nerveMap (Monotone.functor (f := fun a : Set.Ici w ↦ a.1) fun _ _ h ↦ h)
    have hm : m ≫ j = simplicialJoinInr (Δ[0] : SSet.{u}) binaryProductShape ≫ E := by
      apply coprod.hom_ext
      · apply SSet.yonedaEquiv.injective
        apply nerveEquiv.injective
        rw [coprod.inl_desc_assoc, SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
        exact (hfoot false).symm
      · apply SSet.yonedaEquiv.injective
        apply nerveEquiv.injective
        rw [coprod.inr_desc_assoc, SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
        exact (hfoot true).symm
    rintro _ ⟨k, rfl⟩
    exact (show w ≤ posetNerveEval (m ≫ j) k from (nerveEquiv (m.app (op ⦋0⦌) k)).2).trans_eq
      (congrArg (fun q : binaryProductShape.{u} ⟶ nerve P ↦ posetNerveEval q k) hm)

end Lattice

/-- The subspaces of the plane. -/
abbrev Subspaces := Submodule ℚ (ℚ × ℚ)

/-- The three lines `x = 0`, `y = 0` and `x = y`. -/
abbrev lineA : Subspaces := LinearMap.ker (LinearMap.fst ℚ ℚ ℚ)

@[inherit_doc lineA]
abbrev lineB : Subspaces := LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)

@[inherit_doc lineA]
abbrev lineC : Subspaces := LinearMap.ker (LinearMap.fst ℚ ℚ ℚ - LinearMap.snd ℚ ℚ ℚ)

theorem inf_lineC (i : Bool) : (if i then lineB else lineA) ⊓ lineC = ⊥ := by
  rw [eq_bot_iff]
  rintro ⟨s, t⟩ ⟨h, h'⟩
  have h' : s - t = 0 := h'
  cases i
  · have h : s = 0 := h
    exact Prod.ext h (by change t = 0; linarith)
  · have h : t = 0 := h
    exact Prod.ext (by change s = 0; linarith) h

theorem lineA_sup_lineB : lineA ⊔ lineB = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨s, t⟩ -
  exact Submodule.mem_sup.2 ⟨(0, t), rfl, (s, 0), rfl, by simp⟩

/-- In the nerve of the lattice of subspaces of `ℚ²`, products do not preserve coproducts
separately in each variable, for any choice of products. -/
theorem not_binaryProductPreservesColimitsSeparately_subspaces
    {b : nerve Subspaces ⊗ nerve Subspaces ⟶
      (ihom (simplicialLeftCone binaryProductShape)).obj (nerve Subspaces)}
    (hb : IsBinaryProductFamily b) :
    ¬ BinaryProductPreservesColimitsSeparately TwoPoints.{0} b := by
  intro h
  let line (i : Bool) : Subspaces := if i then lineB else lineA
  let d : TwoPoints.{0} ⟶ nerve Subspaces := nerveMap (Discrete.functor fun i ↦ line i.down)
  obtain ⟨c, hcd, hc⟩ := hasSmallColimits_nerve_iff.2
    (fun s : Set Subspaces ↦ ⟨sSup s, isLUB_sSup s⟩) TwoPoints.{0} d
  have hd (i : Bool) : posetNerveEval d (nerveEquiv.symm ⟨⟨i⟩⟩) = line i := rfl
  -- The cone point is the whole plane.
  have htop : rightConeApex c = ⊤ := by
    have hl := (isColimitDiagram_nerve_iff c).1 hc
    rw [hcd] at hl
    rw [eq_top_iff, ← lineA_sup_lineB]
    exact sup_le (hl.1 ⟨_, hd false⟩) (hl.1 ⟨_, hd true⟩)
  have hprod (x : Subspaces) :
      nerveEquiv (prodObj b (nerveEquiv.symm x) (nerveEquiv.symm lineC)) = x ⊓ lineC :=
    (isGLB_prodObj hb x lineC).unique isGLB_pair
  have hc' := (isColimitDiagram_nerve_iff _).1 
    (h.1 (SSet.yonedaEquiv.symm (nerveEquiv.symm lineC)) c hc)
  have hv (v : (simplicialRightCone TwoPoints.{0}) _⦋0⦌) := (congrArg nerveEquiv
    (prodCone_app b c (nerveEquiv.symm lineC) v)).trans
      ((congrArg (fun x ↦ nerveEquiv (prodObj b x (nerveEquiv.symm lineC)))
        (nerveEquiv.symm_apply_apply _).symm).trans (hprod (nerveEquiv (c.app (op ⦋0⦌) v))))
  -- The products of the first two lines with the third are zero, so the cone point is zero.
  have hbot : lineC ≤ ⊥ := by
    have h₁ : _ ≤ (⊥ : Subspaces) := hc'.2 (by
      rintro _ ⟨k, rfl⟩
      refine le_of_eq ((hv _).trans ?_)
      have hk : nerveEquiv (c.app (op ⦋0⦌) ((simplicialRightConeDiagram.app _).app (op ⦋0⦌) k)) =
          line (nerveEquiv k).as.down :=
        congrArg (fun q : TwoPoints.{0} ⟶ nerve Subspaces ↦ nerveEquiv (q.app (op ⦋0⦌) k)) hcd
      exact (congrArg (· ⊓ lineC) hk).trans (inf_lineC _))
    have h₂ := (hv _).symm.trans_le h₁
    change rightConeApex c ⊓ lineC ≤ ⊥ at h₂
    rwa [htop, top_inf_eq] at h₂
  have h₁ : ((1 : ℚ), (1 : ℚ)) ∈ lineC := sub_self (1 : ℚ)
  exact one_ne_zero (congrArg Prod.fst ((Submodule.mem_bot ℚ).1 (hbot h₁)))

end

end UniversalColimitProductsExamples
