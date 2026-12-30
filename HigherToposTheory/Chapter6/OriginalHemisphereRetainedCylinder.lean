module

import all HigherToposTheory.Chapter6.OriginalHemisphereRetainedTransport
import all HigherToposTheory.Chapter6.OriginalHemisphereFirstEdgeCylinder
import all HigherToposTheory.Chapter6.OriginalHemisphereLastVertexTransport
import all HigherToposTheory.Chapter6.OriginalHemisphereSphereInterval
import all LeanFormalizations.Quasicategories.SimplicialSquareGluing
import HigherToposTheory.Chapter5.AdjunctionNaturalEquivalence
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms

/-!
# Retained first-edge cylinders for the original hemisphere transport

HTT Remark 6.5.1.5 (printed p. 660). The first-edge cylinders `U`, `W` of the
original comparison were chosen by a homotopy-coherent extension, so only
their ends were recorded. Here the extension is made along the backward edge
of the walking coherent isomorphism, and that edge restricts each cylinder to
the literal comparison square it extends. In particular the projection of `U`
along the backward edge is the replacement square `replacementSquareOf` read
from the specified Cartesian associated cylinder.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory quasicategory_fatOvercategory

set_option backward.isDefEq.respectTransparency false

section Swap

/-- The swap of the two objects of the walking coherent isomorphism. -/
def coherentIsoSwap : coherentIso.{u} ⟶ coherentIso.{u} :=
  nerveMap (Codiscrete.functorOfFun (fun b : ULift.{u} Bool ↦ ULift.up (!b.down)))

/-- The swap sends the backward edge to the forward edge. -/
theorem coherentIsoBackward_swap :
    coherentIsoBackward.{u} ≫ coherentIsoSwap = SSet.yonedaEquiv.symm coherentIso.hom.edge := by
  apply SSet.yonedaEquiv.injective
  simp only [SSet.yonedaEquiv_comp, coherentIsoBackward, Equiv.apply_symm_apply]
  exact CategoryTheory.Functor.ext (fun i ↦ by fin_cases i <;> rfl)
    (by intros; apply Subsingleton.elim)

/-- The backward edge ends at `x₀`. -/
theorem const_comp_coherentIsoBackward (K : SSet.{u}) :
    (SSet.const (stdSimplex.obj₀Equiv.symm 1) : K ⟶ (Δ[1] : SSet.{u})) ≫ coherentIsoBackward =
      SSet.const coherentIso.x₀ := by
  have h0 : stdSimplex.δ (0 : Fin 2) ≫ coherentIsoBackward.{u} = SSet.const coherentIso.x₀ :=
    (coherentIso.inv.δ_zero_yonedaEquiv_symm).trans (SSet.yonedaEquiv_symm_zero _)
  rw [stdSimplex.δ_zero_eq_const] at h0
  have h := congrArg (stdSimplex.isTerminalObj₀.from K ≫ ·) h0
  simp only [← Category.assoc, SSet.comp_const] at h
  exact h

/-- The backward edge starts at `x₁`. -/
theorem const_comp_coherentIsoBackward_zero (K : SSet.{u}) :
    (SSet.const (stdSimplex.obj₀Equiv.symm 0) : K ⟶ (Δ[1] : SSet.{u})) ≫ coherentIsoBackward =
      SSet.const coherentIso.x₁ := by
  have h1 : stdSimplex.δ (1 : Fin 2) ≫ coherentIsoBackward.{u} = SSet.const coherentIso.x₁ :=
    (coherentIso.inv.δ_one_yonedaEquiv_symm).trans (SSet.yonedaEquiv_symm_zero _)
  rw [stdSimplex.δ_one_eq_const] at h1
  have h := congrArg (stdSimplex.isTerminalObj₀.from K ≫ ·) h1
  simp only [← Category.assoc, SSet.comp_const] at h
  exact h

/-- A cylinder on the walking coherent isomorphism restricting to `D` along
the backward edge has the two ends of `D`, in reverse order. -/
theorem transportEnd_of_backward {K C : SSet.{u}} {D : K ⊗ (Δ[1] : SSet.{u}) ⟶ C}
    {H : K ⊗ coherentIso.{u} ⟶ C} (h : (K ◁ coherentIsoBackward) ≫ H = D) :
    transportEnd K coherentIso.x₀ ≫ H = SSet.ι₁ ≫ D ∧
      transportEnd K coherentIso.x₁ ≫ H = SSet.ι₀ ≫ D := by
  have e₀ : transportEnd K coherentIso.x₀ = SSet.ι₁ ≫ (K ◁ coherentIsoBackward) := by
    rw [SSet.ι₁, CartesianMonoidalCategory.lift_whiskerLeft, const_comp_coherentIsoBackward]
  have e₁ : transportEnd K coherentIso.x₁ = SSet.ι₀ ≫ (K ◁ coherentIsoBackward) := by
    rw [SSet.ι₀, CartesianMonoidalCategory.lift_whiskerLeft, const_comp_coherentIsoBackward_zero]
  rw [e₀, e₁, Category.assoc, Category.assoc, h]
  exact ⟨rfl, rfl⟩

end Swap

section Cylinder

open MonoidalClosed SimplicialSquareGluing

/-- A pointwise invertible cylinder extends over the walking coherent
isomorphism, with the given cylinder as its restriction along the backward
edge. -/
theorem exists_coherentCylinder_of_pointwise_retained
    {K C : SSet.{u}} [C.Quasicategory] (D : K ⊗ (Δ[1] : SSet.{u}) ⟶ C)
    (hD : ∀ a : K _⦋0⦌, IsIso (HomotopyCategory.homMk (Edge.mk'
      (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u})) ≫ D))))) :
    ∃ H : K ⊗ coherentIso.{u} ⟶ C, (K ◁ coherentIsoBackward) ≫ H = D := by
  let d := curry D
  let v := Edge.mk' (SSet.yonedaEquiv d)
  have hv : IsIso (HomotopyCategory.homMk v) := by
    apply (PointwiseIsomorphisms.isIso_homMk_iff v).2
    intro a
    let ev := PointwiseIsomorphisms.evaluation K C a
    have ha : d ≫ ev = lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u})) ≫ D := by
      rw [← uncurry_curry D]
      simp only [ev, PointwiseIsomorphisms.evaluation, uncurry_eq, ← Category.assoc]
      apply congrArg (· ≫ (ihom.ev K).app C)
      apply CartesianMonoidalCategory.hom_ext <;> simp [d, SSet.comp_const]
    apply isIso_homMk_of_edge_eq _ _ ?_ (hD a)
    change SSet.yonedaEquiv (lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u})) ≫ D) =
      ev.app _ (SSet.yonedaEquiv d)
    rw [← ha, SSet.yonedaEquiv_comp]
  obtain ⟨g, hg⟩ := (nonempty_invStruct_iff_exists_coherentIso_extension d).1
    ((isIso_homMk_iff_nonempty_invStruct v).1 hv)
  refine ⟨uncurry (coherentIsoSwap ≫ g), ?_⟩
  rw [← uncurry_natural_left, ← Category.assoc, coherentIsoBackward_swap, hg, uncurry_curry]

/-- The comparison cylinders of `exists_comparisonCylinders`, with their
restrictions along the backward edge equal to the two literal comparison
squares. -/
theorem exists_comparisonCylinders_retained
    {C : SSet.{u}} [C.Quasicategory] {a₁ b₁ c₁ a₀ b₀ c₀ : C _⦋0⦌}
    {u₁ : Edge a₁ b₁} {u₀ : Edge a₀ b₀} {e₁ : Edge b₁ c₁} {e₀ : Edge b₀ c₀}
    {j : Edge a₁ a₀} {l : Edge b₁ b₀} {r : Edge c₁ c₀}
    {d : Edge a₁ b₀} {k : Edge b₁ c₀}
    (A : Edge.CompStruct u₁ l d) (B : Edge.CompStruct j u₀ d)
    (F : Edge.CompStruct e₁ r k) (G : Edge.CompStruct l e₀ k)
    (hj : IsIso (HomotopyCategory.homMk j)) (hl : IsIso (HomotopyCategory.homMk l))
    (hr : IsIso (HomotopyCategory.homMk r)) :
    ∃ U W : (Δ[1] : SSet.{u}) ⊗ coherentIso.{u} ⟶ C,
      ((Δ[1] : SSet.{u}) ◁ coherentIsoBackward) ≫ U = compositionSquare A B ∧
      ((Δ[1] : SSet.{u}) ◁ coherentIsoBackward) ≫ W = compositionSquare F G ∧
      (stdSimplex.δ (0 : Fin 2) ▷ coherentIso.{u}) ≫ U =
        (stdSimplex.δ (1 : Fin 2) ▷ coherentIso.{u}) ≫ W ∧
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const coherentIso.x₀) ≫ U = SSet.yonedaEquiv.symm u₀.edge ∧
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const coherentIso.x₁) ≫ U = SSet.yonedaEquiv.symm u₁.edge ∧
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const coherentIso.x₀) ≫ W = SSet.yonedaEquiv.symm e₀.edge ∧
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const coherentIso.x₁) ≫ W = SSet.yonedaEquiv.symm e₁.edge := by
  let I := (Δ[1] : SSet.{u})
  let K := (Λ[2, 1] : SSet.{u})
  let U' := compositionSquare A B
  let W' := compositionSquare F G
  have uleft : leftCylinderEndpoint 0 I ≫ U' = edgeMap j := by
    dsimp only [U', compositionSquare]
    rw [vertical0_glue, stdSimplex.δ_comp_yonedaEquiv_symm, B.d₂]
  have uright : leftCylinderEndpoint 1 I ≫ U' = edgeMap l := by
    dsimp only [U', compositionSquare]
    rw [vertical1_glue, stdSimplex.δ_comp_yonedaEquiv_symm, A.d₀]
  have wleft : leftCylinderEndpoint 0 I ≫ W' = edgeMap l := by
    dsimp only [W', compositionSquare]
    rw [vertical0_glue, stdSimplex.δ_comp_yonedaEquiv_symm, G.d₂]
  have wright : leftCylinderEndpoint 1 I ≫ W' = edgeMap r := by
    dsimp only [W', compositionSquare]
    rw [vertical1_glue, stdSimplex.δ_comp_yonedaEquiv_symm, F.d₀]
  let Q := (tensorRight I).map_isPushout horn₂₁.isPushout.{u}
  let b : I ⟶ (Δ[0] : SSet.{u}) ⊗ I := lift (stdSimplex.isTerminalObj₀.from I) (𝟙 I)
  have b_inv : snd _ _ ≫ b = 𝟙 ((Δ[0] : SSet.{u}) ⊗ I) := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp [b]
  let : Epi b := epi_of_epi_fac b_inv
  have b₁ : b ≫ (stdSimplex.δ (0 : Fin 2) ▷ I) = leftCylinderEndpoint 1 I := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [b, leftCylinderEndpoint,
      stdSimplex.δ_zero_eq_const, SSet.comp_const]
  have b₀ : b ≫ (stdSimplex.δ (1 : Fin 2) ▷ I) = leftCylinderEndpoint 0 I := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [b, leftCylinderEndpoint,
      stdSimplex.δ_one_eq_const, SSet.comp_const]
  have hUW : (stdSimplex.δ (0 : Fin 2) ▷ I) ≫ U' =
      (stdSimplex.δ (1 : Fin 2) ▷ I) ≫ W' := by
    apply (cancel_epi b).1
    rw [← Category.assoc, ← Category.assoc, b₁, b₀, uright, wleft]
  let D : K ⊗ I ⟶ C := Q.desc U' W' hUW
  have hU : (horn₂₁.ι₀₁ ▷ I) ≫ D = U' := Q.inl_desc _ _ _
  have hW : (horn₂₁.ι₁₂ ▷ I) ≫ D = W' := Q.inr_desc _ _ _
  have vert (v : K _⦋0⦌) : IsIso (HomotopyCategory.homMk
      (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 I) ≫ D)))) := by
    obtain ⟨m, i, hm, rfl⟩ := hornVertex_cases v
    have hnat : lift (SSet.const (m.app _ (stdSimplex.obj₀Equiv.symm i))) (𝟙 I) =
        leftCylinderEndpoint i I ≫ (m ▷ I) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.const_comp]
    rw [hnat, Category.assoc]
    rcases hm with hm | hm
    · rw [hm, hU]
      fin_cases i
      · change IsIso (HomotopyCategory.homMk
          (Edge.mk' (SSet.yonedaEquiv (leftCylinderEndpoint 0 I ≫ U'))))
        rw [uleft, Equiv.apply_symm_apply]
        exact isIso_homMk_of_edge_eq j _ rfl hj
      · change IsIso (HomotopyCategory.homMk
          (Edge.mk' (SSet.yonedaEquiv (leftCylinderEndpoint 1 I ≫ U'))))
        rw [uright, Equiv.apply_symm_apply]
        exact isIso_homMk_of_edge_eq l _ rfl hl
    · rw [hm, hW]
      fin_cases i
      · change IsIso (HomotopyCategory.homMk
          (Edge.mk' (SSet.yonedaEquiv (leftCylinderEndpoint 0 I ≫ W'))))
        rw [wleft, Equiv.apply_symm_apply]
        exact isIso_homMk_of_edge_eq l _ rfl hl
      · change IsIso (HomotopyCategory.homMk
          (Edge.mk' (SSet.yonedaEquiv (leftCylinderEndpoint 1 I ≫ W'))))
        rw [wright, Equiv.apply_symm_apply]
        exact isIso_homMk_of_edge_eq r _ rfl hr
  obtain ⟨H, hH⟩ := exists_coherentCylinder_of_pointwise_retained D vert
  have hUb : (I ◁ coherentIsoBackward) ≫ (horn₂₁.ι₀₁ ▷ coherentIso.{u}) ≫ H = U' := by
    rw [← Category.assoc, whisker_exchange, Category.assoc, hH, hU]
  have hWb : (I ◁ coherentIsoBackward) ≫ (horn₂₁.ι₁₂ ▷ coherentIso.{u}) ≫ H = W' := by
    rw [← Category.assoc, whisker_exchange, Category.assoc, hH, hW]
  obtain ⟨hU₀, hU₁⟩ := transportEnd_of_backward hUb
  obtain ⟨hW₀, hW₁⟩ := transportEnd_of_backward hWb
  refine ⟨(horn₂₁.ι₀₁ ▷ coherentIso.{u}) ≫ H, (horn₂₁.ι₁₂ ▷ coherentIso.{u}) ≫ H,
    hUb, hWb, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, horn₂₁.isPushout.w]
  · refine hU₀.trans ?_
    dsimp only [U', compositionSquare]
    rw [horizontal1_glue, stdSimplex.δ_comp_yonedaEquiv_symm, B.d₀]
  · refine hU₁.trans ?_
    dsimp only [U', compositionSquare]
    rw [horizontal0_glue, stdSimplex.δ_comp_yonedaEquiv_symm, A.d₂]
  · refine hW₀.trans ?_
    dsimp only [W', compositionSquare]
    rw [horizontal1_glue, stdSimplex.δ_comp_yonedaEquiv_symm, G.d₀]
  · refine hW₁.trans ?_
    dsimp only [W', compositionSquare]
    rw [horizontal0_glue, stdSimplex.δ_comp_yonedaEquiv_symm, F.d₂]

/-- The composition triangle with a given simplex and faces. -/
def compStructOfFaces {C : SSet.{u}} {a b c : C _⦋0⦌}
    {f : Edge a b} {g : Edge b c} {h : Edge a c}
    (T : (Δ[2] : SSet.{u}) ⟶ C)
    (h₂ : stdSimplex.δ (2 : Fin 3) ≫ T = edgeMap f)
    (h₀ : stdSimplex.δ (0 : Fin 3) ≫ T = edgeMap g)
    (h₁ : stdSimplex.δ (1 : Fin 3) ≫ T = edgeMap h) :
    Edge.CompStruct f g h where
  simplex := SSet.yonedaEquiv T
  d₂ := by
    change C.δ (2 : Fin 3) (SSet.yonedaEquiv T) = f.edge
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₂, Equiv.apply_symm_apply]
  d₀ := by
    change C.δ (0 : Fin 3) (SSet.yonedaEquiv T) = g.edge
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₀, Equiv.apply_symm_apply]
  d₁ := by
    change C.δ (1 : Fin 3) (SSet.yonedaEquiv T) = h.edge
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.apply_symm_apply]

theorem yonedaEquiv_symm_compStructOfFaces {C : SSet.{u}} {a b c : C _⦋0⦌}
    {f : Edge a b} {g : Edge b c} {h : Edge a c}
    (T : (Δ[2] : SSet.{u}) ⟶ C)
    (h₂ : stdSimplex.δ (2 : Fin 3) ≫ T = edgeMap f)
    (h₀ : stdSimplex.δ (0 : Fin 3) ≫ T = edgeMap g)
    (h₁ : stdSimplex.δ (1 : Fin 3) ≫ T = edgeMap h) :
    SSet.yonedaEquiv.symm (compStructOfFaces T h₂ h₀ h₁).simplex = T :=
  Equiv.symm_apply_apply _ _

/-- `exists_firstEdgeComparisons_of_square` with the two lifted triangles
retained: the comparison square they form projects to the given square. -/
theorem exists_firstEdgeComparisons_of_square_retained {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (π : C ⟶ D) (hπ : rightFibrations π) {a₁ b₁ a₀ b₀ : C _⦋0⦌}
    (u₁ : Edge a₁ b₁) (u₀ : Edge a₀ b₀) (l : Edge b₁ b₀)
    (Q : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D)
    (hb : SSet.ι₀ ≫ Q = edgeMap u₁ ≫ π)
    (ht : SSet.ι₁ ≫ Q = edgeMap u₀ ≫ π)
    (hr : leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ Q = edgeMap l ≫ π)
    (hl : IsIso (HomotopyCategory.homMk (Edge.mk'
      (SSet.yonedaEquiv (leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ Q))))) :
    ∃ (j : Edge a₁ a₀) (d : Edge a₁ b₀) (A₁ : Edge.CompStruct u₁ l d) (A₀ : Edge.CompStruct j u₀ d),
      IsIso (HomotopyCategory.homMk j) ∧ compositionSquare A₁ A₀ ≫ π = Q := by
  let H := (horn 2 (1 : Fin 3)).ι
  let K := (horn 2 (2 : Fin 3)).ι
  have hH₂ : horn₂₁.ι₀₁ ≫ H = stdSimplex.δ (2 : Fin 3) := by simp [H]
  have hH₀ : horn₂₁.ι₁₂ ≫ H = stdSimplex.δ (0 : Fin 3) := by simp [H]
  have hK₁ : horn₂₂.ι₀₂ ≫ K = stdSimplex.δ (1 : Fin 3) := by simp [K]
  have hK₀ : horn₂₂.ι₁₂ ≫ K = stdSimplex.δ (0 : Fin 3) := by simp [K]
  let i := horn₂₁.isPushout.desc (edgeMap u₁) (edgeMap l) (by simp [edgeMap])
  let sq : CommSq i H π (triangle10 ≫ Q) := ⟨by
    apply horn₂₁.isPushout.hom_ext
    · rw [reassoc_of% hH₂, reassoc_of% δ₂_triangle10, hb, IsPushout.inl_desc_assoc]
    · rw [reassoc_of% hH₀, reassoc_of% δ₀_triangle10, hr, IsPushout.inr_desc_assoc]⟩
  let : sq.HasLift := (hπ _ (rightHornInclusions.intro 1 (by decide))).sq_hasLift sq
  let T := sq.lift
  have hT₂ : stdSimplex.δ (2 : Fin 3) ≫ T = edgeMap u₁ := by
    rw [← hH₂, Category.assoc, sq.fac_left, IsPushout.inl_desc]
  have hT₀ : stdSimplex.δ (0 : Fin 3) ≫ T = edgeMap l := by
    rw [← hH₀, Category.assoc, sq.fac_left, IsPushout.inr_desc]
  have dsrc : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ T =
      pointClass a₁ := by
    rw [reassoc_of% (show (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ _) ≫ stdSimplex.δ (1 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) from by
          simp only [CosimplicialObject.δ, ← CategoryTheory.Functor.map_comp]
          congr 1
          decide), hT₂, u₁.δ_one_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero]
  have dtgt : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ T =
      pointClass b₀ := by
    rw [reassoc_of% (show (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ _) ≫ stdSimplex.δ (1 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) from by
          simp only [CosimplicialObject.δ, ← CategoryTheory.Functor.map_comp]
          congr 1), hT₀, l.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  let d : Edge a₁ b₀ := ⟨SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ T), by
    change C.δ (1 : Fin 2) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ T)) = a₁
    rw [← stdSimplex.yonedaEquiv_δ_comp, dsrc, SSet.yonedaEquiv_const], by
    change C.δ (0 : Fin 2) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ T)) = b₀
    rw [← stdSimplex.yonedaEquiv_δ_comp, dtgt, SSet.yonedaEquiv_const]⟩
  have hd : edgeMap d = stdSimplex.δ (1 : Fin 3) ≫ T := Equiv.symm_apply_apply _ _
  let i' := horn₂₂.isPushout.desc (edgeMap d) (edgeMap u₀) (by simp [edgeMap])
  let sq' : CommSq i' K π (triangle01 ≫ Q) := ⟨by
    apply horn₂₂.isPushout.hom_ext
    · rw [reassoc_of% hK₁, reassoc_of% δ₁_triangle01, IsPushout.inl_desc_assoc, hd,
        Category.assoc, sq.fac_right, reassoc_of% δ₁_triangle10]
    · rw [reassoc_of% hK₀, reassoc_of% δ₀_triangle01, ht, IsPushout.inr_desc_assoc]⟩
  let : sq'.HasLift := (hπ _ (rightHornInclusions.intro 2 (by decide))).sq_hasLift sq'
  let T' := sq'.lift
  have hT'₁ : stdSimplex.δ (1 : Fin 3) ≫ T' = edgeMap d := by
    rw [← hK₁, Category.assoc, sq'.fac_left, IsPushout.inl_desc]
  have hT'₀ : stdSimplex.δ (0 : Fin 3) ≫ T' = edgeMap u₀ := by
    rw [← hK₀, Category.assoc, sq'.fac_left, IsPushout.inr_desc]
  have jsrc : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ T' =
      pointClass a₁ := by
    rw [reassoc_of% (show (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ _) ≫ stdSimplex.δ (2 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) from by
          simp only [CosimplicialObject.δ, ← CategoryTheory.Functor.map_comp]
          congr 1
          decide), hT'₁,
      d.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have jtgt : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ T' =
      pointClass a₀ := by
    rw [reassoc_of% (show (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ _) ≫ stdSimplex.δ (2 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) from by
          simp only [CosimplicialObject.δ, ← CategoryTheory.Functor.map_comp]
          congr 1
          decide), hT'₀, u₀.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  let j : Edge a₁ a₀ := ⟨SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ T'), by
    change C.δ (1 : Fin 2) (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ T')) = a₁
    rw [← stdSimplex.yonedaEquiv_δ_comp, jsrc, SSet.yonedaEquiv_const], by
    change C.δ (0 : Fin 2) (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ T')) = a₀
    rw [← stdSimplex.yonedaEquiv_δ_comp, jtgt, SSet.yonedaEquiv_const]⟩
  have hj : edgeMap j = stdSimplex.δ (2 : Fin 3) ≫ T' := Equiv.symm_apply_apply _ _
  have hjπ : (j.map π).edge = SSet.yonedaEquiv (leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ Q) := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    change edgeMap (j.map π) = _
    have hmap : edgeMap (j.map π) = edgeMap j ≫ π := by
      change SSet.yonedaEquiv.symm (π.app _ j.edge) = _
      exact (SSet.yonedaEquiv_symm_comp j.edge π).symm
    rw [hmap, hj, Category.assoc, sq'.fac_right, reassoc_of% δ₂_triangle01]
  have hjIso : IsIso (HomotopyCategory.homMk j) := by
    let w := Edge.mk' (SSet.yonedaEquiv (leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ Q))
    have hw : Nonempty (j.map π).InvStruct := by
      obtain ⟨v⟩ := (isIso_homMk_iff_nonempty_invStruct w).1 hl
      exact ⟨v.ofEq hjπ.symm⟩
    exact (isIso_homMk_iff_nonempty_invStruct _).2 (rightFibrations_reflect_edgeInvStruct hπ j hw)
  refine ⟨j, d, compStructOfFaces T hT₂ hT₀ hd.symm, compStructOfFaces T' hj.symm hT'₀ hT'₁,
    hjIso, ?_⟩
  dsimp only [compositionSquare]
  apply SimplicialSquareGluing.isPushout.hom_ext
  · rw [triangle10_glue_assoc, yonedaEquiv_symm_compStructOfFaces, sq.fac_right]
  · rw [triangle01_glue_assoc, yonedaEquiv_symm_compStructOfFaces, sq'.fac_right]

end Cylinder

section EvaluatedCone

/-- The two retained cylinders agree on the prescribed last vertex of the
sphere, including the whole cone leg to that vertex. -/
theorem retainedSphereCylinder_lastVertex {C : SSet.{u}} (i : ℕ)
    (V : fatJoin (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ⊗ coherentIso.{u} ⟶ C)
    (H : fatJoin (Δ[0] : SSet.{u}) (Lower i ⊗ (Δ[1] : SSet.{u})) ⊗ coherentIso.{u} ⟶ C)
    (G : fatJoin (Δ[0] : SSet.{u}) (Sphere i) ⊗ coherentIso.{u} ⟶ C)
    (Hj : (fatJoin.map (𝟙 _) (lowerLastEdge i) ▷ coherentIso.{u}) ≫ H = V)
    (Gj : (fatJoin.map (𝟙 _) (lowerSphere i) ▷ coherentIso.{u}) ≫ G =
      (fatJoin.map (𝟙 _) (SSet.ι₁ : Lower i ⟶ Lower i ⊗ (Δ[1] : SSet.{u})) ▷ coherentIso.{u}) ≫ H) :
    (fatJoin.map (𝟙 _) (sphereLast i) ▷ coherentIso.{u}) ≫ G =
      (fatJoin.map (𝟙 _) (stdSimplex.δ (0 : Fin 2)) ▷ coherentIso.{u}) ≫ V := by
  have hl : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ lowerLastEdge i =
      lowerPoint i ≫ SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [lowerLastEdge, edgeParameter, Category.assoc, whiskerRight_fst, lift_fst_assoc,
        SSet.ι₁_fst, Category.comp_id]
      have ht : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
          stdSimplex.isTerminalObj₀.from Δ[1] = 𝟙 Δ[0] :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [← Category.assoc, ht, Category.id_comp]
    · simp only [lowerLastEdge, edgeParameter, Category.assoc, whiskerRight_snd, lift_snd,
        Category.comp_id, SSet.ι₁_snd, SSet.comp_const]
      exact stdSimplex.δ_zero_eq_const
  have hmap {A B D : SSet.{u}} (a : A ⟶ B) (b : B ⟶ D) :
      fatJoin.map (𝟙 (Δ[0] : SSet.{u})) (a ≫ b) =
        fatJoin.map (𝟙 _) a ≫ fatJoin.map (𝟙 _) b := by
    simpa only [Category.id_comp] using fatJoin.map_comp (𝟙 (Δ[0] : SSet.{u})) a (𝟙 _) b
  rw [← lowerLast_sphere, ← Hj, hmap, comp_whiskerRight_assoc, Gj,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← hmap, ← hmap, hl]

end EvaluatedCone

section AmbientChart

open BifibrantSliceMappingComparison MonoidalClosed SimplicialSquareGluing

set_option quotPrecheck false
set_option hygiene false

open BifibrantSliceNerve KanAmbientComparison KanSliceBaseChange SplitUniverseQuillen

local instance (priority := 2000) : EnrichedOrdinaryCategory (SSet.{u}) (SSet.{u}) :=
  MonoidalClosed.enrichedOrdinaryCategorySelf _

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

attribute [local instance] liftedModelCategory

local notation "E[" f "]" => SSet.yonedaEquiv.symm (Edge.edge f)

set_option maxHeartbeats 1800000 in
/-- `CommonKanTriangle.exists_originalHemisphereFirstEdgeCylinder`, run with a
specified Cartesian associated cylinder `Hc`. Along the backward edge the
projection of `U` is the replacement square read from `Hc` at the strict
hemisphere source, and the last-vertex side of `W` is the slice edge of
`R.right`. -/
theorem CommonKanTriangle.exists_originalHemisphereFirstEdgeCylinder_retained
    {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (R : CommonKanTriangle f g h) (σ : Edge.CompStruct f g h) (i : ℕ)
    (F : simplicialOvercategory (edgeEndpointPoint (edgeMap R.jX) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (edgeMap R.jX) 0))
    (Hc : (slicePullbackCorrespondence (edgeMap R.jX)).Cylinder
      (F ≫ (slicePullbackCorrespondence (edgeMap R.jX)).sourceInclusion)
      (slicePullbackCorrespondence (edgeMap R.jX)).targetInclusion)
    (hHc : ∀ c, IsCartesianEdge (slicePullbackCorrespondence (edgeMap R.jX)).projection
      (IntervalCorrespondence.intervalEdge c ≫ Hc.hom))
    (J' : nerve (modelObject R.X) ⟶ boundarySlice (triangleEdgeInSlice σ))
    (hJ' : J' ≫ triangleBoundaryProjection σ = ambientSliceChart R.X ≫ typedSlicePullback R.jX F) :
    let : Fibration (modelMap R.p) := R.pFibration
    let : Fibration (modelMap R.q) := R.qFibration
    let p := modelMap R.p
    let q := modelMap R.q
    let CZ := ambientSliceChart R.Z ≫ eqToHom (congrArg (pointSlice spaces.{u}) R.target)
    let e₀ := chartArrow CZ (strictSliceNerveEdge (boundaryChartMap p q))
    let a := strictChartVertex J' (strictHemisphereSource p q i)
    ∀ (a₀ : (boundarySlice e₀) _⦋0⦌), strictHemisphereLastPoint p q i CZ a₀ →
      let t₀ := nativeLastTriangle e₀ a₀
      let t₁ := nativeLastTriangle (triangleEdgeInSlice σ) a
      ∃ U W : (Δ[1] : SSet.{u+1}) ⊗ coherentIso.{u+1} ⟶ pointSlice spaces.{u} z,
        ((Δ[1] : SSet.{u+1}) ◁ coherentIsoBackward) ≫ U ≫
            simplicialOvercategoryProjection (pointClass z) =
          replacementSquareOf R.jX Hc
            (pointClass (sliceVertex (strictHemisphereSource p q i)) ≫ ambientSliceChart R.X) ∧
        leftCylinderEndpoint 1 (Δ[1] : SSet.{u+1}) ≫ ((Δ[1] : SSet.{u+1}) ◁ coherentIsoBackward) ≫ W =
          E[triangleEdgeInSlice R.right] ∧
        (stdSimplex.δ (0 : Fin 2) ▷ coherentIso.{u+1}) ≫ U =
          (stdSimplex.δ (1 : Fin 2) ▷ coherentIso.{u+1}) ≫ W ∧
        transportEnd _ coherentIso.x₀ ≫ U = stdSimplex.δ (2 : Fin 3) ≫ t₀ ∧
        transportEnd _ coherentIso.x₁ ≫ U = stdSimplex.δ (2 : Fin 3) ≫ t₁ ∧
        transportEnd _ coherentIso.x₀ ≫ W = stdSimplex.δ (0 : Fin 3) ≫ t₀ ∧
        transportEnd _ coherentIso.x₁ ≫ W = stdSimplex.δ (0 : Fin 3) ≫ t₁ := by
  intro hp hq p q CZ e₀ a a₀ ha t₀ t₁
  let : Fibration (modelMap R.p) := R.pFibration
  let : Fibration (modelMap R.q) := R.qFibration
  let e := triangleEdgeInSlice σ
  let A := strictHemisphereSource p q i
  obtain ⟨s, _, c, hs, ⟨H₁⟩, ⟨H₀⟩⟩ := R.exists_chartSliceComparisons σ
  have hT₀ : stdSimplex.δ (0 : Fin 3) ≫ t₀ = edgeMap (triangleEdgeInSlice s) :=
    (fatBoundaryBaseMap_identity_triangle e₀ a₀).1.trans hs.symm
  have hT₁ : stdSimplex.δ (0 : Fin 3) ≫ t₁ = edgeMap e :=
    (fatBoundaryBaseMap_identity_triangle e a).1
  let u₀ := firstTriangleEdge t₀ (triangleEdgeInSlice s) hT₀
  let u₁ := firstTriangleEdge t₁ e hT₁
  let π := simplicialOvercategoryProjection (pointClass z)
  let l := triangleEdgeInSlice c
  let m := R.p ≫ R.q
  let : Fibration (modelMap m) := by
    have hm : modelMap m = p ≫ q := by simp only [m, p, q, modelMap, Functor.map_comp]
    rw [hm]
    exact (fibration_iff _).2 ((fibrations SSet.{u}).comp_mem _ _
      ((fibration_iff _).1 R.pFibration) ((fibration_iff _).1 R.qFibration))
  obtain ⟨k, hk, _⟩ := exists_ambientSliceChart_overEdge m
  let b := pointClass (sliceVertex A) ≫ k ≫ overEdgeToSource (edgeMap (ambientEdge m)) ≫
    eqToHom (congrArg simplicialOvercategory (endpoint_zero (ambientEdge m)))
  have hbchart : b = pointClass (sliceVertex A) ≫ ambientSliceChart R.X :=
    congrArg (pointClass (sliceVertex A) ≫ ·) hk
  have hpoint : pointClass a = pointClass (sliceVertex A) ≫ J' :=
    (SSet.const_comp (sliceVertex A) J').symm
  have hb : pointClass a ≫ triangleBoundaryProjection σ = b ≫ typedSlicePullback R.jX F := calc
    _ = pointClass (sliceVertex A) ≫ J' ≫ triangleBoundaryProjection σ :=
      (congrArg (· ≫ triangleBoundaryProjection σ) hpoint).trans (Category.assoc _ _ _)
    _ = pointClass (sliceVertex A) ≫ ambientSliceChart R.X ≫ typedSlicePullback R.jX F :=
      congrArg (pointClass (sliceVertex A) ≫ ·) hJ'
    _ = _ := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ typedSlicePullback R.jX F) hbchart.symm)
  have hu₁ : edgeMap u₁ ≫ π = pointLeg (b ≫ typedSlicePullback R.jX F) := calc
    _ = (stdSimplex.δ (2 : Fin 3) ≫ t₁) ≫ π :=
      congrArg (· ≫ π) (Equiv.symm_apply_apply _ _)
    _ = pointLeg (pointClass a ≫ triangleBoundaryProjection σ) :=
      nativeLastTriangle_projected_first σ a
    _ = _ := congrArg pointLeg hb
  have hu₀ : edgeMap u₀ ≫ π = pointLeg b := by
    have hv {z' : spaces.{u} _⦋0⦌} (hz : ambientVertex R.Z = z') :
        (strictSliceNerveEdge (universalLast p q i)).val ≫
          (ambientSliceChart R.Z ≫ eqToHom (congrArg (pointSlice spaces.{u}) hz)) ≫
            simplicialOvercategoryProjection (pointClass z') = pointLeg b := by
      subst z'
      have hid : ambientSliceChart R.Z ≫ 𝟙 _ = ambientSliceChart R.Z := Category.comp_id _
      rw [show eqToHom (congrArg (pointSlice spaces.{u}) (rfl : ambientVertex R.Z = ambientVertex R.Z)) =
        𝟙 _ from rfl, hid, hbchart]
      exact universalLast_chart_projection R.p R.q i
    have hfirst : stdSimplex.δ (2 : Fin 3) ≫ t₀ =
        (strictSliceNerveEdge (universalLast p q i)).val ≫ CZ :=
      @strictHemisphereIdentity_firstEdge (modelObject R.X) (modelObject R.Y) (modelObject R.Z)
        p q hp hq i (pointSlice spaces.{u} z) CZ a₀ ha

    calc
      _ = (stdSimplex.δ (2 : Fin 3) ≫ t₀) ≫ π :=
        congrArg (· ≫ π) (Equiv.symm_apply_apply _ _)
      _ = ((strictSliceNerveEdge (universalLast p q i)).val ≫ CZ) ≫ π :=
        congrArg (fun k : (Δ[1] : SSet.{u+1}) ⟶ pointSlice spaces.{u} z ↦ k ≫ π) hfirst
      _ = _ := (Category.assoc _ _ _).trans (hv R.target)
  have hl : edgeMap l ≫ π = edgeMap R.jX := by
    rw [SSet.yonedaEquiv_symm_comp]
    exact triangleEdgeInSlice_projection c
  let Q := replacementSquareOf R.jX Hc b
  obtain ⟨hQ₀, hQ₁, hQr, hQl⟩ := replacementSquareOf_spec
    spaces_arrowTarget_isCartesianFibration R.jX R.jXEquivalence Hc hHc b
  obtain ⟨j, d, A₁, A₀, hj, hπQ⟩ := exists_firstEdgeComparisons_of_square_retained π
    ((isRightFibration_iff_rightFibrations π).1 (isRightFibration_simplicialOvercategoryProjection _))
    u₁ u₀ l Q (hQ₀.trans hu₁.symm) (hQ₁.trans hu₀.symm) (hQr.trans hl.symm) hQl
  obtain ⟨U, W, hUb, hWb, hUW, hU₀, hU₁, hW₀, hW₁⟩ := exists_comparisonCylinders_retained A₁ A₀ H₁ H₀ hj
    (sliceTriangleSide_isIso c R.jXEquivalence) (sliceTriangleSide_isIso R.right R.jYEquivalence)
  refine ⟨U, W, ?_, ?_, hUW, hU₀.trans (Equiv.symm_apply_apply _ _),
    hU₁.trans (Equiv.symm_apply_apply _ _), hW₀.trans hT₀.symm, hW₁.trans hT₁.symm⟩

  · rw [← Category.assoc, hUb, hπQ]
    exact congrArg (replacementSquareOf R.jX Hc) hbchart
  · rw [hWb]
    dsimp only [compositionSquare]
    rw [vertical1_glue, stdSimplex.δ_comp_yonedaEquiv_symm, H₁.d₀]

set_option maxHeartbeats 1700000 in
/-- `CommonKanTriangle.exists_originalHemisphereFatTransport_retained`, run with
a specified Cartesian associated cylinder `Hc`. The first-edge cylinder `U`
restricts along the backward edge to a square projecting to the replacement
square read from `Hc`, and the last-vertex side of `W` along the backward
edge is the slice edge of `R.right`. -/
theorem CommonKanTriangle.exists_originalHemisphereFatTransport_retainedCylinder
    {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (R : CommonKanTriangle f g h) (σ : Edge.CompStruct f g h) (i : ℕ)
    (F : simplicialOvercategory (edgeEndpointPoint (edgeMap R.jX) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (edgeMap R.jX) 0))
    (Hc : (slicePullbackCorrespondence (edgeMap R.jX)).Cylinder
      (F ≫ (slicePullbackCorrespondence (edgeMap R.jX)).sourceInclusion)
      (slicePullbackCorrespondence (edgeMap R.jX)).targetInclusion)
    (hHc : ∀ c, IsCartesianEdge (slicePullbackCorrespondence (edgeMap R.jX)).projection
      (IntervalCorrespondence.intervalEdge c ≫ Hc.hom))
    (J' : nerve (modelObject R.X) ⟶ boundarySlice (triangleEdgeInSlice σ))
    (hJ' : J' ≫ triangleBoundaryProjection σ = ambientSliceChart R.X ≫ typedSlicePullback R.jX F) :
    let : Fibration (modelMap R.p) := R.pFibration
    let : Fibration (modelMap R.q) := R.qFibration
    let p := modelMap R.p
    let q := modelMap R.q
    let CZ := ambientSliceChart R.Z ≫ eqToHom (congrArg (pointSlice spaces.{u}) R.target)
    let e₀ := chartArrow CZ (strictSliceNerveEdge (boundaryChartMap p q))
    let e := triangleEdgeInSlice σ
    let a := strictChartVertex J' (strictHemisphereSource p q i)
    ∀ (s₀ : (Δ[0] : SSet.{u+1}) ⟶ fatHemisphereSource e₀ i) (a₀ : (boundarySlice e₀) _⦋0⦌),
      s₀ ≫ fatHemisphereSourceEvaluation e₀ i = pointClass a₀ ≫ fatBoundaryBaseMap e₀ →
      strictHemisphereLastPoint p q i CZ a₀ →
      ∃ (U W : (Δ[1] : SSet.{u+1}) ⊗ coherentIso.{u+1} ⟶ pointSlice spaces.{u} z)
        (V : fatJoin (Δ[0] : SSet.{u+1}) (Δ[1] : SSet.{u+1}) ⊗ coherentIso.{u+1} ⟶
          pointSlice spaces.{u} z)
        (H : fatJoin (Δ[0] : SSet.{u+1}) (Lower.{u+1} i ⊗ (Δ[1] : SSet.{u+1})) ⊗ coherentIso.{u+1} ⟶
          pointSlice spaces.{u} z)
        (G : fatJoin (Δ[0] : SSet.{u+1}) (Sphere.{u+1} i) ⊗ coherentIso.{u+1} ⟶ pointSlice spaces.{u} z)
        (s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e i),
        ((Δ[1] : SSet.{u+1}) ◁ coherentIsoBackward) ≫ U ≫
            simplicialOvercategoryProjection (pointClass z) =
          replacementSquareOf R.jX Hc
            (pointClass (sliceVertex (strictHemisphereSource p q i)) ≫ ambientSliceChart R.X) ∧
        leftCylinderEndpoint 1 (Δ[1] : SSet.{u+1}) ≫ ((Δ[1] : SSet.{u+1}) ◁ coherentIsoBackward) ≫ W =
          SSet.yonedaEquiv.symm (triangleEdgeInSlice R.right).edge ∧
        (stdSimplex.δ (0 : Fin 2) ▷ coherentIso.{u+1}) ≫ U =
          (stdSimplex.δ (1 : Fin 2) ▷ coherentIso.{u+1}) ≫ W ∧
        transportEnd _ coherentIso.x₀ ≫ U = stdSimplex.δ (2 : Fin 3) ≫ nativeLastTriangle e₀ a₀ ∧
        transportEnd _ coherentIso.x₁ ≫ U = stdSimplex.δ (2 : Fin 3) ≫ nativeLastTriangle e a ∧
        transportEnd _ coherentIso.x₀ ≫ W = stdSimplex.δ (0 : Fin 3) ≫ nativeLastTriangle e₀ a₀ ∧
        transportEnd _ coherentIso.x₁ ≫ W = stdSimplex.δ (0 : Fin 3) ≫ nativeLastTriangle e a ∧
        (fatJoinInr _ _ ▷ coherentIso.{u+1}) ≫ V = W ∧
        transportEnd _ coherentIso.x₀ ≫ V =
          (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e₀.edge) _
            (s₀ ≫ fatHemisphereSourceEvaluation e₀ i)).val ∧
        transportEnd _ coherentIso.x₁ ≫ V =
          (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e.edge) _
            (pointClass a ≫ fatBoundaryBaseMap e)).val ∧
        transportEnd _ coherentIso.x₀ ≫ H =
          (fatOvercategoryHomEquiv (cylinderDiagram e₀ (Lower i)) _ (s₀ ≫ fatSourceLower e₀ i)).val ∧
        transportEnd _ coherentIso.x₀ ≫ G =
          (fatOvercategoryHomEquiv (SSet.const _ : Sphere.{u+1} i ⟶ _) _ (s₀ ≫ fatSourceSphere e₀ i)).val ∧
        (fatJoin.map (𝟙 _) (lowerLastEdge i) ▷ coherentIso.{u+1}) ≫ H = V ∧
        (fatJoin.map (𝟙 _) (lowerSphere i) ▷ coherentIso.{u+1}) ≫ G =
          (fatJoin.map (𝟙 _) (SSet.ι₁ : Lower i ⟶ Lower i ⊗ (Δ[1] : SSet.{u+1})) ▷ coherentIso.{u+1}) ≫ H ∧
        (fatJoinInr _ _ ▷ coherentIso.{u+1}) ≫ H = (snd (Lower i) _ ▷ coherentIso.{u+1}) ≫ W ∧
        (fatJoinInr _ (Sphere i) ▷ coherentIso.{u+1}) ≫ G =
          ((SSet.stdSimplex.isTerminalObj₀.from (Sphere.{u+1} i) ≫ stdSimplex.δ (0 : Fin 2)) ▷
            coherentIso.{u+1}) ≫ W ∧
        let lower := s.left ≫ fatSourceUnbased e i ≫ fatSourceLower e i
        let sphere := s.left ≫ fatSourceUnbased e i ≫ fatSourceSphere e i
        (fatOvercategoryHomEquiv (cylinderDiagram e (Lower i)) _ lower).val =
          transportEnd _ coherentIso.x₁ ≫ H ∧
        (fatOvercategoryHomEquiv (SSet.const (overcategoryVertex g) : Sphere i ⟶ _) _ sphere).val =
          transportEnd _ coherentIso.x₁ ≫ G ∧
        lower ≫ fatCylinderEvaluation e (SSet.const (boundaryLastVertex i) ≫ equatorLower i) =
          pointClass a ≫ fatBoundaryBaseMap e ∧
        (s ≫ fatHemisphereRestrictionInSlice e i).left ≫ fatTargetUnbased e i ≫ fatTargetEquator e i =
          lower ≫ fatCylinderRestrict e (equatorLower i) ∧
        (s ≫ fatHemisphereRestrictionInSlice e i).left ≫ fatTargetUnbased e i ≫ fatTargetUpper e i =
          sphere ≫ sphereUp (y := overcategoryVertex g) i := by
  dsimp only
  intro s₀ a₀ heval ha₀
  let : Fibration (modelMap R.p) := R.pFibration
  let : Fibration (modelMap R.q) := R.qFibration
  let p := modelMap R.p
  let q := modelMap R.q
  let CZ := ambientSliceChart R.Z ≫ eqToHom (congrArg (pointSlice spaces.{u}) R.target)
  let e₀ := chartArrow CZ (strictSliceNerveEdge (boundaryChartMap p q))
  let e := triangleEdgeInSlice σ
  let a := strictChartVertex J' (strictHemisphereSource p q i)
  obtain ⟨U, W, hUπ, hWr, hUW, hU₀, hU₁, hW₀, hW₁⟩ :=
    R.exists_originalHemisphereFirstEdgeCylinder_retained σ i F Hc hHc J' hJ' a₀ ha₀
  obtain ⟨V, hL, hL₀, hL₁⟩ := exists_fatLastVertexTransport U W hUW
    (nativeLastTriangle e₀ a₀) (nativeLastTriangle e a) hU₀ hU₁ hW₀ hW₁
  have h₀ := fatBoundaryBaseMap_identity_triangle e₀ a₀
  have h₁ := fatBoundaryBaseMap_identity_triangle e a
  have hV₀ : transportEnd _ coherentIso.x₀ ≫ V =
      (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e₀.edge) _
        (s₀ ≫ fatHemisphereSourceEvaluation e₀ i)).val :=
    hL₀.trans (h₀.2.trans (by rw [heval]))
  have hV₁ : transportEnd _ coherentIso.x₁ ≫ V =
      (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e.edge) _
        (pointClass a ≫ fatBoundaryBaseMap e)).val :=
    hL₁.trans h₁.2
  obtain ⟨H, G, s, H₀, G₀, Hj, Gj, Hb, Gb, hrest⟩ :=
    exists_fatHemisphereTransport_atIdentity_retained e₀ e i s₀ a W
      (hW₀.trans h₀.1) (hW₁.trans h₁.1) V hL hV₀ hV₁
  refine ⟨U, W, V, H, G, s, hUπ, hWr, hUW, hU₀, hU₁, hW₀, hW₁, hL, hV₀, hV₁, H₀, ?_, Hj, Gj, Hb, Gb, ?_⟩
  · exact G₀
  · exact hrest

set_option maxHeartbeats 2300000 in
/-- With the strict identity probe as input, the sphere cylinder starts
at the cotensor cone precomposed by the strict product projection. On the
last vertex it is the long side of the *same* moving triangle whose first
edge projects backwards to the specified Cartesian replacement square. -/
theorem CommonKanTriangle.exists_originalHemisphereEvaluatedCylinder
    {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (R : CommonKanTriangle f g h) (σ : Edge.CompStruct f g h) (i : ℕ)
    (F : simplicialOvercategory (edgeEndpointPoint (edgeMap R.jX) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (edgeMap R.jX) 0))
    (Hc : (slicePullbackCorrespondence (edgeMap R.jX)).Cylinder
      (F ≫ (slicePullbackCorrespondence (edgeMap R.jX)).sourceInclusion)
      (slicePullbackCorrespondence (edgeMap R.jX)).targetInclusion)
    (hHc : ∀ c, IsCartesianEdge (slicePullbackCorrespondence (edgeMap R.jX)).projection
      (IntervalCorrespondence.intervalEdge c ≫ Hc.hom))
    (J' : nerve (modelObject R.X) ⟶ boundarySlice (triangleEdgeInSlice σ))
    (hJ' : J' ≫ triangleBoundaryProjection σ = ambientSliceChart R.X ≫ typedSlicePullback R.jX F) :
    let : Fibration (modelMap R.p) := R.pFibration
    let : Fibration (modelMap R.q) := R.qFibration
    let p := modelMap R.p
    let q := modelMap R.q
    let CZ := ambientSliceChart R.Z ≫ eqToHom (congrArg (pointSlice spaces.{u}) R.target)
    let e₀ := chartArrow CZ (strictSliceNerveEdge (boundaryChartMap p q))
    let e := triangleEdgeInSlice σ
    let a := strictChartVertex J' (strictHemisphereSource p q i)
    let : Fibration (p ≫ q) := (fibration_iff _).2 ((fibrations SSet.{u}).comp_mem _ _
      ((fibration_iff _).1 R.pFibration) ((fibration_iff _).1 R.qFibration))
    let A := (kanPostcompose (p ≫ q)).obj (strictHemisphereSource p q i)
    let m := fst A.val.left (Δ[0] : SSet.{u})
    let hm : m ≫ strictSphereBase p q i = fst _ _ ≫ A.val.hom := rfl
    let family := (β_ (Δ[0] : SSet.{u}) (Sphere i)).hom ≫
      uncurry (strictSphereApexProbe p q A i m hm ≫
        (relativeCotensorMappingIso q (Sphere i) A.val).hom)
    let cone := coherentFamilyCone (A := A) (C := midBoundaryObj q) CZ
      ((pointRelabel ▷ Sphere.{u+1} i) ≫ liftEnrichedFamily (equatorUniverseIso (i + 1)) family)
    ∃ (a₀ : (boundarySlice e₀) _⦋0⦌)
      (U W : (Δ[1] : SSet.{u+1}) ⊗ coherentIso.{u+1} ⟶ pointSlice spaces.{u} z)
      (T : (Δ[2] : SSet.{u+1}) ⊗ coherentIso.{u+1} ⟶ pointSlice spaces.{u} z)
      (G : fatJoin (Δ[0] : SSet.{u+1}) (Sphere i) ⊗ coherentIso.{u+1} ⟶ pointSlice spaces.{u} z)
      (s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e i),
      strictHemisphereLastPoint p q i CZ a₀ ∧
      ((Δ[1] : SSet.{u+1}) ◁ coherentIsoBackward) ≫ U ≫
          simplicialOvercategoryProjection (pointClass z) =
        replacementSquareOf R.jX Hc
          (pointClass (sliceVertex (strictHemisphereSource p q i)) ≫ ambientSliceChart R.X) ∧
      leftCylinderEndpoint 1 (Δ[1] : SSet.{u+1}) ≫ ((Δ[1] : SSet.{u+1}) ◁ coherentIsoBackward) ≫ W =
        SSet.yonedaEquiv.symm (triangleEdgeInSlice R.right).edge ∧
      transportEnd _ coherentIso.x₀ ≫ T = nativeLastTriangle e₀ a₀ ∧
      transportEnd _ coherentIso.x₁ ≫ T = nativeLastTriangle e a ∧
      (stdSimplex.δ (2 : Fin 3) ▷ coherentIso.{u+1}) ≫ T = U ∧
      (stdSimplex.δ (0 : Fin 3) ▷ coherentIso.{u+1}) ≫ T = W ∧
      (fatJoin.map (𝟙 _) (sphereLast i) ▷ coherentIso.{u+1}) ≫ G =
        (fatJoin.map (𝟙 _) (stdSimplex.δ (0 : Fin 2)) ▷ coherentIso.{u+1}) ≫
          (fatLastTriangle ▷ coherentIso.{u+1}) ≫ T ∧
      (fatJoinInr _ (Sphere i) ▷ coherentIso.{u+1}) ≫ G =
        ((SSet.stdSimplex.isTerminalObj₀.from (Sphere.{u+1} i) ≫ stdSimplex.δ (0 : Fin 2)) ▷
          coherentIso.{u+1}) ≫ W ∧
      transportEnd _ coherentIso.x₀ ≫ G = cone ∧
      transportEnd _ coherentIso.x₁ ≫ G =
        (fatOvercategoryHomEquiv (SSet.const (overcategoryVertex g) : Sphere i ⟶ _) _
          (sphereCoordinate e i a s)).val ∧
      let lower := s.left ≫ fatSourceUnbased e i ≫ fatSourceLower e i
      lower ≫ fatCylinderEvaluation e (SSet.const (boundaryLastVertex i) ≫ equatorLower i) =
        pointClass a ≫ fatBoundaryBaseMap e ∧
      (s ≫ fatHemisphereRestrictionInSlice e i).left ≫ fatTargetUnbased e i ≫ fatTargetEquator e i =
        lower ≫ fatCylinderRestrict e (equatorLower i) ∧
      (s ≫ fatHemisphereRestrictionInSlice e i).left ≫ fatTargetUnbased e i ≫ fatTargetUpper e i =
        sphereCoordinate e i a s ≫ sphereUp (y := overcategoryVertex g) i := by
  intro hp hq p q CZ e₀ e a hpq A m hm family cone
  obtain ⟨w, s₀, a₀, hs₀, heval, hprism⟩ := exists_strictHemisphereIdentityFatSource p q CZ i
  have ha₀ : strictHemisphereLastPoint p q i CZ a₀ := by
    unfold strictHemisphereLastPoint
    dsimp only
    rw [← heval]
    exact hprism
  obtain ⟨U, W, hUπ, hWr, hUW, hU₀, hU₁, hW₀, hW₁⟩ :=
    R.exists_originalHemisphereFirstEdgeCylinder_retained σ i F Hc hHc J' hJ' a₀ ha₀
  obtain ⟨T, ht₀, ht₁, htU, htW⟩ := exists_lastVertexTriangleTransport U W hUW
    (nativeLastTriangle e₀ a₀) (nativeLastTriangle e a) hU₀ hU₁ hW₀ hW₁
  let V := (fatLastTriangle ▷ coherentIso.{u+1}) ≫ T
  have hV : (fatJoinInr _ _ ▷ coherentIso.{u+1}) ≫ V = W := by
    dsimp only [V]
    rw [← comp_whiskerRight_assoc, fatLastTriangle_inr, htW]
  have h₀ := fatBoundaryBaseMap_identity_triangle e₀ a₀
  have h₁ := fatBoundaryBaseMap_identity_triangle e a
  have hV₀ : transportEnd _ coherentIso.x₀ ≫ V =
      (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e₀.edge) _
        (s₀ ≫ fatHemisphereSourceEvaluation e₀ i)).val := by
    dsimp only [V]
    rw [transportEnd_natural_assoc, ht₀, h₀.2, heval]
  have hV₁ : transportEnd _ coherentIso.x₁ ≫ V =
      (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e.edge) _
        (pointClass a ≫ fatBoundaryBaseMap e)).val := by
    dsimp only [V]
    rw [transportEnd_natural_assoc, ht₁, h₁.2]
  obtain ⟨H, G, s, _, G₀, Hj, Gj, _, Gb, _, G₁, hrest⟩ :=
    exists_fatHemisphereTransport_atIdentity_retained e₀ e i s₀ a W
      (hW₀.trans h₀.1) (hW₁.trans h₁.1) V hV hV₀ hV₁
  refine ⟨a₀, U, W, T, G, s, ha₀, hUπ, hWr, ht₀, ht₁, htU, htW,
    retainedSphereCylinder_lastVertex i V H G Hj Gj, Gb, G₀.trans ?_, G₁.symm, hrest⟩
  rw [hs₀, coherentHemisphereSource, fatSourceSphere, pullback.lift_fst]
  dsimp only [coherentFamilyClassifier, cone, family]
  rw [Equiv.apply_symm_apply, strictSphereEnriched_eq_upperCotensor]

end AmbientChart

section TransportUniversality

open KanSliceBaseChange SplitUniverseQuillen

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

variable {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
  (σ : Edge.CompStruct f g h) {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
  [Fibration p] [Fibration q] (i : ℕ)
  {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
  {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
  (J' : nerve X ⟶ boundarySlice (triangleEdgeInSlice σ))

local notation "eσ" => triangleEdgeInSlice σ
local notation "Qσ" => triangleBoundaryProjection σ
local notation "aσ" => strictChartVertex J' (strictHemisphereSource p q i)
local notation "cσ" => strictChartVertex J' (strictSourceProduct p q i)

omit [Fibration p] in
/-- The projected class of a represented map is the image of its represented
edge under the boundary projection. -/
theorem projectedRepresentedClass_eq_map
    (m : pointRepresentable cσ ⟶ pointRepresentable (overcategoryVertex P.evaluation)) :
    projectedRepresentedClass Qσ m =
      (mapHomotopyCategory Qσ).map (HomotopyCategory.homMk (representedEdge m)) := by
  change HomotopyCategory.homMk ((representedEdge m).map Qσ) = _
  rw [mapHomotopyCategory_map_homMk]

private theorem isIso_map_iff_of_reflects {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) [F.ReflectsIsomorphisms] {a b : C} (v : a ⟶ b) :
    IsIso (F.map v) ↔ IsIso v := by
  constructor
  · intro hv
    exact isIso_of_reflects_iso v F
  · intro hv
    exact F.map_isIso v

/-- The transport class is invertible exactly when it has a fixed-sphere
representative inducing an isomorphism in the homotopy category of the
boundary slice. -/
theorem isIso_fixedSphereTransportClass_iff
    (product : pointRepresentable aσ ⟶ pointRepresentable cσ) (hp : categoricalEquivalences product.left)
    (s : Over.mk (pointClass aσ) ⟶ fatHemisphereSourceInSlice eσ i) :
    IsIso (fixedSphereTransportClass σ p q i J' (P := P) product hp s) ↔
      ∃ m : pointRepresentable cσ ⟶ pointRepresentable (overcategoryVertex P.evaluation),
        HasFixedSphereTransport σ p q i J' product m s ∧
          IsIso (HomotopyCategory.homMk (representedEdge m)) := by
  have hQ := categorical_of_trivial (triangleBoundaryProjection_trivialKanFibrations σ)
  let : (mapHomotopyCategory Qσ).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences hQ
  have key (m : pointRepresentable cσ ⟶ pointRepresentable (overcategoryVertex P.evaluation))
      (hm : HasFixedSphereTransport σ p q i J' product m s) :
      IsIso (fixedSphereTransportClass σ p q i J' (τ := τ) (P := P) product hp s) ↔
        IsIso (HomotopyCategory.homMk (representedEdge m)) := by
    rw [← projectedClass_eq_fixedSphereTransportClass σ p q i J' product hp s m hm,
      projectedRepresentedClass_eq_map σ p q i J' m]
    exact isIso_map_iff_of_reflects (mapHomotopyCategory Qσ) _
  constructor
  · intro hγ
    obtain ⟨m, hm⟩ := exists_hasFixedSphereTransport σ p q i J' (P := P) product hp s
    exact ⟨m, hm, (key m hm).mp hγ⟩
  · rintro ⟨m, hm, hiso⟩
    exact (key m hm).mpr hiso

end TransportUniversality

end

end HigherToposTheory.RelativeHomotopyBoundary
