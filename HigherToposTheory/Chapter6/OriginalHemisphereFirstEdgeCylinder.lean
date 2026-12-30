module

public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
public import HigherToposTheory.Chapter6.RelativeHomotopyMappingSpaces
public import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
public import LeanFormalizations.Quasicategories.SimplicialSquareGluing
import all LeanFormalizations.Quasicategories.SimplicialSquareGluing
public import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
public import LeanFormalizations.Quasicategories.IteratedOvercategory
import all LeanFormalizations.Quasicategories.IteratedOvercategory
public import HigherToposTheory.Chapter6.OriginalHemisphereLastVertexTransport
import all HigherToposTheory.Chapter6.OriginalHemisphereLastVertexTransport

/-!
# The first edge of the original hemisphere last-vertex triangle

The comparison for HTT Remark 6.5.1.5 is made in the slice over the
original third space. We retain the specified simplices at both ends.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory

set_option backward.isDefEq.respectTransparency false

section SliceTriangle

variable {C : SSet.{u}} {x y z : C _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {h : Edge x z}

/-- A slice edge with its two specified vertices and first projection recovers
the triangle with those three faces. The recovered edge agrees as a simplex. -/
public theorem exists_triangleOfSliceEdge
    (v : Edge (overcategoryVertex h) (overcategoryVertex g))
    (hv : SSet.yonedaEquiv.symm v.edge ≫ simplicialOvercategoryProjection (pointClass z) =
      SSet.yonedaEquiv.symm f.edge) :
    ∃ s : Edge.CompStruct f g h, triangleEdgeInSlice s = v := by
  let P := pointClass z
  let V := SSet.yonedaEquiv.symm v.edge
  let D := (simplicialOvercategoryHomEquiv P _ V).val
  let T := (HigherToposTheory.simplicialJoinStdIso 1 0).inv ≫ D
  have hfirst : stdSimplex.δ (2 : Fin 3) ≫ T = SSet.yonedaEquiv.symm f.edge := by
    dsimp only [T, D]
    rw [← triangleJoin_inl, Category.assoc, Iso.hom_inv_id_assoc]
    exact (simplicialOvercategoryProjection_homEquiv P V).symm.trans hv
  have hside (i : Fin 2) {a : C _⦋0⦌} (e : Edge a z)
      (he : stdSimplex.δ i ≫ V = SSet.const (overcategoryVertex e)) :
      stdSimplex.δ i.castSucc ≫ T = SSet.yonedaEquiv.symm e.edge := by
    have hh := congrArg (fun k ↦ (simplicialOvercategoryHomEquiv P _ k).val) he
    rw [simplicialOvercategoryHomEquiv_naturality] at hh
    have he' : (simplicialOvercategoryHomEquiv P _ (SSet.const (overcategoryVertex e))).val =
        joinPointIso.hom ≫ SSet.yonedaEquiv.symm e.edge := by
      rw [← SSet.yonedaEquiv_symm_zero, ← simplicialOvercategoryVertexEquiv_apply_val,
        simplicialOvercategoryVertexEquiv_overcategoryVertex]
    change simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 _) ≫ D = _ at hh
    rw [he'] at hh
    calc
      stdSimplex.δ i.castSucc ≫ T =
          joinPointIso.inv ≫ simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 _) ≫ D := by
        dsimp only [T]
        apply (cancel_epi joinPointIso.hom).1
        rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← triangleJoin_face i,
          Category.assoc, Iso.hom_inv_id_assoc]
      _ = SSet.yonedaEquiv.symm e.edge := by rw [hh, Iso.inv_hom_id_assoc]
  have hlast := hside 0 g ((v.δ_zero_yonedaEquiv_symm).trans (SSet.yonedaEquiv_symm_zero _))
  have hlong := hside 1 h ((v.δ_one_yonedaEquiv_symm).trans (SSet.yonedaEquiv_symm_zero _))
  let s : Edge.CompStruct f g h :=
    ⟨SSet.yonedaEquiv T, by
        change C.δ (2 : Fin 3) (SSet.yonedaEquiv T) = f.edge
        rw [← stdSimplex.yonedaEquiv_δ_comp, hfirst, Equiv.apply_symm_apply],
      by
        change C.δ (0 : Fin 3) (SSet.yonedaEquiv T) = g.edge
        rw [← stdSimplex.yonedaEquiv_δ_comp]
        exact (congrArg SSet.yonedaEquiv hlast).trans (Equiv.apply_symm_apply _ _),
      by
        change C.δ (1 : Fin 3) (SSet.yonedaEquiv T) = h.edge
        rw [← stdSimplex.yonedaEquiv_δ_comp]
        exact (congrArg SSet.yonedaEquiv hlong).trans (Equiv.apply_symm_apply _ _)⟩
  refine ⟨s, Edge.ext ?_⟩
  change SSet.yonedaEquiv (triangleSliceMap s) = v.edge
  rw [← Equiv.apply_symm_apply SSet.yonedaEquiv v.edge]
  apply congrArg SSet.yonedaEquiv
  change triangleSliceMap s = V
  apply (simplicialOvercategoryHomEquiv P _).injective
  apply Subtype.ext
  rw [triangleSliceMap, Equiv.apply_symm_apply]
  change (HigherToposTheory.simplicialJoinStdIso 1 0).hom ≫
    SSet.yonedaEquiv.symm (SSet.yonedaEquiv T) = D
  rw [Equiv.symm_apply_apply]
  exact Iso.hom_inv_id_assoc _ _

end SliceTriangle

section Cylinder

open MonoidalClosed

private theorem horizontalVertex {K C : SSet.{u}}
    (P : K ⊗ (Δ[1] : SSet.{u}) ⟶ C) (a : (Δ[1] : SSet.{u}) _⦋0⦌) :
    (curry P).app _ a =
      functionSpaceVertexEquiv K C (lift (𝟙 K) (SSet.const a) ≫ P) := by
  let q := isTerminalTensorUnit.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀
  change (curry P).app _ a =
    SSet.yonedaEquiv (q.inv ≫ curry' (lift (𝟙 K) (SSet.const a) ≫ P))
  have hs : (ρ_ K).hom ≫ lift (𝟙 K) (SSet.const a) =
      K ◁ (q.hom ≫ SSet.const a) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [CartesianMonoidalCategory.rightUnitor_hom]
    · simp [SSet.comp_const]
  rw [curry', ← Category.assoc (ρ_ K).hom, hs, curry_natural_left,
    ← Category.assoc, Iso.inv_hom_id_assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

private theorem exists_coherentCylinder_of_pointwise
    {K C : SSet.{u}} [C.Quasicategory] (D : K ⊗ (Δ[1] : SSet.{u}) ⟶ C)
    (hD : ∀ a : K _⦋0⦌, IsIso (HomotopyCategory.homMk (Edge.mk'
      (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u})) ≫ D))))) :
    ∃ H : K ⊗ coherentIso.{u} ⟶ C,
      transportEnd K coherentIso.x₀ ≫ H = SSet.ι₁ ≫ D ∧
      transportEnd K coherentIso.x₁ ≫ H = SSet.ι₀ ≫ D := by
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
  have hSrc : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ d) =
      functionSpaceVertexEquiv K C (SSet.ι₀ ≫ D) := by
    rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact horizontalVertex D _
  have hTgt : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ d) =
      functionSpaceVertexEquiv K C (SSet.ι₁ ≫ D) := by
    rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact horizontalVertex D _
  let w : Edge (functionSpaceVertexEquiv K C (SSet.ι₀ ≫ D))
      (functionSpaceVertexEquiv K C (SSet.ι₁ ≫ D)) :=
    v.ofEq ((stdSimplex.yonedaEquiv_δ_comp d 1).symm.trans hSrc)
      ((stdSimplex.yonedaEquiv_δ_comp d 0).symm.trans hTgt)
  have hw : IsIso (HomotopyCategory.homMk w) :=
    isIso_homMk_of_edge_eq v w rfl hv
  exact exists_coherentCylinder_of_functionSpaceIsoClass_eq (Quotient.sound ⟨(asIso
    (HomotopyCategory.homMk w)).symm⟩)

open SimplicialSquareGluing

private abbrev edgeMap {C : SSet.{u}} {a b : C _⦋0⦌} (e : Edge a b) :=
  SSet.yonedaEquiv.symm e.edge

private def compositionSquare {C : SSet.{u}} {a b c d : C _⦋0⦌}
    {f : Edge a b} {g : Edge b d} {j : Edge a c} {k : Edge c d} {l : Edge a d}
    (F : Edge.CompStruct f g l) (G : Edge.CompStruct j k l) :
    (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
  glue (SSet.yonedaEquiv.symm F.simplex) (SSet.yonedaEquiv.symm G.simplex)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, F.d₁, stdSimplex.δ_comp_yonedaEquiv_symm, G.d₁])

private theorem hornVertex_cases (a : (Λ[2, 1] : SSet.{u}) _⦋0⦌) :
    ∃ (l : (Δ[1] : SSet.{u}) ⟶ Λ[2, 1]) (i : Fin 2),
      (l = horn₂₁.ι₀₁ ∨ l = horn₂₁.ι₁₂) ∧
      l.app _ (stdSimplex.obj₀Equiv.symm i) = a := by
  let p := (horn.{u} 2 1).ι
  have injective : Function.Injective (p.app (Opposite.op ⦋0⦌)) := Subtype.val_injective
  generalize hx : stdSimplex.obj₀Equiv (p.app _ a) = x
  have ha : p.app _ a = stdSimplex.obj₀Equiv.symm x :=
    (Equiv.symm_apply_apply _ _).symm.trans (congrArg stdSimplex.obj₀Equiv.symm hx)
  fin_cases x
  · refine ⟨horn₂₁.ι₀₁, 0, Or.inl rfl, injective ?_⟩
    rw [ha]
    rfl
  · refine ⟨horn₂₁.ι₀₁, 1, Or.inl rfl, injective ?_⟩
    rw [ha]
    rfl
  · refine ⟨horn₂₁.ι₁₂, 1, Or.inr rfl, injective ?_⟩
    rw [ha]
    rfl

/-- Glue the two comparison squares along their literal common side.
A single coherent cylinder on the inner horn gives both edge cylinders. -/
public theorem exists_comparisonCylinders
    {C : SSet.{u}} [C.Quasicategory] {a₁ b₁ c₁ a₀ b₀ c₀ : C _⦋0⦌}
    {u₁ : Edge a₁ b₁} {u₀ : Edge a₀ b₀} {e₁ : Edge b₁ c₁} {e₀ : Edge b₀ c₀}
    {j : Edge a₁ a₀} {l : Edge b₁ b₀} {r : Edge c₁ c₀}
    {d : Edge a₁ b₀} {k : Edge b₁ c₀}
    (A : Edge.CompStruct u₁ l d) (B : Edge.CompStruct j u₀ d)
    (F : Edge.CompStruct e₁ r k) (G : Edge.CompStruct l e₀ k)
    (hj : IsIso (HomotopyCategory.homMk j)) (hl : IsIso (HomotopyCategory.homMk l))
    (hr : IsIso (HomotopyCategory.homMk r)) :
    ∃ U W : (Δ[1] : SSet.{u}) ⊗ coherentIso.{u} ⟶ C,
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
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_pointwise D vert
  refine ⟨(horn₂₁.ι₀₁ ▷ coherentIso.{u}) ≫ H, (horn₂₁.ι₁₂ ▷ coherentIso.{u}) ≫ H,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, horn₂₁.isPushout.w]
  · rw [transportEnd_natural_assoc, h₀, ← SSet.ι₁_comp_assoc, hU]
    dsimp only [U', compositionSquare]
    rw [horizontal1_glue, stdSimplex.δ_comp_yonedaEquiv_symm, B.d₀]
  · rw [transportEnd_natural_assoc, h₁, ← SSet.ι₀_comp_assoc, hU]
    dsimp only [U', compositionSquare]
    rw [horizontal0_glue, stdSimplex.δ_comp_yonedaEquiv_symm, A.d₂]
  · rw [transportEnd_natural_assoc, h₀, ← SSet.ι₁_comp_assoc, hW]
    dsimp only [W', compositionSquare]
    rw [horizontal1_glue, stdSimplex.δ_comp_yonedaEquiv_symm, G.d₀]
  · rw [transportEnd_natural_assoc, h₁, ← SSet.ι₀_comp_assoc, hW]
    dsimp only [W', compositionSquare]
    rw [horizontal0_glue, stdSimplex.δ_comp_yonedaEquiv_symm, F.d₂]

private theorem compStruct_of_faces {C : SSet.{u}} {a b c : C _⦋0⦌}
    {f : Edge a b} {g : Edge b c} {h : Edge a c}
    (T : (Δ[2] : SSet.{u}) ⟶ C)
    (h₂ : stdSimplex.δ (2 : Fin 3) ≫ T = edgeMap f)
    (h₀ : stdSimplex.δ (0 : Fin 3) ≫ T = edgeMap g)
    (h₁ : stdSimplex.δ (1 : Fin 3) ≫ T = edgeMap h) :
    Nonempty (Edge.CompStruct f g h) := by
  refine ⟨⟨SSet.yonedaEquiv T, ?_, ?_, ?_⟩⟩
  · change C.δ (2 : Fin 3) (SSet.yonedaEquiv T) = f.edge
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₂, Equiv.apply_symm_apply]
  · change C.δ (0 : Fin 3) (SSet.yonedaEquiv T) = g.edge
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₀, Equiv.apply_symm_apply]
  · change C.δ (1 : Fin 3) (SSet.yonedaEquiv T) = h.edge
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.apply_symm_apply]

/-- Lift the two halves of a square through the right fibration of a point
slice. The bottom, right and top sides are the prescribed edges upstairs. -/
theorem exists_firstEdgeComparisons_of_square {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (π : C ⟶ D) (hπ : rightFibrations π) {a₁ b₁ a₀ b₀ : C _⦋0⦌}
    (u₁ : Edge a₁ b₁) (u₀ : Edge a₀ b₀) (l : Edge b₁ b₀)
    (Q : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D)
    (hb : SSet.ι₀ ≫ Q = edgeMap u₁ ≫ π)
    (ht : SSet.ι₁ ≫ Q = edgeMap u₀ ≫ π)
    (hr : leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ Q = edgeMap l ≫ π)
    (hl : IsIso (HomotopyCategory.homMk (Edge.mk'
      (SSet.yonedaEquiv (leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ Q))))) :
    ∃ (j : Edge a₁ a₀) (d : Edge a₁ b₀),
      IsIso (HomotopyCategory.homMk j) ∧
      Nonempty (Edge.CompStruct u₁ l d) ∧ Nonempty (Edge.CompStruct j u₀ d) := by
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
  exact ⟨j, d, hjIso, compStruct_of_faces T hT₂ hT₀ hd.symm,
    compStruct_of_faces T' hj.symm hT'₀ hT'₁⟩

end Cylinder

section LastVertex

private abbrev point := (Δ[0] : SSet.{u})
private abbrev oneSimplex := (Δ[1] : SSet.{u})
private abbrev twoSimplex := (Δ[2] : SSet.{u})

private theorem overEdgeTriangle_face
    {D : SSet.{u}} (e : oneSimplex ⟶ D) (b : point ⟶ simplicialOvercategory e)
    (j : Fin 2) {w : point ⟶ D} (hw : stdSimplex.δ j ≫ e = w) :
    stdSimplex.δ j.succ ≫ (HigherToposTheory.simplicialJoinStdIso 0 1).inv ≫
      (simplicialOvercategoryHomEquiv e point b).val =
      joinPointIso.inv ≫ (simplicialOvercategoryHomEquiv w point
        (b ≫ simplicialOvercategoryRestrict (stdSimplex.δ j) hw)).val := by
  have h := HigherToposTheory.simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ j)
  rw [CategoryTheory.Functor.map_id] at h
  have hj : simplicialJoinBifunctor.map (𝟙 point ×ₘ stdSimplex.δ j) ≫
      (HigherToposTheory.simplicialJoinStdIso 0 1).hom = joinPointIso.hom ≫
        stdSimplex.δ j.succ := by
    refine h.trans (congrArg _ ?_)
    rw [CosimplicialObject.δ]
    congr 1
    ext n : 3
    fin_cases j <;> fin_cases n <;> rfl
  have hd : stdSimplex.δ j.succ ≫ (HigherToposTheory.simplicialJoinStdIso 0 1).inv =
      joinPointIso.inv ≫ simplicialJoinBifunctor.map (𝟙 point ×ₘ stdSimplex.δ j) := by
    apply (cancel_mono (HigherToposTheory.simplicialJoinStdIso 0 1).hom).1
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, hj, Iso.inv_hom_id_assoc]
  rw [simplicialOvercategoryHomEquiv_restrict, reassoc_of% hd]

/-- Projecting the first face of the last-vertex triangle gives the point
of the original source slice determined by the fixed lifted chart. -/
theorem nativeLastTriangle_projected_first {D : SSet.{u}}
    {x y z : D _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h) (a : (boundarySlice (triangleEdgeInSlice σ)) _⦋0⦌) :
    stdSimplex.δ (2 : Fin 3) ≫ nativeLastTriangle (triangleEdgeInSlice σ) a ≫
        simplicialOvercategoryProjection (pointClass z) =
      joinPointIso.inv ≫ (simplicialOvercategoryHomEquiv (pointClass x) point
        (pointClass a ≫ triangleBoundaryProjection σ)).val := by
  let e := triangleEdgeInSlice σ
  let π := simplicialOvercategoryProjection (pointClass z)
  have hπ : (nativeBaseIso e).hom ≫ edgeSourceSlice e ≫
      pointSliceMapTo π (pointProjection_vertex h) = triangleBoundaryProjection σ := by
    simp only [pointSliceMapTo, triangleBoundaryProjection]
    rfl
  calc
    _ = joinPointIso.inv ≫
        (simplicialOvercategoryHomEquiv (pointClass (overcategoryVertex h)) point
          (pointClass a ≫ (nativeBaseIso e).hom ≫ edgeSourceSlice e)).val ≫ π := by
      rw [← Category.assoc]
      have he := overEdgeTriangle_face (edgeMap e) (pointClass a ≫ (nativeBaseIso e).hom) 1
        (e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
      exact (congrArg (· ≫ π) he).trans (by
        simp only [edgeSourceSlice, Category.assoc])
    _ = _ := by
      let t := pointClass a ≫ (nativeBaseIso e).hom ≫ edgeSourceSlice e
      have hchange : (simplicialOvercategoryHomEquiv (pointClass x) point
          (t ≫ pointSliceMapTo π (pointProjection_vertex h))).val =
          (simplicialOvercategoryHomEquiv (pointClass (overcategoryVertex h)) point t).val ≫ π := by
        rw [pointSliceMapTo_eq_change, simplicialOvercategoryHomEquiv_change, ← prod_id,
          CategoryTheory.Functor.map_id, Category.id_comp]
      have hparam : pointClass a ≫ triangleBoundaryProjection σ =
          t ≫ pointSliceMapTo π (pointProjection_vertex h) := by
        rw [← hπ]
        simp only [t, Category.assoc]
      rw [hparam, hchange]

private theorem pointProbeTriangle_first {V : SmallSimplicialCategory.{u}} {A B C : V}
    {D : SSet.{u}} (J : simplicialNerveFunctor.obj V ⟶ D) (e : CoherentNerveEdge B C)
    (v : point ⊗ point ⟶ (A ⟶[SSet.{u}] B)) :
    stdSimplex.δ (2 : Fin 3) ≫ pointProbeTriangle (coherentArrowExtensionPrism J e) v =
      cylinderPoint (lift (𝟙 point) (𝟙 point) ≫ v) ≫ coherentHomCylinder A B ≫ J := by
  let m := lift (𝟙 point) (𝟙 point) ≫ v
  have he : stdSimplex.δ (2 : Fin 3) ≫
      lift (stdSimplex.isTerminalObj₀.from twoSimplex ≫ m) (𝟙 twoSimplex) =
      cylinderPoint m ≫ ((A ⟶[SSet.{u}] B) ◁ stdSimplex.δ (2 : Fin 3)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [cylinderPoint, Category.assoc, lift_fst, whiskerLeft_fst]
      rw [← Category.assoc (stdSimplex.δ (2 : Fin 3))]
      rfl
    · simp [cylinderPoint]
  change stdSimplex.δ (2 : Fin 3) ≫
    lift (stdSimplex.isTerminalObj₀.from twoSimplex ≫ m) (𝟙 twoSimplex) ≫ _ = _
  rw [← Category.assoc, he, Category.assoc]
  change cylinderPoint m ≫ ((A ⟶[SSet.{u}] B) ◁ stdSimplex.δ (2 : Fin 3)) ≫
    compositionPrism J (SSet.const (coherentNerveEdgeEquiv B C e)) = _
  rw [compositionPrism_first]

/-- Read the first edge of the same thin last-vertex point used by the fat
classifier, by restricting its specified enriched composition prism. -/
theorem nativeLastTriangle_first_of_extension
    {V : SmallSimplicialCategory.{u}} {A B C : V}
    {D : SSet.{u}} (J : simplicialNerveFunctor.obj V ⟶ D) (e : CoherentNerveEdge B C)
    (v : point ⊗ point ⟶ (A ⟶[SSet.{u}] B))
    (a : (boundarySlice (chartArrow J e)) _⦋0⦌)
    (ha : (fatOvercategoryHomEquiv (edgeMap (chartArrow J e)) point
      (pointClass a ≫ fatBoundaryBaseMap (chartArrow J e))).val =
      fatJoin.map (𝟙 point) edgeParameter ≫ (coherentArrowExtensionPrism J e).extension v) :
    stdSimplex.δ (2 : Fin 3) ≫ nativeLastTriangle (chartArrow J e) a =
      cylinderPoint (lift (𝟙 point) (𝟙 point) ≫ v) ≫ coherentHomCylinder A B ≫ J := by
  let f := chartArrow J e
  let R := coherentArrowExtensionPrism (A := A) J e
  have h : edgeMap f = e.val ≫ J := Equiv.symm_apply_apply _ _
  let R' : ArrowExtensionPrism (H := (A ⟶[SSet.{u}] B)) (chartObject J A) (edgeMap f) :=
    h.symm ▸ R
  obtain ⟨b, hthin, hfat⟩ := exists_pointPrismBaseInSlice f R' v
  have hcast {e₁ e₂ : oneSimplex ⟶ D} (he : e₁ = e₂)
      (Q : ArrowExtensionPrism (H := (A ⟶[SSet.{u}] B)) (chartObject J A) e₁) :
      (he ▸ Q : ArrowExtensionPrism (chartObject J A) e₂).extension v = Q.extension v ∧
      pointProbeTriangle (he ▸ Q : ArrowExtensionPrism (chartObject J A) e₂) v =
        pointProbeTriangle Q v := by
    subst e₂
    exact ⟨rfl, rfl⟩
  rw [hcast h.symm R |>.1] at hfat
  let : Mono (fatBoundaryBaseMap f) := fatBoundaryBaseMap_mono f
  have hb : pointClass a = b := by
    apply (cancel_mono (fatBoundaryBaseMap f)).1
    apply (fatOvercategoryHomEquiv (edgeMap f) point).injective
    exact Subtype.ext (ha.trans hfat.symm)
  change stdSimplex.δ (2 : Fin 3) ≫ (HigherToposTheory.simplicialJoinStdIso 0 1).inv ≫
    (simplicialOvercategoryHomEquiv (edgeMap f) _ (pointClass a ≫ (nativeBaseIso f).hom)).val = _
  rw [hb, hthin, Iso.inv_hom_id_assoc, hcast h.symm R |>.2]
  exact pointProbeTriangle_first J e v

end LastVertex

section Replacement

open MonoidalClosed

private abbrev pointLeg {D : SSet.{u}} {x : D _⦋0⦌} (b : point ⟶ pointSlice D x) :
    oneSimplex ⟶ D :=
  joinPointIso.inv ≫ (simplicialOvercategoryHomEquiv (pointClass x) point b).val

private theorem pointLeg_overcategoryVertex {D : SSet.{u}} {x y : D _⦋0⦌}
    (f : Edge x y) : pointLeg (pointClass (overcategoryVertex f)) = edgeMap f := by
  change joinPointIso.inv ≫ (simplicialOvercategoryHomEquiv (pointClass y) point
    (SSet.const (overcategoryVertex f))).val = _
  rw [← SSet.yonedaEquiv_symm_zero, ← simplicialOvercategoryVertexEquiv_apply_val,
    simplicialOvercategoryVertexEquiv_overcategoryVertex, Iso.inv_hom_id_assoc]

private theorem fixedTargetArrow_point {D : SSet.{u}} {x : D _⦋0⦌}
    (b : point ⟶ pointSlice D x) :
    arrowVertexEquiv D (SSet.yonedaEquiv
      (b ≫ overcategoryToFixedTargetArrowFiber (pointClass x) ≫
        pullback.fst (arrowEndpoint D 1) (pointClass x))) = pointLeg b := by
  let p := pointClass x
  let g := b ≫ fatOvercategoryComparison p
  let v := b ≫ overcategoryToFixedTargetArrowFiber p ≫ pullback.fst (arrowEndpoint D 1) p
  change arrowVertexEquiv D (SSet.yonedaEquiv v) = _
  conv_lhs => rw [← curry_uncurry v, arrowVertexEquiv_yonedaEquiv_curry]
  have hv : uncurry v =
      lift (lift (snd oneSimplex point) (stdSimplex.isTerminalObj₀.from _))
        (fst oneSimplex point) ≫
        fatJoinCylinder point point ≫ (fatOvercategoryHomEquiv p point g).val := by
    rw [show v = g ≫ (fatOvercategoryFixedTargetIso p).hom ≫
      pullback.fst (arrowEndpoint D 1) p from by
      simp only [v, g, overcategoryToFixedTargetArrowFiber, Category.assoc]]
    exact fatOvercategoryFixedTargetIso_hom_fst p g
  rw [hv, fatOvercategoryHomEquiv_comparison, fatJoinCylinder_comparison_assoc]
  have hc := fatJoinCylinderComparison_comp_projection point.{u} point.{u}
  have hi : stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  erw [hi, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] at hc
  change fatJoinCylinderComparison point point ≫ joinPointIso.hom =
      snd (point ⊗ point) oneSimplex at hc
  rw [show fatJoinCylinderComparison point point =
      snd (point ⊗ point) oneSimplex ≫ joinPointIso.inv from (Iso.eq_comp_inv joinPointIso).2 hc,
    Category.assoc, lift_snd_assoc, lift_fst_assoc, Category.id_comp]

/-- The specified associated right functor gives the square at the given
point. Along an equivalence its remaining vertical side is an equivalence. -/
theorem exists_replacementSquare_atPoint {D : SSet.{u}} [D.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint D 1))
    {x y : D _⦋0⦌} (f : Edge x y) (hf : IsIso (HomotopyCategory.homMk f))
    (F : simplicialOvercategory (edgeEndpointPoint (edgeMap f) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (edgeMap f) 0))
    (hF : (slicePullbackCorrespondence (edgeMap f)).IsAssociatedRight F)
    (b : point ⟶ pointSlice D y) :
    ∃ Q : oneSimplex.{u} ⊗ oneSimplex ⟶ D,
      SSet.ι₀ ≫ Q = pointLeg (b ≫ typedSlicePullback f F) ∧
      SSet.ι₁ ≫ Q = pointLeg b ∧
      leftCylinderEndpoint 1 oneSimplex ≫ Q = edgeMap f ∧
      IsIso (HomotopyCategory.homMk (Edge.mk'
        (SSet.yonedaEquiv (leftCylinderEndpoint 0 oneSimplex ≫ Q)))) := by
  let p := arrowEndpoint D 1
  let e := edgeMap f
  let M := slicePullbackCorrespondence e
  obtain ⟨H, hH⟩ := hF
  let t := b ≫ eqToHom (congrArg simplicialOvercategory (endpoint_one f).symm)
  let c := SSet.yonedaEquiv t
  let V := IntervalCorrespondence.intervalEdge c ≫ H.hom
  let w := V ≫ pullback.fst p e
  have hw : w ≫ p = e := by
    dsimp only [w]
    rw [Category.assoc, pullback.condition]
    exact (congrArg (· ≫ e) (H.edge_over c)).trans (Category.id_comp _)
  have hc : IsCartesianEdge p w :=
    (hC.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p e) V).1 (hH c)
  have hcast (i : Fin 2) :
      (SimplicialCorrespondence.edgeEndpointFiberIso p e i).inv ≫
          pullback.fst M.projection (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ pullback.fst p e =
        pullback.fst p (edgeEndpointPoint e i) := by
    change (SimplicialCorrespondence.edgeEndpointFiberIso p e i).inv ≫
      pullback.fst (pullback.snd p e) _ ≫ pullback.fst p e = _
    rw [← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]
  have ht : SSet.const c = t := by rw [← SSet.yonedaEquiv_symm_zero]; exact Equiv.symm_apply_apply _ _
  have hV₀ : stdSimplex.δ (1 : Fin 2) ≫ V = t ≫ F ≫ M.sourceInclusion := by
    dsimp only [V]
    rw [← Category.assoc, intervalEdge_first, Category.assoc, H.atSource, ht]
  have hV₁ : stdSimplex.δ (0 : Fin 2) ≫ V = t ≫ M.targetInclusion := by
    dsimp only [V]
    rw [← Category.assoc, intervalEdge_last, Category.assoc, H.atTarget, ht]
  have h₀ : stdSimplex.δ (1 : Fin 2) ≫ w = (b ≫ typedSlicePullback f F) ≫
      overcategoryToFixedTargetArrowFiber (pointClass x) ≫ pullback.fst p (pointClass x) := by
    dsimp only [w]
    rw [← Category.assoc, hV₀]
    change t ≫ (F ≫ overcategoryToFixedTargetArrowFiber (edgeEndpointPoint e 0) ≫
      (SimplicialCorrespondence.edgeEndpointFiberIso p e 0).inv ≫ pullback.fst _ _) ≫
        pullback.fst p e = _
    simp only [Category.assoc]
    erw [hcast]
    have h :
        eqToHom (congrArg simplicialOvercategory (endpoint_zero f)) ≫
          overcategoryToFixedTargetArrowFiber (pointClass x) ≫ pullback.fst p (pointClass x) =
        overcategoryToFixedTargetArrowFiber (edgeEndpointPoint e 0) ≫
          pullback.fst p (edgeEndpointPoint e 0) := by
      rw [← Category.assoc, fixedTarget_cast (endpoint_zero f), Category.assoc, fixedTarget_fst_cast (endpoint_zero f)]
    simp only [typedSlicePullback, t, Category.assoc, h]
  have h₁ : stdSimplex.δ (0 : Fin 2) ≫ w = b ≫
      overcategoryToFixedTargetArrowFiber (pointClass y) ≫ pullback.fst p (pointClass y) := by
    dsimp only [w]
    rw [← Category.assoc, hV₁]
    change t ≫ (overcategoryToFixedTargetArrowFiber (edgeEndpointPoint e 1) ≫
      (SimplicialCorrespondence.edgeEndpointFiberIso p e 1).inv ≫ pullback.fst _ _) ≫
        pullback.fst p e = _
    simp only [Category.assoc]
    erw [hcast]
    dsimp only [t]
    rw [Category.assoc, ← Category.assoc (eqToHom _), fixedTarget_cast (endpoint_one f).symm,
      Category.assoc, fixedTarget_fst_cast (endpoint_one f).symm]
  let Q := uncurry w
  have face (i : Fin 2) : w ≫ arrowEndpoint D i = leftCylinderEndpoint i oneSimplex ≫ Q := by
    rw [← curry_uncurry w, curry_arrowEndpoint]
  have hor₀ : SSet.ι₀ ≫ Q = arrowVertexEquiv D (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ w)) := by
    rw [arrowVertexEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.comp_const]
    rfl
  have hor₁ : SSet.ι₁ ≫ Q = arrowVertexEquiv D (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ w)) := by
    rw [arrowVertexEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rfl
  refine ⟨Q, hor₀.trans ((congrArg (fun s ↦ arrowVertexEquiv D (SSet.yonedaEquiv s)) h₀).trans
    (fixedTargetArrow_point _)), hor₁.trans ((congrArg (fun s ↦ arrowVertexEquiv D (SSet.yonedaEquiv s))
      h₁).trans (fixedTargetArrow_point b)), (face 1).symm.trans hw, ?_⟩
  let j := Edge.mk' (SSet.yonedaEquiv w)
  have hpj : (j.map p).edge = f.edge := by
    rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, hw, Equiv.apply_symm_apply]
  have hjπ := isIso_homMk_of_edge_eq f (j.map p) hpj.symm hf
  let : InnerFibration p := hC.innerFibration
  have hj : IsIso (HomotopyCategory.homMk j) := by
    apply (isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map p j).2
    refine ⟨?_, hjπ⟩
    rw [Edge.mk'_edge, Equiv.symm_apply_apply]
    exact (isPCartesianEdge_iff_shared p w).2 ((isCartesianEdge_iff_shared p w).1 hc)
  let p₀ := arrowEndpoint D 0
  have hj₀ : IsIso (HomotopyCategory.homMk (j.map p₀)) :=
    (mapHomotopyCategory p₀).map_isIso (HomotopyCategory.homMk j)
  apply isIso_homMk_of_edge_eq (j.map p₀) _ ?_ hj₀
  rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, face]

end Replacement

section AmbientChart

open BifibrantSliceMappingComparison MonoidalClosed

set_option quotPrecheck false
set_option hygiene false

open BifibrantSliceNerve KanAmbientComparison KanSliceBaseChange SplitUniverseQuillen

local instance (priority := 2000) : EnrichedOrdinaryCategory (SSet.{u}) (SSet.{u}) :=
  MonoidalClosed.enrichedOrdinaryCategorySelf _

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

attribute [local instance] liftedModelCategory

local notation "V" => SSet.{u}
local notation "L" => SSet.uliftFunctor.{u+1,u}
local notation "N" => simplicialNerveFunctor.{u+1}
local notation "B" => DerivedQuillenAdjunction.bifibrant (liftedModelEnrichment.{u,u+1,u} V)
local notation "E[" f "]" => SSet.yonedaEquiv.symm (Edge.edge f)

private theorem originalSliceComparison_projection {Z : V} (hz : IsCofibrant Z ∧ IsFibrant Z)
    {v : (Δ[0] : SSet.{u+1}) ⟶ spaces.{u}}
    (h : originalEndpointPoint Z hz ≫ ambientNerveIso.hom = v) :
    kanOriginalSliceComparison hz h ≫ simplicialOvercategoryProjection v =
      N.map (BifibrantSliceNerve.projection (liftedApex V Z hz)) ≫ ambientNerveIso.hom := by
  subst v
  rw [kanOriginalSliceComparison, eqToHom_refl, Category.comp_id, Category.assoc,
    Category.assoc, simplicialOvercategoryPostcomp_projection]
  simp only [← simplicialOvercategoryIsoShared_projection, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc]
  exact congrArg (· ≫ ambientNerveIso.hom) (comparison_projection (liftedApex V Z hz))

private theorem includedFibration {a z : B}
    (m : ForgetEnrichment.of SSet.{u+1} a ⟶ ForgetEnrichment.of SSet.{u+1} z)
    [hm : Fibration (modelMap m)] :
    Fibration ((DerivedQuillenAdjunction.bifibrantInclusion
      (liftedModelEnrichment.{u,u+1,u} V)).forget.map m) :=
  (fibration_iff _).2 ((fibration_iff (modelMap m)).1 hm)

private theorem strictSliceObject_ofFibration {a z : B}
    (m : ForgetEnrichment.of SSet.{u+1} a ⟶ ForgetEnrichment.of SSet.{u+1} z)
    [Fibration (modelMap m)] :
    strictSliceObject (modelObject_bifibrant z)
        (ofFibration m (includedFibration m)) =
      fibrationObject (modelMap m) := by
  apply Subtype.ext
  rfl

private theorem ambientSliceChart_fibrationVertex {a z : B}
    (m : ForgetEnrichment.of SSet.{u+1} a ⟶ ForgetEnrichment.of SSet.{u+1} z)
    [Fibration (modelMap m)] :
    (ambientSliceChart z).app _ (sliceVertex (fibrationObject (modelMap m))) =
      overcategoryVertex (ambientEdge m) := by
  let hz := modelObject_bifibrant z
  let v := ofFibration m (includedFibration m)
  let iso := (N).mapIso (kanSliceChartIso hz)
  have hV : pointClass (sliceVertex (fibrationObject (modelMap m))) ≫ iso.inv =
      pointClass (objectVertex (C := comparisonSource V (modelObject z) hz) v) := by
    apply (cancel_mono iso.hom).1
    rw [Category.assoc, iso.inv_hom_id, Category.comp_id, SSet.const_comp]
    change pointClass _ = pointClass (((N).map (strictSliceChart hz)).app _ (objectVertex v))
    rw [nerveMap_vertex_of_object, show (strictSliceChart hz).obj v = _ from strictSliceObject_ofFibration m]
  let p := originalEndpointPoint (modelObject z) hz
  let J := comparisonInObjectUniverse V (modelObject z) hz
  let P := pointClass (ambientVertex z)
  let q := pointClass (objectVertex (C := comparisonSource V (modelObject z) hz) v)
  have hcomp : (simplicialOvercategoryHomEquiv p _ (q ≫ J ≫ (simplicialOvercategoryIsoShared p).inv)).val =
      joinPointIso.hom ≫ E[ordinaryPointEdge (C := B) m] := by
    simp only [← simplicialOvercategoryIsoShared_homEquiv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hq : q ≫ J = SSet.const (J.app _ (objectVertex v)) := SSet.const_comp _ _
    rw [hq, ← overcategoryConeDiagram_homEquiv, Equiv.symm_apply_apply]
    change overcategoryConeDiagram p (J.app _ (objectVertex v)) = _
    refine (comparison_ofFibration m v.property).trans ?_
    change joinPointIso.hom ≫ (coherentNerveEdgeOfPoint (C := B) (eHomEquiv _ m)).val =
      joinPointIso.hom ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv
        (coherentNerveEdgeOfPoint (C := B) (eHomEquiv _ m)).val)
    rw [Equiv.symm_apply_apply]
  have hv : pointClass (sliceVertex (fibrationObject (modelMap m))) ≫ ambientSliceChart z =
      SSet.const (overcategoryVertex (ambientEdge m)) := by
    rw [ambientSliceChart, ← Category.assoc, hV]
    apply (simplicialOvercategoryHomEquiv P (Δ[0] : SSet.{u+1})).injective
    apply Subtype.ext
    have hcast {p' p'' : (Δ[0] : SSet.{u+1}) ⟶ spaces.{u}} (h : p' = p'')
        (f : (Δ[0] : SSet.{u+1}) ⟶ simplicialOvercategory p') :
        (simplicialOvercategoryHomEquiv p'' _ (f ≫ eqToHom (congrArg simplicialOvercategory h))).val =
          (simplicialOvercategoryHomEquiv p' _ f).val := by subst p''; simp
    simp only [kanOriginalSliceComparison, ← Category.assoc]
    rw [hcast (ambientVertex_point z), simplicialOvercategoryHomEquiv_postcomp, Category.assoc _ J, hcomp]
    rw [← SSet.yonedaEquiv_symm_zero, ← simplicialOvercategoryVertexEquiv_apply_val,
      simplicialOvercategoryVertexEquiv_overcategoryVertex]
    rw [ambientEdge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc]
  simpa only [SSet.const_comp, SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hv

private theorem strictMapping_point {Z : V} {A U : KanSlice Z} (r : A.val ⟶ U.val) :
    ((EnrichedOver.Fibers.ofHasPullbacks V Z).point r) ≫ (mappingIso A.val U.val).hom =
      strictOverPoint r := by
  let F := EnrichedOver.Fibers.ofHasPullbacks V Z
  let t := SSet.unitHomEquiv (𝟙_ V) (𝟙 (𝟙_ V))
  apply (SSet.unitHomEquiv _).injective
  change (mappingIso A.val U.val).hom.app _ ((F.point r).app _ t) =
    SSet.unitHomEquiv _ (strictOverPoint r)
  rw [strictOverPoint, Equiv.apply_symm_apply]
  apply Subtype.ext
  rw [mappingIso_app_val]
  have hp := congrArg (fun k : 𝟙_ V ⟶ (ihom A.val.left).obj U.val.left ↦ k.app _ t) (F.point_ι r)
  change (F.ι A.val U.val).app _ ((F.point r).app _ t) = (eHomEquiv V r.left).app _ t at hp
  rw [hp]
  have ht := (SSet.yonedaEquiv_symm_comp (n := ⦋0⦌) t (eHomEquiv V r.left)).symm
  calc
    _ = uncurry (SSet.yonedaEquiv.symm t ≫ eHomEquiv V r.left) := congrArg uncurry ht
    _ = _ := by
      rw [enrichedOrdinaryCategorySelf_homEquiv, curry',
        uncurry_natural_left, uncurry_curry, CartesianMonoidalCategory.rightUnitor_hom,
        whiskerLeft_fst_assoc]

set_option maxHeartbeats 1500000 in
private theorem ambientSliceChart_triangleProjection {a b z : B}
    (m : ForgetEnrichment.of SSet.{u+1} a ⟶ ForgetEnrichment.of SSet.{u+1} b)
    (n : ForgetEnrichment.of SSet.{u+1} b ⟶ ForgetEnrichment.of SSet.{u+1} z)
    [Fibration (modelMap n)] [Fibration (modelMap (m ≫ n))] :
    let r : (fibrationObject (modelMap (m ≫ n))).val ⟶ (fibrationObject (modelMap n)).val :=
      Over.homMk (modelMap m) (by
        change modelMap m ≫ modelMap n = modelMap (m ≫ n)
        simp only [modelMap, Functor.map_comp])
    (strictSliceNerveEdge r).val ≫ ambientSliceChart z ≫
        simplicialOvercategoryProjection (pointClass (ambientVertex z)) = E[ambientEdge m] := by
  intro r
  let hz := modelObject_bifibrant z
  let A : comparisonSource V (modelObject z) hz := ofFibration (m ≫ n) (includedFibration (m ≫ n))
  let U : comparisonSource V (modelObject z) hz := ofFibration n (includedFibration n)
  let v := pointOfTriangle A.property U.property m (rfl : m ≫ n = m ≫ n)
  let c := (N).mapIso (kanSliceChartIso hz)
  have hpt : v ≫ (strictSliceChart hz).map A U =
      liftPointEquiv.{u,u+1} _ (strictOverPoint r) := by
    apply (cancel_mono (liftedMappingIso A U).hom).1
    change (v ≫ (liftedMappingIso A U).inv) ≫ (liftedMappingIso A U).hom = _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    simp only [liftPointEquiv_apply, liftedMappingIso, Iso.trans_hom, Functor.mapIso_hom,
      Iso.symm_hom, Category.assoc]
    rw [← Functor.map_comp_assoc]
    have hpoint : strictOverPoint r ≫ (mappingIso (originalArrow A) (originalArrow U)).inv =
        (EnrichedOver.Fibers.ofHasPullbacks V (modelObject z)).point r := by
      apply (cancel_mono (mappingIso (originalArrow A) (originalArrow U)).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact (strictMapping_point r).symm
    rw [hpoint]
    apply (IsPullback.of_hasPullback
      (eHomWhiskerLeft SSet.{u+1} A.val.left U.val.hom) (eHomEquiv SSet.{u+1} A.val.hom)).hom_ext
    · change v ≫ (BifibrantSliceNerve.projection _).map A U = _ ≫ (BifibrantSliceNerve.projection _).map A U
      simp only [Category.assoc, strictMappingIso_projection]
      simp only [show eqToHom (originalDomainHom_eq A U) = 𝟙 _ from rfl, Category.comp_id]
      rw [← Functor.map_comp]
      let R : Over.mk (m ≫ n) ⟶ Over.mk n := Over.homMk m rfl
      have h₁ : v ≫ (BifibrantSliceNerve.projection (liftedApex V (modelObject z) hz)).map A U = eHomEquiv SSet.{u+1} m :=
        (strictFibers z).point_ι R
      rw [h₁]
      let F := EnrichedOver.Fibers.ofHasPullbacks V (modelObject z)
      have hs : F.point r ≫ pullback.fst
          (eHomWhiskerLeft V (originalArrow A).left (originalArrow U).hom)
          (eHomEquiv V (originalArrow A).hom) = eHomEquiv V r.left := F.point_ι r
      rw [hs]
      exact point_down
        ((DerivedQuillenAdjunction.bifibrantInclusion _).forget.map m)
    · exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
  have he : (coherentNerveEdgeOfPoint v).val ≫ c.hom = (strictSliceNerveEdge r).val := by
    refine (pointEdge_ambient (strictSliceChart hz) v).trans ?_
    exact congrArg (fun t ↦ (coherentNerveEdgeOfPoint
      (C := lifted.{u,u+1} (KanSlice (modelObject z)))
      (b := fibrationObject (modelMap (m ≫ n))) (c := fibrationObject (modelMap n)) t).val) hpt
  rw [← he, ambientSliceChart, Category.assoc, Category.assoc, c.hom_inv_id_assoc,
    originalSliceComparison_projection]
  rw [ambientEdge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  have hp := comparison_ofTriangle A.property U.property m (rfl : m ≫ n = m ≫ n)
  rw [comparison_projection] at hp
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ambientNerveIso.hom) hp).trans ?_)
  change (coherentNerveEdgeOfPoint (C := B) (eHomEquiv _ m)).val ≫ ambientNerveIso.hom =
    SSet.yonedaEquiv.symm (SSet.yonedaEquiv (coherentNerveEdgeOfPoint (C := B)
      (eHomEquiv _ m)).val) ≫ ambientNerveIso.hom
  rw [Equiv.symm_apply_apply]

set_option maxHeartbeats 1000000 in
private theorem chartArrow_of_strictComposition {a b z : B}
    (m : ForgetEnrichment.of SSet.{u+1} a ⟶ ForgetEnrichment.of SSet.{u+1} b)
    (n : ForgetEnrichment.of SSet.{u+1} b ⟶ ForgetEnrichment.of SSet.{u+1} z)
    [Fibration (modelMap m)] [Fibration (modelMap n)]
    [Fibration (modelMap (m ≫ n))] :
    ∃ s : Edge.CompStruct (ambientEdge m) (ambientEdge n) (ambientEdge (m ≫ n)),
      E[triangleEdgeInSlice s] = E[chartArrow (ambientSliceChart z)
        (strictSliceNerveEdge (boundaryChartMap (modelMap m) (modelMap n)))] := by
  let J := ambientSliceChart z
  let q := strictSliceNerveEdge (boundaryChartMap (modelMap m) (modelMap n))
  have hcomp : modelMap (m ≫ n) = modelMap m ≫ modelMap n := by
    simp only [modelMap, Functor.map_comp]
  have hvtx : fibrationObject (modelMap (m ≫ n)) = preBoundaryObj (modelMap m) (modelMap n) :=
    Subtype.ext (congrArg Over.mk hcomp)
  have hsrc : chartObject J (preBoundaryObj (modelMap m) (modelMap n)) =
      overcategoryVertex (ambientEdge (m ≫ n)) := by
    change J.app _ (sliceVertex _) = _
    rw [← hvtx]
    exact ambientSliceChart_fibrationVertex (m ≫ n)
  have htgt : chartObject J (midBoundaryObj (modelMap n)) =
      overcategoryVertex (ambientEdge n) :=
    ambientSliceChart_fibrationVertex n
  let v := (chartArrow J q).ofEq hsrc htgt
  have hv : E[v] = q.val ≫ J := by
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (q.val ≫ J)) = _
    rw [Equiv.symm_apply_apply]
  have hproj : E[v] ≫ simplicialOvercategoryProjection (pointClass (ambientVertex z)) =
      E[ambientEdge m] := by
    rw [hv, Category.assoc]
    have hp {d : modelObject a ⟶ modelObject z} [Fibration d]
        (hd : d = modelMap m ≫ modelMap n) :
        (strictSliceNerveEdge (A := fibrationObject d) («B» := fibrationObject (modelMap n))
          (Over.homMk (modelMap m) hd.symm)).val =
        (strictSliceNerveEdge (boundaryChartMap (modelMap m) (modelMap n))).val := by
      subst d
      rfl
    rw [← hp hcomp]
    exact ambientSliceChart_triangleProjection m n
  obtain ⟨s, hs⟩ := exists_triangleOfSliceEdge v hproj
  exact ⟨s, congrArg (fun a ↦ E[a]) hs⟩

/-- Form the same two comparison tetrahedra with the strict face
read from the actual endpoint chart. -/
theorem CommonKanTriangle.exists_chartSliceComparisons {x y z : spaces.{u} _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (R : CommonKanTriangle f g h) (σ : Edge.CompStruct f g h) :
    let : Fibration (modelMap R.p) := R.pFibration
    let : Fibration (modelMap R.q) := R.qFibration
    let q := (ambientEdge R.q).ofEq rfl R.target
    let pq := (ambientEdge (R.p ≫ R.q)).ofEq rfl R.target
    let CZ := ambientSliceChart R.Z ≫ eqToHom (congrArg (pointSlice spaces.{u}) R.target)
    ∃ (s : Edge.CompStruct (ambientEdge R.p) q pq)
      (k : Edge.CompStruct R.k q h) (c : Edge.CompStruct R.jX pq h),
      E[triangleEdgeInSlice s] = E[chartArrow CZ
        (strictSliceNerveEdge (boundaryChartMap (modelMap R.p) (modelMap R.q)))] ∧
      Nonempty (Edge.CompStruct (triangleEdgeInSlice σ) (triangleEdgeInSlice R.right)
        (triangleEdgeInSlice k)) ∧
      Nonempty (Edge.CompStruct (triangleEdgeInSlice c) (triangleEdgeInSlice s)
        (triangleEdgeInSlice k)) := by
  dsimp only
  let q := (ambientEdge R.q).ofEq rfl R.target
  let pq := (ambientEdge (R.p ≫ R.q)).ofEq rfl R.target
  let : Fibration (modelMap R.p) := R.pFibration
  let : Fibration (modelMap R.q) := R.qFibration
  let : Fibration (modelMap (R.p ≫ R.q)) := by
    have h : modelMap (R.p ≫ R.q) = modelMap R.p ≫ modelMap R.q := by
      simp only [modelMap, Functor.map_comp]
    rw [h]
    exact (fibration_iff _).2 ((fibrations V).comp_mem _ _
      ((fibration_iff _).1 R.pFibration) ((fibration_iff _).1 R.qFibration))
  obtain ⟨s₀, hs₀⟩ := chartArrow_of_strictComposition R.p R.q
  let s : Edge.CompStruct (ambientEdge R.p) q pq := s₀.ofEq rfl rfl rfl
  obtain ⟨k, T, h₀, h₁, h₂, _⟩ := fillTriangularComparison R.top R.right σ
  obtain ⟨c, T', h₀', h₁', h₂', _⟩ := fillTriangularComparison' R.bottom s k
  refine ⟨s, k, c, ?_, exists_sliceComposition_of_tetrahedron σ R.right k T h₀ h₁ h₂,
    exists_sliceComposition_of_tetrahedron c s k T' h₀' h₁' h₂'⟩
  have transport {z' : spaces.{u} _⦋0⦌} (hz : ambientVertex R.Z = z') :
      E[triangleEdgeInSlice (s₀.ofEq (by rfl) (by rfl) (by rfl) :
        Edge.CompStruct (ambientEdge R.p) ((ambientEdge R.q).ofEq rfl hz)
          ((ambientEdge (R.p ≫ R.q)).ofEq rfl hz))] =
      E[chartArrow (ambientSliceChart R.Z ≫ eqToHom (congrArg (pointSlice spaces.{u}) hz))
        (strictSliceNerveEdge (boundaryChartMap (modelMap R.p) (modelMap R.q)))] := by
    subst z'
    have hj : ambientSliceChart R.Z ≫
        eqToHom (congrArg (pointSlice spaces.{u}) (rfl : ambientVertex R.Z = ambientVertex R.Z)) =
        ambientSliceChart R.Z := Category.comp_id _
    rw [hj]
    exact hs₀
  exact transport R.target

/-- The strict endpoint of the transport is the chart edge itself. -/
theorem CommonKanTriangle.exists_chartSliceArrowTransport {x y z : spaces.{u} _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (R : CommonKanTriangle f g h) (σ : Edge.CompStruct f g h) :
    let : Fibration (modelMap R.p) := R.pFibration
    let : Fibration (modelMap R.q) := R.qFibration
    let CZ := ambientSliceChart R.Z ≫ eqToHom (congrArg (pointSlice spaces.{u}) R.target)
    ∃ W : (Δ[1] : SSet.{u+1}) ⊗ coherentIso.{u+1} ⟶ pointSlice spaces.{u} z,
      transportEnd _ coherentIso.x₀ ≫ W = E[chartArrow CZ
        (strictSliceNerveEdge (boundaryChartMap (modelMap R.p) (modelMap R.q)))] ∧
      transportEnd _ coherentIso.x₁ ≫ W = E[triangleEdgeInSlice σ] := by
  dsimp only
  let : Fibration (modelMap R.p) := R.pFibration
  let : Fibration (modelMap R.q) := R.qFibration
  obtain ⟨s, _, c, hs, ⟨F⟩, ⟨G⟩⟩ := R.exists_chartSliceComparisons σ
  obtain ⟨W, h₀, h₁⟩ := exists_edgeTransport_of_compositions F G
    (sliceTriangleSide_isIso R.right R.jYEquivalence) (sliceTriangleSide_isIso c R.jXEquivalence)
  exact ⟨W, h₀.trans hs, h₁⟩

set_option maxHeartbeats 1000000 in
/-- Keep the actual over-edge comparison of the fibration, including its
two endpoint charts and the strict postcomposition on the target. -/
theorem exists_ambientSliceChart_overEdge {a b : B}
    (m : ForgetEnrichment.of SSet.{u+1} a ⟶ ForgetEnrichment.of SSet.{u+1} b)
    [Fibration (modelMap m)] :
    let f := ambientEdge m
    ∃ k : nerve (modelObject a) ⟶ simplicialOvercategory E[f],
        k ≫ overEdgeToSource E[f] ≫ eqToHom (congrArg simplicialOvercategory (endpoint_zero f)) =
          ambientSliceChart a ∧
        k ≫ overEdgeToTarget E[f] ≫ eqToHom (congrArg simplicialOvercategory (endpoint_one f)) =
          nervePostcompose (modelMap m) ≫ ambientSliceChart b := by
  intro f
  let ha := modelObject_bifibrant a
  let hb := modelObject_bifibrant b
  let p := modelMap m
  let ca := (N).mapIso (kanSliceChartIso ha)
  let cb := (N).mapIso (kanSliceChartIso hb)
  have hcomp : ca.inv ≫ (N).map (bifibrantPostcompose ha hb p) = nervePostcompose p ≫ cb.inv := by
    apply (cancel_mono cb.hom).1
    have hcomm : (N).map (bifibrantPostcompose ha hb p) ≫ cb.hom = ca.hom ≫ nervePostcompose p :=
      strictSliceChart_nervePostcompose ha hb p
    rw [Category.assoc, hcomm, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have he : kanOriginalEdge ha hb p = E[f] := ambientEdge_modelMap m
  have changeEdge {e : (Δ[1] : SSet.{u+1}) ⟶ spaces.{u}} (h : kanOriginalEdge ha hb p = e) :
      ∃ (h₀ : originalEndpointPoint _ ha ≫ ambientNerveIso.hom = edgeEndpointPoint e 0)
        (h₁ : originalEndpointPoint _ hb ≫ ambientNerveIso.hom = edgeEndpointPoint e 1)
        (d : (N).obj (comparisonSource V _ ha) ⟶ simplicialOvercategory e),
        d ≫ overEdgeToSource e = kanOriginalSliceComparison ha h₀ ∧
        d ≫ overEdgeToTarget e =
          (N).map (bifibrantPostcompose ha hb p) ≫ kanOriginalSliceComparison hb h₁ := by
    subst e
    exact kanOriginalOverEdge ha hb p
  obtain ⟨_, _, d, hs, ht⟩ := changeEdge he
  have hbase (a' : B) {v : (Δ[0] : SSet.{u+1}) ⟶ spaces.{u}}
      (hv : pointClass (ambientVertex a') = v) :
      kanOriginalSliceComparison (modelObject_bifibrant a') ((ambientVertex_point a').trans hv) ≫
          eqToHom (congrArg simplicialOvercategory hv.symm) =
        kanOriginalSliceComparison (modelObject_bifibrant a') (ambientVertex_point a') := by
    subst v
    rw [eqToHom_refl, Category.comp_id]
  refine ⟨ca.inv ≫ d, ?_, ?_⟩
  · rw [Category.assoc, ← Category.assoc d, hs]
    exact congrArg (ca.inv ≫ ·) (hbase a (endpoint_zero f).symm)
  · rw [Category.assoc, ← Category.assoc d, ht]
    simp only [Category.assoc]
    rw [reassoc_of% hcomp]
    exact congrArg (fun k ↦ nervePostcompose p ≫ cb.inv ≫ k) (hbase b (endpoint_one f).symm)

section StrictProbe

variable {X Y Z : V} (p : X ⟶ Y) (q : Y ⟶ Z) [Fibration p] [Fibration q] (i : ℕ)

private abbrev universalSource := (kanPostcompose (p ≫ q)).obj (strictHemisphereSource p q i)

private def universalLast :
    (universalSource p q i).val ⟶ (preBoundaryObj p q).val :=
  Over.homMk (strictHemisphereSource p q i).val.hom rfl

private def universalLastFamily :
    (Δ[0] : SSet.{u+1}) ⊗ Δ[0] ⟶
      L.obj (sliceEnrichedMapping (universalSource p q i).val (preBoundaryObj p q).val) :=
  (pointRelabel ▷ (Δ[0] : SSet.{u+1})) ≫
    liftEnrichedFamily (uliftStdIso.{u,u+1} ⦋0⦌)
      (strictLastEnriched p q (universalSource p q i) i (fst _ (Δ[0] : V)) rfl)

private theorem universalLastFamily_point :
    lift (𝟙 (Δ[0] : SSet.{u+1})) (𝟙 _) ≫ universalLastFamily p q i =
      SSet.const (coherentNerveEdgeEquiv _ _ (strictSliceNerveEdge (universalLast p q i))) := by
  rw [strictSliceNerveEdge_point]
  apply SSet.yonedaEquiv.injective
  simp only [SSet.yonedaEquiv_const, universalLastFamily, liftEnrichedFamily,
    SSet.yonedaEquiv_comp, NatTrans.comp_app, ConcreteCategory.comp_apply]
  let a := stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 1)
  let S := universalSource p q i
  change ULift.up ((strictLastEnriched p q S i (fst _ (Δ[0] : V)) rfl).app _ _) =
    ULift.up (postcomposeFamilyPoint (universalLast p q i))
  apply congrArg ULift.up
  have hval : ∀ w : ((Δ[0] : V) ⊗ Δ[0]) _⦋0⦌, w = (a, a) := by
    rintro ⟨b, c⟩
    apply Prod.ext
    · apply SSet.stdSimplex.ext
      intro v
      exact (Fin.fin_one_eq_zero _).trans (Fin.fin_one_eq_zero _).symm
    · apply SSet.stdSimplex.ext
      intro v
      exact (Fin.fin_one_eq_zero _).trans (Fin.fin_one_eq_zero _).symm
  have hs : (strictLastEnriched p q S i (fst _ (Δ[0] : V)) rfl).app _ (a, a) =
      postcomposeFamilyPoint (universalLast p q i) := by
    unfold strictLastEnriched strictEnrichedFamily
    apply Subtype.ext
    refine (sliceSimplicialMappingHomEquiv_symm_app S.val (preBoundaryObj p q).val
      (K := (Δ[0] : V) ⊗ Δ[0]) _ (a, a)).trans ?_
    change (S.val.left ◁ SSet.yonedaEquiv.symm (a, a)) ≫
      familyReorder S.val.left (Δ[0] : V) (Δ[0] : V) ≫ snd _ _ ≫ fst _ _ ≫
        (strictHemisphereSource p q i).val.hom =
          fst S.val.left (Δ[0] : V) ≫ (strictHemisphereSource p q i).val.hom
    simp only [familyReorder, Category.assoc, braiding_hom_snd_assoc,
      associator_inv_fst_fst_assoc, whiskerLeft_fst_assoc]
  exact (congrArg ((strictLastEnriched p q S i (fst _ (Δ[0] : V)) rfl).app _) (hval _)).trans hs

private def strictHemisphereLastPoint {D : SSet.{u+1}} (J : nerve Z ⟶ D)
    (a : (boundarySlice (chartArrow J (strictSliceNerveEdge (boundaryChartMap p q)))) _⦋0⦌) : Prop :=
  let e := strictSliceNerveEdge (boundaryChartMap p q)
  (fatOvercategoryHomEquiv (edgeMap (chartArrow J e)) (Δ[0] : SSet.{u+1})
    (pointClass a ≫ fatBoundaryBaseMap (chartArrow J e))).val =
      fatJoin.map (𝟙 (Δ[0] : SSet.{u+1})) edgeParameter ≫
        (coherentArrowExtensionPrism (A := universalSource p q i) J e).extension (universalLastFamily p q i)

/-- At the universal strict probe the first face is the actual nerve
edge of evaluation at the last vertex, in the strict terminal chart. -/
theorem strictHemisphereIdentity_firstEdge {D : SSet.{u+1}} (J : nerve Z ⟶ D)
    (a : (boundarySlice (chartArrow J (strictSliceNerveEdge (boundaryChartMap p q)))) _⦋0⦌)
    (ha : strictHemisphereLastPoint p q i J a) :
    stdSimplex.δ (2 : Fin 3) ≫
        nativeLastTriangle (chartArrow J (strictSliceNerveEdge (boundaryChartMap p q))) a =
      (strictSliceNerveEdge (universalLast p q i)).val ≫ J := by
  rw [nativeLastTriangle_first_of_extension J _ _ a ha, universalLastFamily_point,
    reassoc_of% cylinderPoint_edge]

end StrictProbe

private theorem strictSliceNerveEdge_congr {Z : V} {A A' U U' : KanSlice Z}
    (r : A.val ⟶ U.val) (r' : A'.val ⟶ U'.val)
    (hA : A.val = A'.val) (hU : U.val = U'.val) (hr : HEq r.left r'.left) :
    (strictSliceNerveEdge r).val = (strictSliceNerveEdge r').val := by
  have hA' : A = A' := Subtype.ext hA
  have hU' : U = U' := Subtype.ext hU
  subst A' U'
  have h : r = r' := Over.OverMorphism.ext (eq_of_heq hr)
  subst r'
  rfl

set_option maxHeartbeats 1400000 in
/-- Project the first edge of the universal last-vertex probe to the
original space diagram. It is the marked vertex of the source chart. -/
theorem universalLast_chart_projection {a b z : B}
    (m : ForgetEnrichment.of SSet.{u+1} a ⟶ ForgetEnrichment.of SSet.{u+1} b)
    (n : ForgetEnrichment.of SSet.{u+1} b ⟶ ForgetEnrichment.of SSet.{u+1} z)
    [Fibration (modelMap m)] [Fibration (modelMap n)] (i : ℕ) :
    let A := strictHemisphereSource (modelMap m) (modelMap n) i
    (strictSliceNerveEdge (universalLast (modelMap m) (modelMap n) i)).val ≫
        ambientSliceChart z ≫ simplicialOvercategoryProjection (pointClass (ambientVertex z)) =
      pointLeg (pointClass (sliceVertex A) ≫ ambientSliceChart a) := by
  intro A
  let f := A.val.hom
  let : Fibration f := A.property
  let : IsFibrant (modelObject a) := (modelObject_bifibrant a).2
  let ha : IsCofibrant A.val.left ∧ IsFibrant A.val.left :=
    ⟨(isCofibrant_iff _).2 ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance),
      isFibrant_of_fibration f⟩
  let ja := liftedKanArrow ha (modelObject_bifibrant a) f
  have hja : modelMap ja = f := liftedKanArrow_original _ _ _
  let : Fibration (modelMap ja) := hja.symm ▸ A.property
  have hmo {x y z : B} (r : ForgetEnrichment.of SSet.{u+1} x ⟶ ForgetEnrichment.of SSet.{u+1} y)
      (s : ForgetEnrichment.of SSet.{u+1} y ⟶ ForgetEnrichment.of SSet.{u+1} z) :
      modelMap (r ≫ s) = modelMap r ≫ modelMap s := by
    simp only [modelMap, Functor.map_comp]
  let : Fibration (modelMap (m ≫ n)) := (fibration_iff _).2 ((hmo m n).symm ▸
    (fibrations V).comp_mem _ _ ((fibration_iff _).1 (inferInstanceAs (Fibration (modelMap m))))
      ((fibration_iff _).1 (inferInstanceAs (Fibration (modelMap n)))))
  let : Fibration (modelMap (ja ≫ (m ≫ n))) := (fibration_iff _).2
    ((hmo ja (m ≫ n)).symm ▸ (fibrations V).comp_mem _ _
      ((fibration_iff _).1 (inferInstanceAs (Fibration (modelMap ja))))
      ((fibration_iff _).1 (inferInstanceAs (Fibration (modelMap (m ≫ n))))))
  let r : (fibrationObject (modelMap (ja ≫ (m ≫ n)))).val ⟶
      (fibrationObject (modelMap (m ≫ n))).val :=
    Over.homMk (modelMap ja) (hmo _ _).symm
  have hcomp := hmo m n
  have hcomp' : modelMap (ja ≫ (m ≫ n)) = f ≫ modelMap m ≫ modelMap n := by
    rw [hmo, hja, hcomp]
  have hval : (fibrationObject (modelMap (ja ≫ (m ≫ n)))).val =
      (universalSource (modelMap m) (modelMap n) i).val := congrArg Over.mk hcomp'
  have htgt : (fibrationObject (modelMap (m ≫ n))).val =
      (preBoundaryObj (modelMap m) (modelMap n)).val := congrArg Over.mk hcomp
  have he := strictSliceNerveEdge_congr r (universalLast (modelMap m) (modelMap n) i) hval htgt
    (heq_of_eq hja)
  have ha' : fibrationObject (modelMap ja) = A := Subtype.ext (congrArg Over.mk hja)
  have hchart : pointClass (sliceVertex A) ≫ ambientSliceChart a =
      pointClass (overcategoryVertex (ambientEdge ja)) := by
    rw [SSet.const_comp]
    exact congrArg pointClass ((congrArg (fun A' ↦ (ambientSliceChart a).app _ (sliceVertex A'))
      ha'.symm).trans (ambientSliceChart_fibrationVertex ja))
  rw [← he, hchart, pointLeg_overcategoryVertex]
  exact ambientSliceChart_triangleProjection ja (m ≫ n)

private def firstTriangleEdge {C : SSet.{u}} (T : (Δ[2] : SSet.{u}) ⟶ C)
    {x y : C _⦋0⦌} (e : Edge x y) (h : stdSimplex.δ (0 : Fin 3) ≫ T = edgeMap e) :
    Edge (C.δ (1 : Fin 2) (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ T))) x := by
  refine ⟨SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ T), rfl, ?_⟩
  change C.δ (0 : Fin 2) (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ T)) = x
  have hh : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ _) ≫ stdSimplex.δ (2 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
    simp only [CosimplicialObject.δ, ← CategoryTheory.Functor.map_comp]
    congr 1
    decide
  rw [← stdSimplex.yonedaEquiv_δ_comp, reassoc_of% hh, h, e.δ_one_yonedaEquiv_symm,
    SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_const]

set_option maxHeartbeats 1800000 in
/-- The actual strict probe and the fixed lift in the original iterated slice
give the two literal first edges. The first and last cylinders use the same
middle side from the comparison tetrahedra. -/
theorem CommonKanTriangle.exists_originalHemisphereFirstEdgeCylinder
    {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (R : CommonKanTriangle f g h) (σ : Edge.CompStruct f g h) (i : ℕ)
    (F : simplicialOvercategory (edgeEndpointPoint (edgeMap R.jX) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (edgeMap R.jX) 0))
    (hF : (slicePullbackCorrespondence (edgeMap R.jX)).IsAssociatedRight F)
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
    exact (fibration_iff _).2 ((fibrations V).comp_mem _ _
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
  obtain ⟨Q, hQ₀, hQ₁, hQr, hQl⟩ := exists_replacementSquare_atPoint
    spaces_arrowTarget_isCartesianFibration R.jX R.jXEquivalence F hF b
  obtain ⟨j, d, hj, ⟨A₁⟩, ⟨A₀⟩⟩ := exists_firstEdgeComparisons_of_square π
    ((isRightFibration_iff_rightFibrations π).1 (isRightFibration_simplicialOvercategoryProjection _))
    u₁ u₀ l Q (hQ₀.trans hu₁.symm) (hQ₁.trans hu₀.symm) (hQr.trans hl.symm) hQl
  obtain ⟨U, W, hUW, hU₀, hU₁, hW₀, hW₁⟩ := exists_comparisonCylinders A₁ A₀ H₁ H₀ hj
    (sliceTriangleSide_isIso c R.jXEquivalence) (sliceTriangleSide_isIso R.right R.jYEquivalence)
  exact ⟨U, W, hUW, hU₀.trans (Equiv.symm_apply_apply _ _),
    hU₁.trans (Equiv.symm_apply_apply _ _), hW₀.trans hT₀.symm, hW₁.trans hT₁.symm⟩

set_option maxHeartbeats 1700000 in
/-- The simultaneous lower and sphere transport at the strict point uses
the cylinders supplied by the original comparison, with the prescribed
identity as its final last vertex. -/
theorem CommonKanTriangle.exists_originalHemisphereFatTransport
    {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (R : CommonKanTriangle f g h) (σ : Edge.CompStruct f g h) (i : ℕ)
    (F : simplicialOvercategory (edgeEndpointPoint (edgeMap R.jX) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (edgeMap R.jX) 0))
    (hF : (slicePullbackCorrespondence (edgeMap R.jX)).IsAssociatedRight F)
    (J' : nerve (modelObject R.X) ⟶ boundarySlice (triangleEdgeInSlice σ))
    (hJ' : J' ≫ triangleBoundaryProjection σ = ambientSliceChart R.X ≫ typedSlicePullback R.jX F) :
    let : Fibration (modelMap R.p) := R.pFibration
    let : Fibration (modelMap R.q) := R.qFibration
    let e := triangleEdgeInSlice σ
    let a := strictChartVertex J' (strictHemisphereSource (modelMap R.p) (modelMap R.q) i)
    ∃ s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e i,
      let lower := s.left ≫ fatSourceUnbased e i ≫ fatSourceLower e i
      let sphere := s.left ≫ fatSourceUnbased e i ≫ fatSourceSphere e i
      lower ≫ fatCylinderEvaluation e (SSet.const (boundaryLastVertex i) ≫ equatorLower i) =
        pointClass a ≫ fatBoundaryBaseMap e ∧
      (s ≫ fatHemisphereRestrictionInSlice e i).left ≫ fatTargetUnbased e i ≫ fatTargetEquator e i =
        lower ≫ fatCylinderRestrict e (equatorLower i) ∧
      (s ≫ fatHemisphereRestrictionInSlice e i).left ≫ fatTargetUnbased e i ≫ fatTargetUpper e i =
        sphere ≫ sphereUp (y := overcategoryVertex g) i := by
  dsimp only
  let : Fibration (modelMap R.p) := R.pFibration
  let : Fibration (modelMap R.q) := R.qFibration
  let p := modelMap R.p
  let q := modelMap R.q
  let CZ := ambientSliceChart R.Z ≫ eqToHom (congrArg (pointSlice spaces.{u}) R.target)
  let e₀ := chartArrow CZ (strictSliceNerveEdge (boundaryChartMap p q))
  let e := triangleEdgeInSlice σ
  let a := strictChartVertex J' (strictHemisphereSource p q i)
  obtain ⟨_, s₀, a₀, _, heval, hprism⟩ := exists_strictHemisphereIdentityFatSource p q CZ i
  have ha₀ : strictHemisphereLastPoint p q i CZ a₀ := by
    unfold strictHemisphereLastPoint
    dsimp only
    rw [← heval]
    exact hprism
  obtain ⟨U, W, hUW, hU₀, hU₁, hW₀, hW₁⟩ :=
    R.exists_originalHemisphereFirstEdgeCylinder σ i F hF J' hJ' a₀ ha₀
  obtain ⟨cylinder, hL, hL₀, hL₁⟩ := exists_fatLastVertexTransport U W hUW
    (nativeLastTriangle e₀ a₀) (nativeLastTriangle e a) hU₀ hU₁ hW₀ hW₁
  have h₀ := fatBoundaryBaseMap_identity_triangle e₀ a₀
  have h₁ := fatBoundaryBaseMap_identity_triangle e a
  obtain ⟨_, _, s, _, _, _, _, _, _, hlower, hequator, hupper⟩ :=
    exists_fatHemisphereTransport_atIdentity e₀ e i s₀ a W
      (hW₀.trans h₀.1) (hW₁.trans h₁.1) cylinder hL
      (hL₀.trans (h₀.2.trans (by rw [heval]))) (hL₁.trans h₁.2)
  exact ⟨s, hlower, hequator, hupper⟩

end AmbientChart

end

end HigherToposTheory.RelativeHomotopyBoundary
