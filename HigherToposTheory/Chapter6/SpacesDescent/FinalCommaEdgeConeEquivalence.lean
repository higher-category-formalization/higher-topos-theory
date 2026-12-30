module

public import HigherToposTheory.Chapter5.DiagramSliceConeFiberComparison
public import HigherToposTheory.Chapter6.SpacesDescent.StrictTriangleOverEdge
public import HigherToposTheory.Chapter2.CartesianFiberSequences

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories KanHomotopyCategory
open HigherToposTheory.DiagramSliceAdjunction
open HigherToposTheory.IntervalCorrespondence (intervalFace)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

private theorem restrict_congr {A B C : SSet.{u}} {p : B ⟶ C} {r : A ⟶ C}
    {f g : A ⟶ B} (e : f = g) (hf : f ≫ p = r) (hg : g ≫ p = r) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialOvercategoryFiberRestrict f hf x = simplicialOvercategoryFiberRestrict g hg x := by
  subst g
  rfl

private theorem restrict_edgeCylinder_face {D : SSet.{u}} {a b : (Δ[0] : SSet.{u}) ⟶ D}
    (h : SSet.Homotopy a b) (e : (Δ[1] : SSet.{u}) ⟶ D) (he : h.h = snd (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫ e)
    (j : Fin 2) {r : (Δ[0] : SSet.{u}) ⟶ D} (hr : intervalFace (Δ[0] : SSet.{u}) j ≫ h.h = r)
    (hδ : stdSimplex.δ j.rev ≫ e = r) (y : (Δ[0] : SSet.{u}) ⟶ D) :
    simplicialOvercategoryFiberRestrict (snd (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u})) he.symm y ≫
      simplicialOvercategoryFiberRestrict (intervalFace (Δ[0] : SSet.{u}) j) hr y =
    simplicialOvercategoryFiberRestrict (stdSimplex.δ j.rev) hδ y := by
  rw [simplicialOvercategoryFiberRestrict_comp]
  apply restrict_congr _ _ hδ
  fin_cases j
  · exact (SSet.ι₀_snd (Δ[0] : SSet.{u})).trans SSet.stdSimplex.δ_one_eq_const.symm
  · exact (SSet.ι₁_snd (Δ[0] : SSet.{u})).trans SSet.stdSimplex.δ_zero_eq_const.symm

/-- An actual edge selected by a final vertex of the thin right comma induces
an equivalence on cones at each fixed source apex. -/
public theorem isIso_coneMap_of_thinFinalArrow {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (F : C ⟶ D) (p : (Δ[0] : SSet.{u}) ⟶ D) (x : C _⦋0⦌)
    (z : (pullback (leftJoinExtensionsProjection p) F) _⦋0⦌)
    (hz : IsFinal (pullback (leftJoinExtensionsProjection p) F) z) :
    let r := pullback.fst (leftJoinExtensionsProjection p) F
    let s := pullback.snd (leftJoinExtensionsProjection p) F
    let a : (Δ[0] : SSet.{u}) ⟶ C := SSet.const z ≫ s
    let e := (HigherToposTheory.simplicialJoinStdIso 0 0).inv ≫ overcategoryConeDiagram p (r.app (op ⦋0⦌) z)
    let y : D _⦋0⦌ := F.app (op ⦋0⦌) x
    ∀ (h : SSet.Homotopy (a ≫ F) p), h.h = snd (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫ e → ∀ t : Postcomposition h,
      IsIso (classOf (X := kanOvercategoryApexFiber a x) (Y := kanOvercategoryApexFiber p y)
        (overcategoryApexFiberChange a x (𝟙 (Δ[0] : SSet.{u})) F (Category.id_comp _) ≫
          vertexFiberMap _ _ t.functor t.functor_projection (SSet.const y))) := by
  intro r s a e y h he t
  let X := pullback (leftJoinExtensionsProjection p) F
  let v : (Δ[0] : SSet.{u}) ⟶ X := SSet.const z
  have hs : rightFibrations s := rightFibrations.pullback_snd _ _ (rightFibrations_leftJoinExtensionsProjection p)
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : InnerFibration s := (innerFibration_iff _).2 (rightFibrations_le_innerFibrations _ hs)
  let : X.Quasicategory := quasicategory_of_innerFibration s
  let T : KanHomotopyCategory.{u} := ⟨pullback (leftJoinExtensionsProjection v ≫ s) (SSet.const x),
    kanComplex_pullback_of_rightFibrations _
      (rightFibrations.comp_mem _ _ (rightFibrations_leftJoinExtensionsProjection v) hs) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)⟩
  let A := kanOvercategoryApexFiber a x
  let B := kanOvercategoryApexFiber (a ≫ F) y
  let E := kanOvercategoryApexFiber h.h y
  let D' := kanOvercategoryApexFiber p y
  let ypt : (Δ[0] : SSet.{u}) ⟶ D := SSet.const y
  let A₀ := rightFibrationSlicePostcompFiberMap s z x ≫ (simplicialOvercategoryPullbackIsoShared a (SSet.const x)).inv
  let A₁ := (rightFibrationSliceFiberMap s z x ≫
    (pullbackLeftPullbackSndIso (leftJoinExtensionsProjection p) F (SSet.const x)).hom ≫
    (pullback.congrHom rfl (SSet.const_comp x F)).hom) ≫ (simplicialOvercategoryPullbackIsoShared p ypt).inv
  let f := overcategoryApexFiberChange a x (𝟙 (Δ[0] : SSet.{u})) F (Category.id_comp (a ≫ F))
  let g := vertexFiberMap _ _ t.functor t.functor_projection ypt
  obtain ⟨h₁, h₀, k, hLeft, hRight⟩ := exists_thinCommaEdgeApexSpan F p x z
  let k' : T.obj ⟶ E.obj := k ≫ simplicialOvercategoryFiberRestrict (snd (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u})) he.symm ypt
  let r₀ := simplicialOvercategoryFiberRestrict (intervalFace (Δ[0] : SSet.{u}) 0) h.h₀ ypt
  let r₁ := simplicialOvercategoryFiberRestrict (intervalFace (Δ[0] : SSet.{u}) 1) h.h₁ ypt
  have hl : k' ≫ r₀ = A₀ ≫ f := by
    have he₀ := restrict_edgeCylinder_face h e he 0 h.h₀ ((edgeEndpointPoint_zero e).symm.trans h₀.symm) ypt
    exact (Category.assoc k _ r₀).trans ((congrArg (k ≫ ·) he₀).trans hLeft)
  have hr : k' ≫ r₁ = A₁ := by
    have he₁ := restrict_edgeCylinder_face h e he 1 h.h₁ ((edgeEndpointPoint_one e).symm.trans h₁.symm) ypt
    exact (Category.assoc k _ r₁).trans ((congrArg (k ≫ ·) he₁).trans hRight)
  let M := (monomorphisms SSet.{u}).rlp
  have hA₀ : M A₀ := M.comp_mem _ _ (rlp_rightFibrationSlicePostcompFiberMap s hs z x) (rlp_of_isIso _ _)
  have hA₁ : M A₁ := by
    have ht := (isFinal_iff_rlp_rightFibrationSliceFiberMap s z).1 hz x
    exact M.comp_mem _ _ (M.comp_mem _ _ ht (rlp_of_isIso _ _)) (rlp_of_isIso _ _)
  let α : T ⟶ A := classOf A₀
  let β : T ⟶ D' := classOf A₁
  let κ : T ⟶ E := classOf k'
  let μ : A ⟶ B := classOf f
  let ν : B ⟶ D' := classOf g
  let ρ₀ : E ⟶ B := classOf r₀
  let ρ₁ : E ⟶ D' := classOf r₁
  let : IsIso α := (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := T) (Y := A) A₀).2
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms A₀ hA₀)
  let : IsIso β := (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := T) (Y := D') A₁).2
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms A₁ hA₁)
  obtain ⟨hρ, hν⟩ : ∃ _ : IsIso ρ₀, ν = inv ρ₀ ≫ ρ₁ := t.fixedApex_cylinderSpan y
  have hL : κ ≫ ρ₀ = α ≫ μ := congrArg (classOf (X := T) (Y := B)) hl
  have hR : κ ≫ ρ₁ = β := congrArg (classOf (X := T) (Y := D')) hr
  let : IsIso (α ≫ μ ≫ ν) := by
    rw [hν, ← Category.assoc α μ, ← hL, Category.assoc, IsIso.hom_inv_id_assoc, hR]
    exact ‹IsIso β›
  change IsIso (classOf (X := A) (Y := D') (f ≫ g))
  rw [classOf_comp (Y := B)]
  exact IsIso.of_isIso_comp_left α (μ ≫ ν)

end

end HigherToposTheory
