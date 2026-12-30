module

public import HigherToposTheory.Chapter2.OrdinaryCoherentBase
public import HigherToposTheory.Chapter7.LeftAdjointableReflections
public import HigherToposTheory.Chapter7.ProperGeometricMorphismStability
public import HigherToposTheory.Chapter7.ProperGeometricMorphisms

import all HigherToposTheory.Chapter3.CatInfinityTriangles
import all HigherToposTheory.Chapter4.IdempotentCoherence
import all HigherToposTheory.Chapter7.LeftAdjointableReflections
import all HigherToposTheory.Chapter7.LeftAdjointableSquares
import all HigherToposTheory.Chapter7.ProperGeometricMorphisms

/-!
# Coherence of `toposSquareIso` under 3-simplices and horizontal prisms in `rTop`

This module establishes the 2-categorical coherence of the homotopy-category comparison
isomorphisms `ProperGeometricMorphisms.toposSquareIso` extracted from squares in
`ProperGeometricMorphisms.rTop.{u}`:

1. **Mate algebra for horizontal conjugation and cancellation**:
   - `pushPullTransform_conj_horizontal`, `isLeftAdjointable_conj_horizontal_iff`: conjugating a
     square of ordinary categories along natural isomorphisms of its horizontal functors preserves
     left adjointability.
   - `isLeftAdjointable_of_paste_vertical_of_isEquivalence_right`: if a vertically pasted square
     `(q'₁ ⋙ q'₂) ⋙ r ≅ p' ⋙ (q₁ ⋙ q₂)` is left adjointable, `q₁` and `q'₁` admit left adjoints,
     and `q₂`, `q'₂` are equivalences, then the first square `q'₁ ⋙ p ≅ p' ⋙ q₁` is left
     adjointable.
2. **Strict ordinary squares in `rTop.{u}`**:
   - `toposSquareIso_of_ordinary`: if a square `σ : Δ[1] ⊗ Δ[1] ⟶ rTop.{u}` has `σ ≫ rTop.ι`
     factoring through `ordinaryToSimplicialNerve`, then `toposSquareIso σ = strictSquareIso w`.
3. **Horizontal prism coherence for `P : Δ[2] ⊗ Δ[1] ⟶ rTop.{u}`**:
   - Using the tetrahedral boundary-square criterion
     `exists_nerveTetrahedron_iff_coherentNerveTetrahedronCommutes` of `IdempotentCoherence`,
     every 3-simplex in `largeCatInfinity.{u}` induces a commuting square of `natIsoOfTwoSimplex`
     natural isomorphisms on homotopy categories.
   - Combining the three 3-simplices of `Δ[2] ⊗ Δ[1]` yields:
     - `isLeftAdjointableToposSquare_outer_of_left_right`: if the left and right squares of `P`
       are left adjointable, so is the outer square.
     - `isLeftAdjointableToposSquare_left_of_outer_right_equiv`: if the outer square of `P` is
       left adjointable and the right square has horizontal equivalences, then the left square is
       left adjointable.
4. **Vertical prism coherence for `P : Δ[1] ⊗ Δ[2] ⟶ rTop.{u}`**:
   - Precomposing with the braiding `Δ[2] ⊗ Δ[1] ≅ Δ[1] ⊗ Δ[2]` turns a vertical prism into a
     horizontal one. The three squares of `P` are then the transposes of the three squares of the
     horizontal prism, and the pasting equation of the horizontal prism, inverted, is the vertical
     pasting equation for the comparison isomorphisms of `P`.
   - `isCoherentToposPrism`: every prism `P` is coherent (`IsCoherentToposPrism P`), with the
     shared corners matched by identity functors and the vertical edges matched by the comparison
     isomorphisms of the two vertical 2-simplices of `P`.
   - `toposPrismCoherence`: the hypothesis `ToposPrismCoherence` of
     `ProperGeometricMorphisms.isProperGeometricMorphism_comp` holds.
   - `isProperGeometricMorphism_comp_of_hasCompositionGrids`: HTT Proposition 7.3.1.6(4) with the
     grid input `HasCompositionGrids p q` as its only remaining hypothesis.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
  (leftCylinderEndpoint)
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.CoherentNerveBoundaryFillers
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.ToposSquareCoherence

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Mate Algebra for Horizontal Conjugation and Cancellation -/

section MateAlgebra

variable {C' D' C D E' E : Type*}
  [Category* C'] [Category* D'] [Category* C] [Category* D] [Category* E'] [Category* E]

/-- Conjugating a square `η : q' ⋙ p ≅ p' ⋙ q` along natural isomorphisms `τ' : q'₂ ≅ q'` and
`τ : q₂ ≅ q` of its horizontal functors leaves the push-pull transformation unchanged for the
transported adjunctions `adj.ofNatIsoRight τ.symm` and `adj'.ofNatIsoRight τ'.symm`. -/
theorem pushPullTransform_conj_horizontal
    {p' : C' ⥤ C} {p : D' ⥤ D} {q' q'₂ : C' ⥤ D'} {q q₂ : C ⥤ D}
    {qL : D ⥤ C} {q'L : D' ⥤ C'} (adj : qL ⊣ q) (adj' : q'L ⊣ q')
    (τ' : q'₂ ≅ q') (τ : q₂ ≅ q) (η : q' ⋙ p ≅ p' ⋙ q) :
    pushPullTransform (adj.ofNatIsoRight τ.symm) (adj'.ofNatIsoRight τ'.symm)
        (Functor.isoWhiskerRight τ' p ≪≫ η ≪≫ Functor.isoWhiskerLeft p' τ.symm).hom =
      pushPullTransform adj adj' η.hom := by
  ext X
  simp only [pushPullTransform_app, Adjunction.ofNatIsoRight, Iso.trans_hom, Iso.symm_hom,
    Iso.symm_inv, NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.map_comp, Category.assoc]
  rw [← Category.assoc (qL.map (p.map (τ'.inv.app _))), ← qL.map_comp, ← p.map_comp,
    Iso.inv_hom_id_app, p.map_id, qL.map_id, Category.id_comp,
    ← Category.assoc (qL.map (τ.inv.app _)), ← qL.map_comp, Iso.inv_hom_id_app, qL.map_id,
    Category.id_comp]

/-- Left adjointability is invariant under conjugating a square along natural isomorphisms of its
horizontal functors. -/
theorem isLeftAdjointable_conj_horizontal_iff
    {p' : C' ⥤ C} {p : D' ⥤ D} {q' q'₂ : C' ⥤ D'} {q q₂ : C ⥤ D}
    (τ' : q'₂ ≅ q') (τ : q₂ ≅ q) (η : q' ⋙ p ≅ p' ⋙ q) :
    IsLeftAdjointable (Functor.isoWhiskerRight τ' p ≪≫ η ≪≫ Functor.isoWhiskerLeft p' τ.symm) ↔
      IsLeftAdjointable η := by
  constructor
  · rintro ⟨qL, q'L, adj₂, adj'₂, hIso⟩
    refine ⟨qL, q'L, adj₂.ofNatIsoRight τ, adj'₂.ofNatIsoRight τ', ?_⟩
    have hEq := pushPullTransform_conj_horizontal (adj₂.ofNatIsoRight τ) (adj'₂.ofNatIsoRight τ')
      τ' τ η
    have hadj : (adj₂.ofNatIsoRight τ).ofNatIsoRight τ.symm = adj₂ := by
      ext X; simp [Adjunction.ofNatIsoRight]
    have hadj' : (adj'₂.ofNatIsoRight τ').ofNatIsoRight τ'.symm = adj'₂ := by
      ext X; simp [Adjunction.ofNatIsoRight]
    rw [hadj, hadj'] at hEq
    rwa [← hEq]
  · rintro ⟨qL, q'L, adj, adj', hIso⟩
    refine ⟨qL, q'L, adj.ofNatIsoRight τ.symm, adj'.ofNatIsoRight τ'.symm, ?_⟩
    rw [pushPullTransform_conj_horizontal]
    exact hIso

/-- Cancellation for vertical pasting of squares (`isLeftAdjointable_paste_vertical`): if the pasted
square `(q'₁ ⋙ q'₂) ⋙ r ≅ p' ⋙ (q₁ ⋙ q₂)` is left adjointable, `q₁` and `q'₁` admit left
adjoints, and `q₂`, `q'₂` are equivalences, then the first square `q'₁ ⋙ p ≅ p' ⋙ q₁` is left
adjointable. -/
theorem isLeftAdjointable_of_paste_vertical_of_isEquivalence_right
    {p' : C' ⥤ C} {p : D' ⥤ D} {r : E' ⥤ E}
    {q'₁ : C' ⥤ D'} {q'₂ : D' ⥤ E'} {q₁ : C ⥤ D} {q₂ : D ⥤ E}
    [q₂.IsEquivalence] [q'₂.IsEquivalence]
    {q₁L : D ⥤ C} {q'₁L : D' ⥤ C'} (adj₁ : q₁L ⊣ q₁) (adj'₁ : q'₁L ⊣ q'₁)
    (η₁ : q'₁ ⋙ p ≅ p' ⋙ q₁) (η₂ : q'₂ ⋙ r ≅ p ⋙ q₂)
    (hPaste : IsLeftAdjointable
      (Functor.associator q'₁ q'₂ r ≪≫
        Functor.isoWhiskerLeft q'₁ η₂ ≪≫
        (Functor.associator q'₁ p q₂).symm ≪≫
        Functor.isoWhiskerRight η₁ q₂ ≪≫
        Functor.associator p' q₁ q₂)) :
    IsLeftAdjointable η₁ := by
  let e₂ := q₂.asEquivalence
  let e'₂ := q'₂.asEquivalence
  let adj₂ := e₂.symm.toAdjunction
  let adj'₂ := e'₂.symm.toAdjunction
  have hIso₂ : IsIso (pushPullTransform adj₂ adj'₂ η₂.hom) :=
    (isLeftAdjointable_iff_isIso_pushPullTransform adj₂ adj'₂ η₂).1
      (isLeftAdjointable_of_isEquivalence η₂)
  have hIsoP : IsIso (pushPullTransform (adj₂.comp adj₁) (adj'₂.comp adj'₁)
      (Functor.associator q'₁ q'₂ r ≪≫
        Functor.isoWhiskerLeft q'₁ η₂ ≪≫
        (Functor.associator q'₁ p q₂).symm ≪≫
        Functor.isoWhiskerRight η₁ q₂ ≪≫
        Functor.associator p' q₁ q₂).hom) :=
    (isLeftAdjointable_iff_isIso_pushPullTransform (adj₂.comp adj₁) (adj'₂.comp adj'₁) _).1 hPaste
  have hComp : pushPullTransform (adj₂.comp adj₁) (adj'₂.comp adj'₁)
      (Functor.associator q'₁ q'₂ r ≪≫
        Functor.isoWhiskerLeft q'₁ η₂ ≪≫
        (Functor.associator q'₁ p q₂).symm ≪≫
        Functor.isoWhiskerRight η₁ q₂ ≪≫
        Functor.associator p' q₁ q₂).hom =
      (Functor.associator r e₂.symm.functor q₁L).inv ≫
        Functor.whiskerRight (pushPullTransform adj₂ adj'₂ η₂.hom) q₁L ≫
        (Functor.associator e'₂.symm.functor p q₁L).hom ≫
        Functor.whiskerLeft e'₂.symm.functor (pushPullTransform adj₁ adj'₁ η₁.hom) ≫
        (Functor.associator e'₂.symm.functor q'₁L p').inv := by
    ext X
    apply ((adj₂.comp adj₁).homEquiv (r.obj X) (p'.obj ((e'₂.symm.functor ⋙ q'₁L).obj X))).injective
    rw [adj_homEquiv_pushPullTransform]
    simp only [NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.id_comp, Category.comp_id,
      Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom]
    rw [Adjunction.comp_homEquiv]
    dsimp only [Equiv.trans_apply, Functor.comp_obj]
    erw [Category.id_comp]
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
    rw [adj_homEquiv_pushPullTransform, adj_homEquiv_pushPullTransform]
    simp only [Adjunction.comp_unit_app, Functor.map_comp, Category.assoc]
    have hnat := η₂.hom.naturality (adj'₁.unit.app (e'₂.symm.functor.obj X))
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj] at hnat
    dsimp only [e₂, e'₂, Equivalence.symm_inverse, Functor.asEquivalence_functor]
    rw [← Category.assoc (r.map (q'₂.map _)), hnat, Category.assoc]
  rw [hComp] at hIsoP
  have hIsoWhisk : IsIso (Functor.whiskerLeft e'₂.symm.functor (pushPullTransform adj₁ adj'₁ η₁.hom)) := by
    have h1 : IsIso ((Functor.associator r e₂.symm.functor q₁L).inv ≫
        Functor.whiskerRight (pushPullTransform adj₂ adj'₂ η₂.hom) q₁L ≫
        (Functor.associator e'₂.symm.functor p q₁L).hom) := inferInstance
    have h2 : IsIso (Functor.whiskerLeft e'₂.symm.functor (pushPullTransform adj₁ adj'₁ η₁.hom) ≫
        (Functor.associator e'₂.symm.functor q'₁L p').inv) := by
      have hIso12 : IsIso (((Functor.associator r e₂.symm.functor q₁L).inv ≫
          Functor.whiskerRight (pushPullTransform adj₂ adj'₂ η₂.hom) q₁L ≫
          (Functor.associator e'₂.symm.functor p q₁L).hom) ≫
          (Functor.whiskerLeft e'₂.symm.functor (pushPullTransform adj₁ adj'₁ η₁.hom) ≫
            (Functor.associator e'₂.symm.functor q'₁L p').inv)) := by
        simpa only [Category.assoc] using hIsoP
      exact IsIso.of_isIso_comp_left ((Functor.associator r e₂.symm.functor q₁L).inv ≫
        Functor.whiskerRight (pushPullTransform adj₂ adj'₂ η₂.hom) q₁L ≫
        (Functor.associator e'₂.symm.functor p q₁L).hom) _
    exact IsIso.of_isIso_comp_right _ (Functor.associator e'₂.symm.functor q'₁L p').inv
  rw [isLeftAdjointable_iff_isIso_pushPullTransform adj₁ adj'₁]
  rw [NatTrans.isIso_iff_isIso_app]
  intro Y
  have hApp : IsIso ((pushPullTransform adj₁ adj'₁ η₁.hom).app (e'₂.inverse.obj (q'₂.obj Y))) :=
    (NatTrans.isIso_iff_isIso_app _).1 hIsoWhisk (q'₂.obj Y)
  have hNat := (pushPullTransform adj₁ adj'₁ η₁.hom).naturality (e'₂.unitIso.hom.app Y)
  dsimp only [Functor.id_obj, Functor.comp_obj, e'₂, Functor.asEquivalence_functor] at hNat
  have hEq : (pushPullTransform adj₁ adj'₁ η₁.hom).app Y =
      (p ⋙ q₁L).map (e'₂.unitIso.hom.app Y) ≫
        (pushPullTransform adj₁ adj'₁ η₁.hom).app (e'₂.inverse.obj (q'₂.obj Y)) ≫
        (q'₁L ⋙ p').map (e'₂.unitIso.inv.app Y) := by
    rw [← Category.assoc, hNat, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app]
    simp
  rw [hEq]
  infer_instance

end MateAlgebra

/-! ### Section 2: Functoriality and Whiskering of `natIsoOfFunSpaceEdge` -/

section FunSpaceEdge

private abbrev funSpaceVert (C D : SmallQuasicategory.{u + 1}) (h : C.1 ⟶ D.1) :
    (catInfinity.funSpace C D) _⦋0⦌ :=
  SSet.unitHomEquiv (catInfinity.funSpace C D)
    (curry' ((SSet.uliftFunctor.{u + 2, u + 1}).map h))

private theorem ev_app_funSpaceVert {C D : SmallQuasicategory.{u + 1}}
    (h : C.1 ⟶ D.1) (x : C.1 _⦋0⦌) :
    (evalAtVertex (ULift.up x) (catInfinity.lift D)).app (op ⦋0⦌) (funSpaceVert C D h) =
      ULift.up (h.app (op ⦋0⦌) x) := by
  let u : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.funSpace C D :=
    SSet.yonedaEquiv.symm (funSpaceVert C D h)
  have hu : stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u + 2}) ≫ u =
      curry' ((SSet.uliftFunctor.{u + 2, u + 1}).map h) := by
    apply (SSet.unitHomEquiv _).injective
    have hy : SSet.yonedaEquiv u = funSpaceVert C D h := Equiv.apply_symm_apply _ _
    have hpt : (stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u + 2})).app (op ⦋0⦌) PUnit.unit =
        stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
      apply stdSimplex.ext; intro i; exact Subsingleton.elim (α := Fin 1) _ _
    change u.app (op ⦋0⦌) ((stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u + 2})).app (op ⦋0⦌) PUnit.unit) =
      funSpaceVert C D h
    rw [hpt]
    exact hy
  have h1 : SSet.yonedaEquiv (u ≫ evalAtVertex (ULift.up x) (catInfinity.lift D)) =
      ULift.up (h.app (op ⦋0⦌) x) := by
    rw [comp_evalAtVertex]
    have hLift : CartesianMonoidalCategory.lift (SSet.const (ULift.up x)) (𝟙 (Δ[0] : SSet.{u + 2})) =
        SSet.const (ULift.up x) ≫ (ρ_ (catInfinity.lift C)).inv ≫
          (catInfinity.lift C ◁ stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u + 2})) := by
      apply CartesianMonoidalCategory.hom_ext
      · ext ⟨n⟩ y
        apply ULift.ext
        rfl
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hLift, Category.assoc, Category.assoc, ← uncurry_natural_left, hu]
    change SSet.yonedaEquiv (SSet.const (ULift.up x) ≫
      MonoidalClosed.uncurry' (curry' ((SSet.uliftFunctor.{u + 2, u + 1}).map h))) = _
    rw [MonoidalClosed.uncurry'_curry', SSet.const_comp, SSet.yonedaEquiv_const]
    rfl
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h1
  exact h1

private theorem homMk_eq_of_edge_eq {X : SSet.{v}} {a₁ b₁ a₂ b₂ : X _⦋0⦌}
    (e₁ : Edge a₁ b₁) (e₂ : Edge a₂ b₂) (ha : a₁ = a₂) (hb : b₁ = b₂) (he : e₁.edge = e₂.edge) :
    homMk e₁ = eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk e₂ ≫
      eqToHom (congrArg HomotopyCategory.mk hb).symm := by
  subst ha hb
  simp [Edge.ext he]

private theorem natIsoOfULiftHomotopy_hom_app {C D : SmallQuasicategory.{u + 1}} {f g : C.1 ⟶ D.1}
    (H : SSet.Homotopy ((SSet.uliftFunctor.{u + 2, u + 1}).map f)
      ((SSet.uliftFunctor.{u + 2, u + 1}).map g))
    (hH : ∀ x : (catInfinity.lift C) _⦋0⦌,
      IsIso (homMk (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy x)))
    (x : C.1 _⦋0⦌) :
    (natIsoOfULiftHomotopy H hH).hom.app (HomotopyCategory.mk x) =
      (homotopyCategoryULiftDown.{u + 2} D.1).map
        (homMk (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy (ULift.up x))) := by
  unfold natIsoOfULiftHomotopy homotopyNatIsoOfHomotopy
  rfl

private theorem natIsoOfULiftHomotopy_hom_app_of_h_eq {C D : SmallQuasicategory.{u + 1}}
    {h k : C.1 ⟶ D.1}
    (e : Edge (funSpaceVert C D h) (funSpaceVert C D k))
    (H : SSet.Homotopy ((SSet.uliftFunctor.{u + 2, u + 1}).map h)
      ((SSet.uliftFunctor.{u + 2, u + 1}).map k))
    (hH : ∀ x : (catInfinity.lift C) _⦋0⦌,
      IsIso (homMk (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy x)))
    (hEq : H.h = uncurry (SSet.yonedaEquiv.symm e.edge))
    (x : C.1 _⦋0⦌) :
    (natIsoOfULiftHomotopy H hH).hom.app (HomotopyCategory.mk x) =
      eqToHom (congrArg (homotopyCategoryULiftDown.{u + 2} D.1).obj
        (congrArg HomotopyCategory.mk (ev_app_funSpaceVert h x).symm)) ≫
      (homotopyCategoryULiftDown.{u + 2} D.1).map
        (homMk (e.map (evalAtVertex (K := catInfinity.lift C) (ULift.up x) (catInfinity.lift D)))) ≫
      eqToHom (congrArg (homotopyCategoryULiftDown.{u + 2} D.1).obj
        (congrArg HomotopyCategory.mk (ev_app_funSpaceVert k x))) := by
  rw [natIsoOfULiftHomotopy_hom_app]
  have hEdge : (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy (ULift.up x)).edge =
      (e.map (evalAtVertex (K := catInfinity.lift C) (ULift.up x) (catInfinity.lift D))).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    have h1 := simplicialHomotopy_component_yoneda H (ULift.up x : (catInfinity.lift C) _⦋0⦌)
    have h2 := comp_evalAtVertex (K := catInfinity.lift C) (X := catInfinity.lift D)
      (ULift.up x) (SSet.yonedaEquiv.symm e.edge)
    rw [hEq] at h1
    exact h1.trans h2.symm
  have hMk := homMk_eq_of_edge_eq
    (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy (ULift.up x))
    (e.map (evalAtVertex (K := catInfinity.lift C) (ULift.up x) (catInfinity.lift D)))
    (ev_app_funSpaceVert h x).symm (ev_app_funSpaceVert k x).symm hEdge
  have hApp := congrArg (homotopyCategoryULiftDown.{u + 2} D.1).map hMk
  simp only [Functor.map_comp, eqToHom_map] at hApp
  exact hApp

private theorem natIsoOfFunSpaceEdge_hom_app {C D : SmallQuasicategory.{u + 1}} {h k : C.1 ⟶ D.1}
    (e : Edge (funSpaceVert C D h) (funSpaceVert C D k)) (he : IsIso (homMk e))
    (x : C.1 _⦋0⦌) :
    (natIsoOfFunSpaceEdge e he).hom.app (HomotopyCategory.mk x) =
      eqToHom (congrArg (homotopyCategoryULiftDown.{u + 2} D.1).obj
        (congrArg HomotopyCategory.mk (ev_app_funSpaceVert h x).symm)) ≫
      (homotopyCategoryULiftDown.{u + 2} D.1).map
        (homMk (e.map (evalAtVertex (K := catInfinity.lift C) (ULift.up x) (catInfinity.lift D)))) ≫
      eqToHom (congrArg (homotopyCategoryULiftDown.{u + 2} D.1).obj
        (congrArg HomotopyCategory.mk (ev_app_funSpaceVert k x))) := by
  unfold natIsoOfFunSpaceEdge
  exact natIsoOfULiftHomotopy_hom_app_of_h_eq e _ _ rfl x

private theorem natIsoOfFunSpaceEdge_eq_of_homMk_eq {C D : SmallQuasicategory.{u + 1}}
    {h k : C.1 ⟶ D.1}
    {e₁ e₂ : Edge (funSpaceVert C D h) (funSpaceVert C D k)}
    (he₁ : IsIso (homMk e₁)) (he₂ : IsIso (homMk e₂))
    (hEq : homMk e₁ = homMk e₂) :
    natIsoOfFunSpaceEdge e₁ he₁ = natIsoOfFunSpaceEdge e₂ he₂ := by
  ext x
  induction x using HomotopyCategory.rec with | mk x =>
  rw [natIsoOfFunSpaceEdge_hom_app, natIsoOfFunSpaceEdge_hom_app]
  have hMap : homMk (e₁.map (evalAtVertex (K := catInfinity.lift C) (ULift.up x) (catInfinity.lift D))) =
      homMk (e₂.map (evalAtVertex (K := catInfinity.lift C) (ULift.up x) (catInfinity.lift D))) := by
    rw [← mapHomotopyCategory_map_homMk, ← mapHomotopyCategory_map_homMk, hEq]
  rw [hMap]

private theorem natIsoOfFunSpaceEdge_id {C D : SmallQuasicategory.{u + 1}} (h : C.1 ⟶ D.1)
    (he : IsIso (homMk (Edge.id (funSpaceVert C D h)))) :
    natIsoOfFunSpaceEdge (Edge.id (funSpaceVert C D h)) he =
      Iso.refl (mapHomotopyCategory h) := by
  ext x
  induction x using HomotopyCategory.rec with | mk x =>
  rw [natIsoOfFunSpaceEdge_hom_app]
  have hId : homMk ((Edge.id (funSpaceVert C D h)).map
      (evalAtVertex (K := catInfinity.lift C) (ULift.up x) (catInfinity.lift D))) =
      𝟙 (HomotopyCategory.mk ((evalAtVertex (K := catInfinity.lift C) (ULift.up x) (catInfinity.lift D)).app (op ⦋0⦌)
        (funSpaceVert C D h))) := by
    rw [← HomotopyCategory.homMk_id]
    congr 1
    apply Edge.ext
    change (evalAtVertex (K := catInfinity.lift C) (ULift.up x) (catInfinity.lift D)).app (op ⦋1⦌)
        ((catInfinity.funSpace C D).σ 0 (funSpaceVert C D h)) =
      (catInfinity.lift D).σ 0
        ((evalAtVertex (K := catInfinity.lift C) (ULift.up x) (catInfinity.lift D)).app (op ⦋0⦌) (funSpaceVert C D h))
    exact ConcreteCategory.congr_hom
      ((evalAtVertex (K := catInfinity.lift C) (ULift.up x) (catInfinity.lift D)).naturality
        (SimplexCategory.σ (0 : Fin 1)).op) (funSpaceVert C D h)
  rw [hId, (homotopyCategoryULiftDown.{u + 2} D.1).map_id, Category.id_comp, eqToHom_trans,
    eqToHom_refl]
  rfl

/-- Canonical natural isomorphism `mapHomotopyCategory h ≅ mapHomotopyCategory k` extracted from an
edge in the enriched hom Kan complex `C ⟶[SSet.{u + 2}] D`. -/
private def natIsoOfHomEdge {C D : SmallQuasicategory.{u + 1}} {h k : C.1 ⟶ D.1}
    (e' : Edge ((catInfinity.homVertexEquiv.{u + 1} C D).symm h)
               ((catInfinity.homVertexEquiv.{u + 1} C D).symm k)) :
    mapHomotopyCategory h ≅ mapHomotopyCategory k :=
  let hv (f : C.1 ⟶ D.1) : (catInfinity.homInclusion C D).app _
      ((catInfinity.homVertexEquiv C D).symm f) = funSpaceVert C D f := by
    rw [catInfinity.homInclusion_app_vertex, Equiv.apply_symm_apply]
  let e := (e'.map (catInfinity.homInclusion C D)).ofEq (hv h) (hv k)
  let he : IsIso (homMk e) :=
    (catInfinity.edge_mem_range_homInclusion_iff C D e).1 ⟨e'.edge, rfl⟩
  natIsoOfFunSpaceEdge e he

private theorem natIsoOfHomEdge_id {C D : SmallQuasicategory.{u + 1}} (h : C.1 ⟶ D.1) :
    natIsoOfHomEdge (Edge.id ((catInfinity.homVertexEquiv.{u + 1} C D).symm h)) =
      Iso.refl (mapHomotopyCategory h) := by
  unfold natIsoOfHomEdge
  let hv : (catInfinity.homInclusion C D).app _
      ((catInfinity.homVertexEquiv C D).symm h) = funSpaceVert C D h := by
    rw [catInfinity.homInclusion_app_vertex, Equiv.apply_symm_apply]
  have hId : homMk (((Edge.id ((catInfinity.homVertexEquiv.{u + 1} C D).symm h)).map
      (catInfinity.homInclusion C D)).ofEq hv hv) =
      homMk (Edge.id (funSpaceVert C D h)) := by
    congr 1
    apply Edge.ext
    change (catInfinity.homInclusion C D).app (op ⦋1⦌)
        ((C ⟶[SSet.{u + 2}] D).σ 0 ((catInfinity.homVertexEquiv.{u + 1} C D).symm h)) =
      (catInfinity.funSpace C D).σ 0 (funSpaceVert C D h)
    rw [← hv]
    exact (ConcreteCategory.congr_hom
      ((catInfinity.homInclusion C D).naturality (SimplexCategory.σ (0 : Fin 1)).op) _).symm
  exact (natIsoOfFunSpaceEdge_eq_of_homMk_eq _ (by rw [HomotopyCategory.homMk_id]; infer_instance)
    hId).trans (natIsoOfFunSpaceEdge_id h _)

private theorem natIsoOfHomEdge_square {C D : SmallQuasicategory.{u + 1}}
    {h₁ h₂ h₃ h₄ : C.1 ⟶ D.1}
    (e₁ : Edge ((catInfinity.homVertexEquiv.{u + 1} C D).symm h₁)
               ((catInfinity.homVertexEquiv.{u + 1} C D).symm h₂))
    (e₂ : Edge ((catInfinity.homVertexEquiv.{u + 1} C D).symm h₂)
               ((catInfinity.homVertexEquiv.{u + 1} C D).symm h₄))
    (e₃ : Edge ((catInfinity.homVertexEquiv.{u + 1} C D).symm h₁)
               ((catInfinity.homVertexEquiv.{u + 1} C D).symm h₃))
    (e₄ : Edge ((catInfinity.homVertexEquiv.{u + 1} C D).symm h₃)
               ((catInfinity.homVertexEquiv.{u + 1} C D).symm h₄))
    (hSq : SSet.FundamentalGroupoid.homMk e₁ ≫ SSet.FundamentalGroupoid.homMk e₂ =
           SSet.FundamentalGroupoid.homMk e₃ ≫ SSet.FundamentalGroupoid.homMk e₄) :
    natIsoOfHomEdge e₁ ≪≫ natIsoOfHomEdge e₂ = natIsoOfHomEdge e₃ ≪≫ natIsoOfHomEdge e₄ := by
  have hHo : homMk e₁ ≫ homMk e₂ = homMk e₃ ≫ homMk e₄ := by
    have := congrArg (fromFundamentalGroupoid (C ⟶[SSet.{u + 2}] D)).map hSq
    simp only [Functor.map_comp, fromFundamentalGroupoid_map_homMk] at this
    exact this
  let hv (f : C.1 ⟶ D.1) : (catInfinity.homInclusion C D).app _
      ((catInfinity.homVertexEquiv C D).symm f) = funSpaceVert C D f := by
    rw [catInfinity.homInclusion_app_vertex, Equiv.apply_symm_apply]
  have hMap {a b : C.1 ⟶ D.1}
      (e : Edge ((catInfinity.homVertexEquiv.{u + 1} C D).symm a)
                ((catInfinity.homVertexEquiv.{u + 1} C D).symm b)) :
      homMk ((e.map (catInfinity.homInclusion C D)).ofEq (hv a) (hv b)) =
      eqToHom (congrArg HomotopyCategory.mk (hv a).symm) ≫
        (mapHomotopyCategory (catInfinity.homInclusion C D)).map (homMk e) ≫
        eqToHom (congrArg HomotopyCategory.mk (hv b)) := by
    rw [mapHomotopyCategory_map_homMk]
    exact homMk_eq_of_edge_eq _ _ (hv a).symm (hv b).symm rfl
  ext x
  induction x using HomotopyCategory.rec with | mk x =>
  change (natIsoOfHomEdge e₁).hom.app _ ≫ (natIsoOfHomEdge e₂).hom.app _ =
    (natIsoOfHomEdge e₃).hom.app _ ≫ (natIsoOfHomEdge e₄).hom.app _
  unfold natIsoOfHomEdge
  rw [natIsoOfFunSpaceEdge_hom_app, natIsoOfFunSpaceEdge_hom_app,
    natIsoOfFunSpaceEdge_hom_app, natIsoOfFunSpaceEdge_hom_app]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hL : homMk (((e₁.map (catInfinity.homInclusion C D)).ofEq (hv h₁) (hv h₂)).map
        (evalAtVertex (K := catInfinity.lift C) (ULift.up x) (catInfinity.lift D))) ≫
      homMk (((e₂.map (catInfinity.homInclusion C D)).ofEq (hv h₂) (hv h₄)).map
        (evalAtVertex (K := catInfinity.lift C) (ULift.up x) (catInfinity.lift D))) =
      homMk (((e₃.map (catInfinity.homInclusion C D)).ofEq (hv h₁) (hv h₃)).map
        (evalAtVertex (K := catInfinity.lift C) (ULift.up x) (catInfinity.lift D))) ≫
      homMk (((e₄.map (catInfinity.homInclusion C D)).ofEq (hv h₃) (hv h₄)).map
        (evalAtVertex (K := catInfinity.lift C) (ULift.up x) (catInfinity.lift D))) := by
    rw [← mapHomotopyCategory_map_homMk, ← mapHomotopyCategory_map_homMk,
      ← mapHomotopyCategory_map_homMk, ← mapHomotopyCategory_map_homMk,
      ← Functor.map_comp, ← Functor.map_comp]
    congr 1
    rw [hMap e₁, hMap e₂, hMap e₃, hMap e₄]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, hHo]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, hL]

private theorem map_comp_eq {A B C : SSet.{u + 1}} (f : A ⟶ B) (g : B ⟶ C) :
    mapHomotopyCategory (f ≫ g) = mapHomotopyCategory f ⋙ mapHomotopyCategory g :=
  congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f g)

private theorem const_app_eq_toUnit_comp {A X : SSet.{u + 2}} (p : 𝟙_ SSet.{u + 2} ⟶ X) :
    SSet.const (X := A) (p.app (op ⦋0⦌) PUnit.unit) = toUnit A ≫ p := by
  ext n x
  exact (ConcreteCategory.congr_hom (p.naturality (SimplexCategory.const n.unop ⦋0⦌ 0).op)
    PUnit.unit).symm

private theorem pre_comp_evalAtVertex {K L X : SSet.{v}} (f : K ⟶ L) (k : K _⦋0⦌) :
    (pre f).app X ≫ evalAtVertex k X = evalAtVertex (f.app (op ⦋0⦌) k) X := by
  rw [comp_evalAtVertex, uncurry_pre, ← Category.assoc]
  have hL : lift (SSet.const k) (𝟙 ((ihom L).obj X)) ≫ (f ▷ (ihom L).obj X) =
      lift (SSet.const (f.app (op ⦋0⦌) k)) (𝟙 ((ihom L).obj X)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, SSet.const_comp, lift_fst]
    · simp
  rw [hL]
  have hEv := comp_evalAtVertex (K := L) (X := X) (f.app (op ⦋0⦌) k) (𝟙 ((ihom L).obj X))
  rw [Category.id_comp] at hEv
  exact hEv.symm

private theorem ofEq_map_edge {X Y : SSet.{v}} {a b a' b' : X _⦋0⦌}
    (e : Edge a b) (ha : a = a') (hb : b = b') (f : X ⟶ Y) :
    SSet.yonedaEquiv.symm ((e.ofEq ha hb).map f).edge = SSet.yonedaEquiv.symm e.edge ≫ f := by
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]; rfl

/-- Left whiskering of an edge in `C₁ ⟶[SSet] C₂` by a functor `f : C₀ ⟶ C₁` corresponds to
left whiskering of natural isomorphisms on homotopy categories. -/
private theorem natIsoOfHomEdge_whiskerLeft {C₀ C₁ C₂ : SmallQuasicategory.{u + 1}}
    (f : C₀.1 ⟶ C₁.1) {g g' : C₁.1 ⟶ C₂.1}
    (e : Edge ((catInfinity.homVertexEquiv.{u + 1} C₁ C₂).symm g)
              ((catInfinity.homVertexEquiv.{u + 1} C₁ C₂).symm g'))
    (eL : Edge ((catInfinity.homVertexEquiv.{u + 1} C₀ C₂).symm (f ≫ g))
               ((catInfinity.homVertexEquiv.{u + 1} C₀ C₂).symm (f ≫ g')))
    (heL : SSet.yonedaEquiv.symm eL.edge =
      lift (SSet.const ((catInfinity.homVertexEquiv.{u + 1} C₀ C₁).symm f))
        (SSet.yonedaEquiv.symm e.edge) ≫ eComp SSet.{u + 2} C₀ C₁ C₂) :
    natIsoOfHomEdge eL =
      eqToIso (map_comp_eq f g) ≪≫
        Functor.isoWhiskerLeft (mapHomotopyCategory f) (natIsoOfHomEdge e) ≪≫
        eqToIso (map_comp_eq f g').symm := by
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  have hInc : SSet.yonedaEquiv.symm eL.edge ≫ catInfinity.homInclusion C₀ C₂ =
      SSet.yonedaEquiv.symm e.edge ≫ catInfinity.homInclusion C₁ C₂ ≫
        (pre (L.map f)).app (catInfinity.lift C₂) := by
    rw [heL, Category.assoc, catInfinity.eComp_homInclusion, ← Category.assoc, lift_map]
    have hP : SSet.const ((catInfinity.homVertexEquiv.{u + 1} C₀ C₁).symm f) ≫
        catInfinity.homInclusion C₀ C₁ =
        toUnit (Δ[1] : SSet.{u + 2}) ≫ curry' (L.map f) := by
      have hc := const_app_eq_toUnit_comp (A := (Δ[1] : SSet.{u + 2}))
        (catInfinity.homPointEquiv C₀ C₁ f)
      change SSet.const ((catInfinity.homPointEquiv C₀ C₁ f).app (op ⦋0⦌) PUnit.unit) ≫ _ = _
      rw [hc, Category.assoc, catInfinity.homPointEquiv_homInclusion]
    rw [hP]
    have hLift : lift (toUnit (Δ[1] : SSet.{u + 2}) ≫ curry' (L.map f))
        (SSet.yonedaEquiv.symm e.edge ≫ catInfinity.homInclusion C₁ C₂) =
        (SSet.yonedaEquiv.symm e.edge ≫ catInfinity.homInclusion C₁ C₂) ≫
          (λ_ (catInfinity.funSpace C₁ C₂)).inv ≫ (curry' (L.map f) ▷ _) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have hW := curry'_whiskerRight_comp (Z := catInfinity.lift C₂) (L.map f)
    rw [← Iso.inv_comp_eq] at hW
    rw [hLift, Category.assoc, Category.assoc, Category.assoc, hW]
  ext x
  induction x using HomotopyCategory.rec with | mk x =>
  change (natIsoOfHomEdge eL).hom.app (HomotopyCategory.mk x) =
    (eqToIso (map_comp_eq f g)).hom.app (HomotopyCategory.mk x) ≫
      (natIsoOfHomEdge e).hom.app (HomotopyCategory.mk (f.app (op ⦋0⦌) x)) ≫
      (eqToIso (map_comp_eq f g').symm).hom.app (HomotopyCategory.mk x)
  unfold natIsoOfHomEdge
  rw [natIsoOfFunSpaceEdge_hom_app, natIsoOfFunSpaceEdge_hom_app]
  have hEv : (pre (L.map f)).app (catInfinity.lift C₂) ≫
      evalAtVertex (K := catInfinity.lift C₀) (ULift.up x) (catInfinity.lift C₂) =
      evalAtVertex (K := catInfinity.lift C₁) (ULift.up (f.app (op ⦋0⦌) x)) (catInfinity.lift C₂) :=
    pre_comp_evalAtVertex (L.map f) (ULift.up x : (catInfinity.lift C₀) _⦋0⦌)
  have hEdgeEq : (((eL.map (catInfinity.homInclusion C₀ C₂)).ofEq
        (by rw [catInfinity.homInclusion_app_vertex, Equiv.apply_symm_apply])
        (by rw [catInfinity.homInclusion_app_vertex, Equiv.apply_symm_apply])).map
        (evalAtVertex (K := catInfinity.lift C₀) (ULift.up x) (catInfinity.lift C₂))).edge =
      (((e.map (catInfinity.homInclusion C₁ C₂)).ofEq
        (by rw [catInfinity.homInclusion_app_vertex, Equiv.apply_symm_apply])
        (by rw [catInfinity.homInclusion_app_vertex, Equiv.apply_symm_apply])).map
        (evalAtVertex (K := catInfinity.lift C₁) (ULift.up (f.app (op ⦋0⦌) x)) (catInfinity.lift C₂))).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [ofEq_map_edge, ofEq_map_edge, Edge.map_edge, Edge.map_edge,
      ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp,
      hInc, Category.assoc, Category.assoc, hEv, Category.assoc]
  have hMk := homMk_eq_of_edge_eq _ _
    ((ev_app_funSpaceVert (f ≫ g) x).trans (ev_app_funSpaceVert g (f.app (op ⦋0⦌) x)).symm)
    ((ev_app_funSpaceVert (f ≫ g') x).trans (ev_app_funSpaceVert g' (f.app (op ⦋0⦌) x)).symm)
    hEdgeEq
  have hMkMap := congrArg (homotopyCategoryULiftDown.{u + 2} C₂.1).map hMk
  simp only [Functor.map_comp, eqToHom_map] at hMkMap
  rw [hMkMap]
  simp only [eqToIso.hom, eqToHom_app, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- Right whiskering of an edge in `C₀ ⟶[SSet] C₁` by a functor `g : C₁ ⟶ C₂` corresponds to
right whiskering of natural isomorphisms on homotopy categories. -/
private theorem natIsoOfHomEdge_whiskerRight {C₀ C₁ C₂ : SmallQuasicategory.{u + 1}}
    {f f' : C₀.1 ⟶ C₁.1} (g : C₁.1 ⟶ C₂.1)
    (e : Edge ((catInfinity.homVertexEquiv.{u + 1} C₀ C₁).symm f)
              ((catInfinity.homVertexEquiv.{u + 1} C₀ C₁).symm f'))
    (eR : Edge ((catInfinity.homVertexEquiv.{u + 1} C₀ C₂).symm (f ≫ g))
               ((catInfinity.homVertexEquiv.{u + 1} C₀ C₂).symm (f' ≫ g)))
    (heR : SSet.yonedaEquiv.symm eR.edge =
      lift (SSet.yonedaEquiv.symm e.edge)
        (SSet.const ((catInfinity.homVertexEquiv.{u + 1} C₁ C₂).symm g)) ≫
        eComp SSet.{u + 2} C₀ C₁ C₂) :
    natIsoOfHomEdge eR =
      eqToIso (map_comp_eq f g) ≪≫
        Functor.isoWhiskerRight (natIsoOfHomEdge e) (mapHomotopyCategory g) ≪≫
        eqToIso (map_comp_eq f' g).symm := by
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  have hInc : SSet.yonedaEquiv.symm eR.edge ≫ catInfinity.homInclusion C₀ C₂ =
      SSet.yonedaEquiv.symm e.edge ≫ catInfinity.homInclusion C₀ C₁ ≫
        (ihom (catInfinity.lift C₀)).map (L.map g) := by
    rw [heR, Category.assoc, catInfinity.eComp_homInclusion, ← Category.assoc, lift_map]
    have hP : SSet.const ((catInfinity.homVertexEquiv.{u + 1} C₁ C₂).symm g) ≫
        catInfinity.homInclusion C₁ C₂ =
        toUnit (Δ[1] : SSet.{u + 2}) ≫ curry' (L.map g) := by
      have hc := const_app_eq_toUnit_comp (A := (Δ[1] : SSet.{u + 2}))
        (catInfinity.homPointEquiv C₁ C₂ g)
      change SSet.const ((catInfinity.homPointEquiv C₁ C₂ g).app (op ⦋0⦌) PUnit.unit) ≫ _ = _
      rw [hc, Category.assoc, catInfinity.homPointEquiv_homInclusion]
    rw [hP]
    have hLift : lift (SSet.yonedaEquiv.symm e.edge ≫ catInfinity.homInclusion C₀ C₁)
        (toUnit (Δ[1] : SSet.{u + 2}) ≫ curry' (L.map g)) =
        (SSet.yonedaEquiv.symm e.edge ≫ catInfinity.homInclusion C₀ C₁) ≫
          (ρ_ (catInfinity.funSpace C₀ C₁)).inv ≫ (_ ◁ curry' (L.map g)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have hW := whiskerLeft_curry'_comp (X := catInfinity.lift C₀) (L.map g)
    rw [← Iso.inv_comp_eq] at hW
    rw [hLift, Category.assoc, Category.assoc, Category.assoc, hW]
  ext x
  induction x using HomotopyCategory.rec with | mk x =>
  change (natIsoOfHomEdge eR).hom.app (HomotopyCategory.mk x) =
    (eqToIso (map_comp_eq f g)).hom.app (HomotopyCategory.mk x) ≫
      (mapHomotopyCategory g).map ((natIsoOfHomEdge e).hom.app (HomotopyCategory.mk x)) ≫
      (eqToIso (map_comp_eq f' g).symm).hom.app (HomotopyCategory.mk x)
  unfold natIsoOfHomEdge
  rw [natIsoOfFunSpaceEdge_hom_app, natIsoOfFunSpaceEdge_hom_app]
  simp only [Functor.map_comp, eqToHom_map]
  have hEv : (ihom (catInfinity.lift C₀)).map (L.map g) ≫
      evalAtVertex (K := catInfinity.lift C₀) (ULift.up x) (catInfinity.lift C₂) =
      evalAtVertex (K := catInfinity.lift C₀) (ULift.up x) (catInfinity.lift C₁) ≫ L.map g :=
    ihom_map_comp_evalAtVertex (K := catInfinity.lift C₀) (ULift.up x) (L.map g)
  have hEdgeEq : (((eR.map (catInfinity.homInclusion C₀ C₂)).ofEq
        (by rw [catInfinity.homInclusion_app_vertex, Equiv.apply_symm_apply])
        (by rw [catInfinity.homInclusion_app_vertex, Equiv.apply_symm_apply])).map
        (evalAtVertex (K := catInfinity.lift C₀) (ULift.up x) (catInfinity.lift C₂))).edge =
      ((((e.map (catInfinity.homInclusion C₀ C₁)).ofEq
        (by rw [catInfinity.homInclusion_app_vertex, Equiv.apply_symm_apply])
        (by rw [catInfinity.homInclusion_app_vertex, Equiv.apply_symm_apply])).map
        (evalAtVertex (K := catInfinity.lift C₀) (ULift.up x) (catInfinity.lift C₁))).map (L.map g)).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [ofEq_map_edge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    conv_rhs =>
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ofEq_map_edge, Edge.map_edge,
        ← SSet.yonedaEquiv_symm_comp]
    rw [hInc, Category.assoc, Category.assoc, hEv]
    simp only [Category.assoc]
  have hDownNat : ∀ {a b : (catInfinity.lift C₁) _⦋0⦌} (u : Edge a b),
      (mapHomotopyCategory g).map ((homotopyCategoryULiftDown.{u + 2} C₁.1).map (homMk u)) =
        (homotopyCategoryULiftDown.{u + 2} C₂.1).map (homMk (u.map (L.map g))) := by
    intro a b u
    have h1 : (homotopyCategoryULiftDown.{u + 2} C₁.1).map (homMk u) =
        homMk (edgeULiftDown.{u + 2} u) := homotopyCategoryULiftDown_map C₁.1 u
    have h2 : (homotopyCategoryULiftDown.{u + 2} C₂.1).map (homMk (u.map (L.map g))) =
        homMk (edgeULiftDown.{u + 2} (u.map (L.map g))) := homotopyCategoryULiftDown_map C₂.1 _
    rw [h1, h2, mapHomotopyCategory_map_homMk]
    rfl
  rw [hDownNat]
  have hMk := homMk_eq_of_edge_eq _ _
    (by rw [ev_app_funSpaceVert (f ≫ g) x, ev_app_funSpaceVert f x]; rfl)
    (by rw [ev_app_funSpaceVert (f' ≫ g) x, ev_app_funSpaceVert f' x]; rfl)
    hEdgeEq
  have hMkMap := congrArg (homotopyCategoryULiftDown.{u + 2} C₂.1).map hMk
  simp only [Functor.map_comp, eqToHom_map] at hMkMap
  rw [hMkMap]
  simp only [eqToIso.hom, eqToHom_app, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

end FunSpaceEdge

/-! ### Section 3: 3-Simplex Coherence and Strict Triangles in `largeCatInfinity.{u}` -/

section ThreeSimplexCoherence

private theorem natIsoOfTwoSimplex_eq_natIsoOfHomEdge {C₀ C₁ C₂ : SmallQuasicategory.{u + 1}}
    {f : C₀.1 ⟶ C₁.1} {g : C₁.1 ⟶ C₂.1} {h : C₀.1 ⟶ C₂.1}
    (τ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
    (hf : stdSimplex.δ (2 : Fin 3) ≫ τ = ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f).val)
    (hg : stdSimplex.δ (0 : Fin 3) ≫ τ = ((catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm g).val)
    (hh : stdSimplex.δ (1 : Fin 3) ≫ τ = ((catInfinity.edgeEquiv.{u + 1} C₀ C₂).symm h).val) :
    let b : (∂Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} := (boundary 2).ι ≫ τ
    let hbf : boundary.ι 2 ≫ b = ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f).val := by
      dsimp only [b]; rw [← Category.assoc, boundary.ι_ι]; exact hf
    let hbg : boundary.ι 0 ≫ b = ((catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm g).val := by
      dsimp only [b]; rw [← Category.assoc, boundary.ι_ι]; exact hg
    let hbh : boundary.ι 1 ≫ b = ((catInfinity.edgeEquiv.{u + 1} C₀ C₂).symm h).val := by
      dsimp only [b]; rw [← Category.assoc, boundary.ι_ι]; exact hh
    natIsoOfTwoSimplex τ hf hg hh =
      natIsoOfHomEdge (catInfinity.twoSimplexEquiv.{u + 1} b hbf hbg hbh ⟨τ, rfl⟩) ≪≫
        eqToIso (map_comp_eq f g) := rfl

private theorem twoSimplexEquiv_edge_eq_path {C₀ C₁ C₂ : SmallQuasicategory.{u + 1}}
    {f : C₀.1 ⟶ C₁.1} {g : C₁.1 ⟶ C₂.1} {h : C₀.1 ⟶ C₂.1}
    (τ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
    (hf : stdSimplex.δ (2 : Fin 3) ≫ τ = ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f).val)
    (hg : stdSimplex.δ (0 : Fin 3) ≫ τ = ((catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm g).val)
    (hh : stdSimplex.δ (1 : Fin 3) ≫ τ = ((catInfinity.edgeEquiv.{u + 1} C₀ C₂).symm h).val) :
    let b : (∂Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} := (boundary 2).ι ≫ τ
    let hbf : boundary.ι 2 ≫ b = ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f).val := by
      dsimp only [b]; rw [← Category.assoc, boundary.ι_ι]; exact hf
    let hbg : boundary.ι 0 ≫ b = ((catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm g).val := by
      dsimp only [b]; rw [← Category.assoc, boundary.ι_ι]; exact hg
    let hbh : boundary.ι 1 ≫ b = ((catInfinity.edgeEquiv.{u + 1} C₀ C₂).symm h).val := by
      dsimp only [b]; rw [← Category.assoc, boundary.ι_ι]; exact hh
    ∃ k : ((SSet.yonedaEquiv τ).obj ⟨ULift.up 0⟩ ⟶[SSet.{u + 2}]
            (SSet.yonedaEquiv τ).obj ⟨ULift.up 2⟩) = (C₀ ⟶[SSet.{u + 2}] C₂),
      SSet.yonedaEquiv.symm (catInfinity.twoSimplexEquiv.{u + 1} b hbf hbg hbh ⟨τ, rfl⟩).edge =
        coherentNerveTrianglePath τ ≫ eqToHom k := by
  intro b hbf hbg hbh
  have hx : boundaryObj b 0 = C₀ := catInfinity.boundaryObj_eq b (i := 2) (j := 0) hbf
  have hy : boundaryObj b 1 = C₁ := catInfinity.boundaryObj_eq b (i := 2) (j := 1) hbf
  have hz : boundaryObj b 2 = C₂ := catInfinity.boundaryObj_eq b (i := 0) (j := 1) hbg
  subst hx hy hz
  obtain ⟨k, hk⟩ := coherentNerveTriangleEdge_path b ⟨τ, rfl⟩
  refine ⟨k, ?_⟩
  rw [← hk]
  congr 1
  unfold catInfinity.twoSimplexEquiv
  dsimp only [Equiv.trans_apply]
  have h₁ : coherentNerveTriangleEndpoint b 1 = (catInfinity.homVertexEquiv _ _).symm h := by
    rw [coherentNerveTriangleEndpoint_eq]
    exact catInfinity.trianglePoint_eq b 1 h rfl rfl hbh
  have h₀ : coherentNerveTriangleEndpoint b 0 = (catInfinity.homVertexEquiv _ _).symm (f ≫ g) := by
    rw [coherentNerveTriangleEndpoint_eq]
    change enrichedCompositionVertex (triangleBoundaryEdgePoint b 2)
      (triangleBoundaryEdgePoint b 0) = _
    have h2 : triangleBoundaryEdgePoint b 2 =
        (catInfinity.homVertexEquiv (boundaryObj b 0) (boundaryObj b 1)).symm f :=
      catInfinity.trianglePoint_eq b 2 f rfl rfl hbf
    have h0 : triangleBoundaryEdgePoint b 0 =
        (catInfinity.homVertexEquiv (boundaryObj b 1) (boundaryObj b 2)).symm g :=
      catInfinity.trianglePoint_eq b 0 g rfl rfl hbg
    exact (congrArg₂ enrichedCompositionVertex h2 h0).trans (catInfinity.homVertexEquiv_symm_comp f g)
  have hCast : ∀ {X : SSet.{u + 2}} {a b a' b' : X _⦋0⦌} (heq : Edge a b = Edge a' b')
      (ha : a = a') (hb : b = b') (e : Edge a b), (Equiv.cast heq e).edge = e.edge := by
    rintro X a b _ _ _ rfl rfl e; rfl
  exact hCast _ h₁ h₀ (coherentNerveTriangleEdge b ⟨τ, rfl⟩)

private theorem tetra_edgeVertex {A D : SmallQuasicategory.{u + 1}}
    {t : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}}
    {j : Fin 3} {k : A.1 ⟶ D.1}
    (hjk : stdSimplex.δ j ≫ t = ((catInfinity.edgeEquiv.{u + 1} A D).symm k).val) :
    (SSet.yonedaEquiv t).obj (node (j.succAbove 0)) = A ∧
    (SSet.yonedaEquiv t).obj (node (j.succAbove 1)) = D := by
  let b := (boundary 2).ι ≫ t
  have hjb : boundary.ι j ≫ b = ((catInfinity.edgeEquiv.{u + 1} A D).symm k).val := by
    dsimp only [b]; rw [← Category.assoc, boundary.ι_ι]; exact hjk
  have h0 := catInfinity.boundaryObj_eq b (i := j) (j := 0) hjb
  have h1 := catInfinity.boundaryObj_eq b (i := j) (j := 1) hjb
  have hT (l : Fin 3) : (SSet.yonedaEquiv t).obj (node l) = boundaryObj b l := by
    have hFace (i : Fin 3) (m : Fin 2) :
        (SSet.yonedaEquiv t).obj (node (i.succAbove m)) =
          (SSet.yonedaEquiv (stdSimplex.δ i ≫ t)).obj (node m) := by
      have := SSet.yonedaEquiv_naturality (SimplexCategory.δ i) t
      exact congrArg (fun E : cosimplicialThickening.{u + 2}.obj ⦋1⦌ ⟶
          catInfinitySimplicial.{u + 1} ↦ E.obj (node m)) this
    fin_cases l
    · exact (hFace 2 0).trans (by rw [← boundary.ι_ι]; exact (boundaryFaceObjEq b 2 0))
    · exact (hFace 2 1).trans (by rw [← boundary.ι_ι]; exact (boundaryFaceObjEq b 2 1))
    · exact (hFace 0 1).trans (by rw [← boundary.ι_ι]; exact (boundaryFaceObjEq b 0 1))
  exact ⟨(hT _).trans h0, (hT _).trans h1⟩

private theorem tetra_trianglePath_eq_twoSimplex
    {σ : (Δ[3] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}}
    (i : Fin 4) {A B D : SmallQuasicategory.{u + 1}}
    {f : A.1 ⟶ B.1} {g : B.1 ⟶ D.1} {h : A.1 ⟶ D.1}
    (hf : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ i ≫ σ =
      ((catInfinity.edgeEquiv.{u + 1} A B).symm f).val)
    (hg : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ i ≫ σ =
      ((catInfinity.edgeEquiv.{u + 1} B D).symm g).val)
    (hh : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ i ≫ σ =
      ((catInfinity.edgeEquiv.{u + 1} A D).symm h).val)
    (hA : tetraVertex ((boundary 3).ι ≫ σ) (i.succAbove 0) = A)
    (hD : tetraVertex ((boundary 3).ι ≫ σ) (i.succAbove 2) = D) :
    (trianglePath ≫ tetraFaceMap ((boundary 3).ι ≫ σ) i 0 2) ≫
        eqToHom (congrArg₂ (fun x y : catInfinitySimplicial.{u + 1} ↦ x ⟶[SSet.{u + 2}] y) hA hD) =
      SSet.yonedaEquiv.symm
        (catInfinity.twoSimplexEquiv.{u + 1} ((boundary 2).ι ≫ stdSimplex.δ i ≫ σ)
          (by rw [← Category.assoc, boundary.ι_ι]; exact hf)
          (by rw [← Category.assoc, boundary.ι_ι]; exact hg)
          (by rw [← Category.assoc, boundary.ι_ι]; exact hh)
          ⟨stdSimplex.δ i ≫ σ, rfl⟩).edge := by
  obtain ⟨k, hk⟩ := twoSimplexEquiv_edge_eq_path (stdSimplex.δ i ≫ σ) hf hg hh
  rw [hk]
  unfold tetraFaceMap coherentNerveTrianglePath
  have hBface : boundary.ι i ≫ (boundary 3).ι ≫ σ = stdSimplex.δ i ≫ σ := by
    rw [← Category.assoc, boundary.ι_ι]
  have hGen : ∀ {t₁ t₂ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}} (ht : t₁ = t₂)
      (k₁ : ((SSet.yonedaEquiv t₁).obj (node 0) ⟶[SSet.{u + 2}] (SSet.yonedaEquiv t₁).obj (node 2)) =
        (A ⟶[SSet.{u + 2}] D))
      (k₂ : ((SSet.yonedaEquiv t₂).obj (node 0) ⟶[SSet.{u + 2}] (SSet.yonedaEquiv t₂).obj (node 2)) =
        (A ⟶[SSet.{u + 2}] D)),
      (trianglePath ≫ (SSet.yonedaEquiv t₁).map (node 0) (node 2)) ≫ eqToHom k₁ =
      (trianglePath ≫ (SSet.yonedaEquiv t₂).map (node 0) (node 2)) ≫ eqToHom k₂ := by
    rintro t₁ t₂ rfl _ _; rfl
  rw [Category.assoc, Category.assoc, eqToHom_trans, ← Category.assoc]
  exact hGen hBface _ k

set_option maxHeartbeats 400000 in
private theorem tetra_shortEdge_eq_const
    {σ : (Δ[3] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}}
    (i : Fin 4) (j k : Fin 3) (hjk : j ≤ k) (l : Fin 3)
    {A D : SmallQuasicategory.{u + 1}} (f : A.1 ⟶ D.1)
    (hA : tetraVertex ((boundary 3).ι ≫ σ) (i.succAbove j) = A)
    (hD : tetraVertex ((boundary 3).ι ≫ σ) (i.succAbove k) = D)
    (hl0 : l.succAbove 0 = j) (hl1 : l.succAbove 1 = k)
    (hf : stdSimplex.δ l ≫ stdSimplex.δ i ≫ σ = ((catInfinity.edgeEquiv.{u + 1} A D).symm f).val) :
    edgePath j k hjk ≫ tetraFaceMap ((boundary 3).ι ≫ σ) i j k ≫
        eqToHom (congrArg₂ (fun x y : catInfinitySimplicial.{u + 1} ↦ x ⟶[SSet.{u + 2}] y) hA hD) =
      SSet.const ((catInfinity.homVertexEquiv.{u + 1} A D).symm f) := by
  let B : (∂Δ[3] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} := (boundary 3).ι ≫ σ
  have hFaceEq : boundary.ι i ≫ B = stdSimplex.δ i ≫ σ := by
    dsimp only [B]; rw [← Category.assoc, boundary.ι_ι]
  have ha : edgePath.{u + 2} j k hjk = SSet.const (nerveEquiv.symm (endpoint j k hjk)) :=
    SSet.yonedaEquiv.injective (by
      rw [edgePath, Equiv.apply_symm_apply, yonedaEquiv_const_path]
      exact congrArg Edge.edge (nerve.edgeMk_id (endpoint j k hjk)))
  rw [ha, SSet.const_comp]
  congr 1
  let b : (∂Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} := (boundary 2).ι ≫ stdSimplex.δ i ≫ σ
  have hbl : boundary.ι l ≫ b = ((catInfinity.edgeEquiv.{u + 1} A D).symm f).val := by
    dsimp only [b]; rw [← Category.assoc, boundary.ι_ι]; exact hf
  have hB0 : boundaryObj b (l.succAbove 0) = A := catInfinity.boundaryObj_eq b (i := l) (j := 0) hbl
  have hB1 : boundaryObj b (l.succAbove 1) = D := catInfinity.boundaryObj_eq b (i := l) (j := 1) hbl
  have hPt := catInfinity.trianglePoint_eq b l f hB0 hB1 hbl
  rw [← hPt, triangleBoundaryEdgePoint_eq]
  subst hl0 hl1
  have hFace_eq : boundary.ι l ≫ b = stdSimplex.δ l ≫ stdSimplex.δ i ≫ σ := by
    dsimp only [b]; rw [← Category.assoc, boundary.ι_ι]
  have hEnd : ((cosimplicialThickening.{u + 2}.map (SimplexCategory.δ l)).map (node 0) (node 1)).app
      (op ⦋0⦌) (nerveEquiv.symm (endpoint (0 : Fin 2) 1 (by decide))) =
      nerveEquiv.symm (endpoint (l.succAbove 0) (l.succAbove 1) hjk) := by
    apply nerveEquiv.injective
    apply SimplicialThickening.Path.ext
    change (SimplexCategory.δ l).toOrderHom.uliftMap '' {ULift.up (0 : Fin 2), ULift.up 1} =
      {ULift.up (l.succAbove 0), ULift.up (l.succAbove 1)}
    simp only [Set.image_insert_eq, Set.image_singleton]
    rfl
  have hNat : SSet.yonedaEquiv (boundary.ι l ≫ b) =
      cosimplicialThickening.{u + 2}.map (SimplexCategory.δ l) ≫
        SSet.yonedaEquiv (stdSimplex.δ i ≫ σ) := by
    rw [hFace_eq]
    exact (SSet.yonedaEquiv_naturality (SimplexCategory.δ l) (stdSimplex.δ i ≫ σ)).symm
  have hCast : ∀ {G₁ G₂ : cosimplicialThickening.{u + 2}.obj ⦋1⦌ ⟶ catInfinitySimplicial.{u + 1}}
      (hG : G₁ = G₂) (h0 : G₁.obj (node 0) = A) (h1 : G₁.obj (node 1) = D)
      (h0' : G₂.obj (node 0) = A) (h1' : G₂.obj (node 1) = D),
      (G₁.map (node 0) (node 1) ≫
        eqToHom (congrArg₂ (fun x y : catInfinitySimplicial.{u + 1} ↦ x ⟶[SSet.{u + 2}] y) h0 h1)).app (op ⦋0⦌)
        (nerveEquiv.symm (endpoint (0 : Fin 2) 1 (by decide))) =
      (G₂.map (node 0) (node 1) ≫
        eqToHom (congrArg₂ (fun x y : catInfinitySimplicial.{u + 1} ↦ x ⟶[SSet.{u + 2}] y) h0' h1')).app (op ⦋0⦌)
        (nerveEquiv.symm (endpoint (0 : Fin 2) 1 (by decide))) := by
    rintro G₁ G₂ rfl _ _ _ _; rfl
  have hCompEq : ∀ {t₁ t₂ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}} (ht : t₁ = t₂)
      (h0₁ : (SSet.yonedaEquiv t₁).obj (node (l.succAbove 0)) = A)
      (h1₁ : (SSet.yonedaEquiv t₁).obj (node (l.succAbove 1)) = D)
      (h0₂ : (SSet.yonedaEquiv t₂).obj (node (l.succAbove 0)) = A)
      (h1₂ : (SSet.yonedaEquiv t₂).obj (node (l.succAbove 1)) = D),
      ((SSet.yonedaEquiv t₁).map (node (l.succAbove 0)) (node (l.succAbove 1)) ≫
        eqToHom (congrArg₂ (fun x y : catInfinitySimplicial.{u + 1} ↦ x ⟶[SSet.{u + 2}] y) h0₁ h1₁)).app (op ⦋0⦌)
        (nerveEquiv.symm (endpoint (l.succAbove 0) (l.succAbove 1) hjk)) =
      ((SSet.yonedaEquiv t₂).map (node (l.succAbove 0)) (node (l.succAbove 1)) ≫
        eqToHom (congrArg₂ (fun x y : catInfinitySimplicial.{u + 1} ↦ x ⟶[SSet.{u + 2}] y) h0₂ h1₂)).app (op ⦋0⦌)
        (nerveEquiv.symm (endpoint (l.succAbove 0) (l.succAbove 1) hjk)) := by
    rintro t₁ t₂ rfl _ _ _ _; rfl
  have hLhs : (tetraFaceMap B i (l.succAbove 0) (l.succAbove 1) ≫
        eqToHom (congrArg₂ (fun x y : catInfinitySimplicial.{u + 1} ↦ x ⟶[SSet.{u + 2}] y) hA hD)).app
        (op ⦋0⦌) (nerveEquiv.symm (endpoint (l.succAbove 0) (l.succAbove 1) hjk)) =
      ((SSet.yonedaEquiv (boundary.ι i ≫ B)).map (node (l.succAbove 0)) (node (l.succAbove 1)) ≫
        eqToHom (congrArg₂ (fun x y : catInfinitySimplicial.{u + 1} ↦ x ⟶[SSet.{u + 2}] y)
          ((tetraFaceObjEq B i (l.succAbove 0)).trans hA)
          ((tetraFaceObjEq B i (l.succAbove 1)).trans hD))).app (op ⦋0⦌)
        (nerveEquiv.symm (endpoint (l.succAbove 0) (l.succAbove 1) hjk)) := by
    unfold tetraFaceMap
    rw [Category.assoc, eqToHom_trans]
    rfl
  have hRhs : (eqToHom (congrArg₂ (fun x y : catInfinitySimplicial.{u + 1} ↦ x ⟶[SSet.{u + 2}] y) hB0 hB1)).app
        (op ⦋0⦌) (coherentNerveMorphismPoint (SSet.yonedaEquiv (boundary.ι l ≫ b))
          (boundaryFaceObjEq b l 0) (boundaryFaceObjEq b l 1)) =
      ((SSet.yonedaEquiv (boundary.ι l ≫ b)).map (node 0) (node 1) ≫
        eqToHom (congrArg₂ (fun x y : catInfinitySimplicial.{u + 1} ↦ x ⟶[SSet.{u + 2}] y)
          ((boundaryFaceObjEq b l 0).trans hB0)
          ((boundaryFaceObjEq b l 1).trans hB1))).app (op ⦋0⦌)
        (nerveEquiv.symm (endpoint (0 : Fin 2) 1 (by decide))) := by
    unfold coherentNerveMorphismPoint
    have hComp : (((SSet.yonedaEquiv (boundary.ι l ≫ b)).map (node 0) (node 1) ≫
        eqToHom (congrArg₂ (fun x y : catInfinitySimplicial.{u + 1} ↦ x ⟶[SSet.{u + 2}] y)
          (boundaryFaceObjEq b l 0) (boundaryFaceObjEq b l 1))) ≫
        eqToHom (congrArg₂ (fun x y : catInfinitySimplicial.{u + 1} ↦ x ⟶[SSet.{u + 2}] y) hB0 hB1)) =
        (SSet.yonedaEquiv (boundary.ι l ≫ b)).map (node 0) (node 1) ≫
        eqToHom (congrArg₂ (fun x y : catInfinitySimplicial.{u + 1} ↦ x ⟶[SSet.{u + 2}] y)
          ((boundaryFaceObjEq b l 0).trans hB0)
          ((boundaryFaceObjEq b l 1).trans hB1)) := by
      rw [Category.assoc, eqToHom_trans]
    exact congrArg (fun φ : (node (0 : Fin 2) ⟶[SSet.{u + 2}] node 1) ⟶ (A ⟶[SSet.{u + 2}] D) ↦
      φ.app (op ⦋0⦌) (nerveEquiv.symm (endpoint (0 : Fin 2) 1 (by decide)))) hComp
  rw [hLhs, hRhs]
  have hS0 : (SSet.yonedaEquiv (stdSimplex.δ i ≫ σ)).obj (node (l.succAbove 0)) = A := by
    have h1 := tetraFaceObjEq B i (l.succAbove 0); rw [hFaceEq] at h1; exact h1.trans hA
  have hS1 : (SSet.yonedaEquiv (stdSimplex.δ i ≫ σ)).obj (node (l.succAbove 1)) = D := by
    have h1 := tetraFaceObjEq B i (l.succAbove 1); rw [hFaceEq] at h1; exact h1.trans hD
  have hR2 := hCast hNat ((boundaryFaceObjEq b l 0).trans hB0) ((boundaryFaceObjEq b l 1).trans hB1)
    hS0 hS1
  rw [hR2]
  change _ = ((SSet.yonedaEquiv (stdSimplex.δ i ≫ σ)).map (node (l.succAbove 0)) (node (l.succAbove 1)) ≫
      eqToHom (congrArg₂ (fun x y : catInfinitySimplicial.{u + 1} ↦ x ⟶[SSet.{u + 2}] y) hS0 hS1)).app
      (op ⦋0⦌)
      (((cosimplicialThickening.{u + 2}.map (SimplexCategory.δ l)).map (node 0) (node 1)).app (op ⦋0⦌)
        (nerveEquiv.symm (endpoint (0 : Fin 2) 1 (by decide))))
  rw [hEnd]
  exact hCompEq hFaceEq ((tetraFaceObjEq B i (l.succAbove 0)).trans hA)
    ((tetraFaceObjEq B i (l.succAbove 1)).trans hD) hS0 hS1

private theorem eComp_eqToHom_cast {x y z x' y' z' : catInfinitySimplicial.{u + 1}}
    (hx : x = x') (hy : y = y') (hz : z = z')
    (p : (Δ[1] : SSet.{u + 2}) ⟶ (x ⟶[SSet.{u + 2}] y))
    (q : (Δ[1] : SSet.{u + 2}) ⟶ (y ⟶[SSet.{u + 2}] z)) :
    (lift p q ≫ eComp SSet.{u + 2} x y z) ≫
        eqToHom (congrArg₂ (fun a b : catInfinitySimplicial.{u + 1} ↦ a ⟶[SSet.{u + 2}] b) hx hz) =
      lift (p ≫ eqToHom (congrArg₂ (fun a b : catInfinitySimplicial.{u + 1} ↦ a ⟶[SSet.{u + 2}] b) hx hy))
           (q ≫ eqToHom (congrArg₂ (fun a b : catInfinitySimplicial.{u + 1} ↦ a ⟶[SSet.{u + 2}] b) hy hz)) ≫
        eComp SSet.{u + 2} x' y' z' := by
  subst hx hy hz; simp

private theorem enrichedCompositionEdge_const_left {A B D : SmallQuasicategory.{u + 1}}
    (f : A.1 ⟶ B.1) {g g' : B.1 ⟶ D.1}
    (e : Edge ((catInfinity.homVertexEquiv.{u + 1} B D).symm g)
              ((catInfinity.homVertexEquiv.{u + 1} B D).symm g')) :
    SSet.yonedaEquiv.symm
      (enrichedCompositionEdge (Edge.id ((catInfinity.homVertexEquiv.{u + 1} A B).symm f)) e).edge =
      lift (SSet.const ((catInfinity.homVertexEquiv.{u + 1} A B).symm f))
        (SSet.yonedaEquiv.symm e.edge) ≫ eComp SSet.{u + 2} A B D := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  change _ = (eComp SSet.{u + 2} A B D).app (op ⦋1⦌)
    (SSet.yonedaEquiv (SSet.const ((catInfinity.homVertexEquiv.{u + 1} A B).symm f)),
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge))
  rw [yonedaEquiv_const_path, Equiv.apply_symm_apply]
  rfl

private theorem enrichedCompositionEdge_const_right {A B D : SmallQuasicategory.{u + 1}}
    {f f' : A.1 ⟶ B.1} (g : B.1 ⟶ D.1)
    (e : Edge ((catInfinity.homVertexEquiv.{u + 1} A B).symm f)
              ((catInfinity.homVertexEquiv.{u + 1} A B).symm f')) :
    SSet.yonedaEquiv.symm
      (enrichedCompositionEdge e (Edge.id ((catInfinity.homVertexEquiv.{u + 1} B D).symm g))).edge =
      lift (SSet.yonedaEquiv.symm e.edge)
        (SSet.const ((catInfinity.homVertexEquiv.{u + 1} B D).symm g)) ≫
        eComp SSet.{u + 2} A B D := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  change _ = (eComp SSet.{u + 2} A B D).app (op ⦋1⦌)
    (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge),
      SSet.yonedaEquiv (SSet.const ((catInfinity.homVertexEquiv.{u + 1} B D).symm g)))
  rw [yonedaEquiv_const_path, Equiv.apply_symm_apply]
  rfl

private theorem δ_two_zero :
    stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) =
      (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) : (Δ[1] : SSet.{u + 2}) ⟶ Δ[3]) := by
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k <;> rfl

private theorem δ_two_one :
    stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) =
      (stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) : (Δ[1] : SSet.{u + 2}) ⟶ Δ[3]) := by
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k <;> rfl

private theorem δ_zero_one :
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) =
      (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) : (Δ[1] : SSet.{u + 2}) ⟶ Δ[3]) := by
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k <;> rfl

private theorem δ_two_two :
    stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) =
      (stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) : (Δ[1] : SSet.{u + 2}) ⟶ Δ[3]) := by
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k <;> rfl

private theorem δ_zero_two :
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) =
      (stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) : (Δ[1] : SSet.{u + 2}) ⟶ Δ[3]) := by
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k <;> rfl

private theorem δ_one_two :
    stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) =
      (stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) : (Δ[1] : SSet.{u + 2}) ⟶ Δ[3]) := by
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k <;> rfl

/-- **3-simplex coherence in `largeCatInfinity.{u}`.** For any 3-simplex
`σ : Δ[3] ⟶ largeCatInfinity.{u}` with faces `(f₀₁, f₁₂, f₂₃, f₀₂, f₁₃, f₀₃)` and triangular
faces `d₀ σ, d₁ σ, d₂ σ, d₃ σ`, the four `natIsoOfTwoSimplex` natural isomorphisms satisfy the
2-categorical tetrahedron coherence equation. -/
private theorem natIsoOfTwoSimplex_threeSimplex_coherence
    {C₀ C₁ C₂ C₃ : SmallQuasicategory.{u + 1}}
    {f₀₁ : C₀.1 ⟶ C₁.1} {f₁₂ : C₁.1 ⟶ C₂.1} {f₂₃ : C₂.1 ⟶ C₃.1}
    {f₀₂ : C₀.1 ⟶ C₂.1} {f₁₃ : C₁.1 ⟶ C₃.1} {f₀₃ : C₀.1 ⟶ C₃.1}
    (σ : (Δ[3] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
    (h01 : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) ≫ σ =
      ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f₀₁).val)
    (h12 : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) ≫ σ =
      ((catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm f₁₂).val)
    (h02 : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) ≫ σ =
      ((catInfinity.edgeEquiv.{u + 1} C₀ C₂).symm f₀₂).val)
    (h23 : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) ≫ σ =
      ((catInfinity.edgeEquiv.{u + 1} C₂ C₃).symm f₂₃).val)
    (h13 : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) ≫ σ =
      ((catInfinity.edgeEquiv.{u + 1} C₁ C₃).symm f₁₃).val)
    (h03 : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) ≫ σ =
      ((catInfinity.edgeEquiv.{u + 1} C₀ C₃).symm f₀₃).val)
    (h12_0 : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) ≫ σ =
      ((catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm f₁₂).val)
    (h02_1 : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) ≫ σ =
      ((catInfinity.edgeEquiv.{u + 1} C₀ C₂).symm f₀₂).val)
    (h23_1 : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) ≫ σ =
      ((catInfinity.edgeEquiv.{u + 1} C₂ C₃).symm f₂₃).val)
    (h01_2 : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) ≫ σ =
      ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f₀₁).val)
    (h13_2 : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) ≫ σ =
      ((catInfinity.edgeEquiv.{u + 1} C₁ C₃).symm f₁₃).val)
    (h03_2 : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) ≫ σ =
      ((catInfinity.edgeEquiv.{u + 1} C₀ C₃).symm f₀₃).val) :
    natIsoOfTwoSimplex (stdSimplex.δ (2 : Fin 4) ≫ σ) h01_2 h13_2 h03_2 ≪≫
        Functor.isoWhiskerLeft (mapHomotopyCategory f₀₁)
          (natIsoOfTwoSimplex (stdSimplex.δ (0 : Fin 4) ≫ σ) h12_0 h23 h13) ≪≫
        (Functor.associator _ _ _).symm =
      natIsoOfTwoSimplex (stdSimplex.δ (1 : Fin 4) ≫ σ) h02_1 h23_1 h03 ≪≫
        Functor.isoWhiskerRight
          (natIsoOfTwoSimplex (stdSimplex.δ (3 : Fin 4) ≫ σ) h01 h12 h02)
          (mapHomotopyCategory f₂₃) := by
  let B : (∂Δ[3] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} := (boundary 3).ι ≫ σ
  have hBface (i : Fin 4) : boundary.ι i ≫ B = stdSimplex.δ i ≫ σ := by
    dsimp only [B]; rw [← Category.assoc, boundary.ι_ι]
  have hVert (i : Fin 4) (l : Fin 3) (C : SmallQuasicategory.{u + 1})
      (hC : (SSet.yonedaEquiv (stdSimplex.δ i ≫ σ)).obj (node l) = C) :
      tetraVertex B (i.succAbove l) = C := by
    have h1 := tetraFaceObjEq B i l
    rw [hBface i] at h1
    exact h1.symm.trans hC
  have hV0 : tetraVertex B 0 = C₀ := hVert 3 0 C₀ (tetra_edgeVertex h01).1
  have hV1 : tetraVertex B 1 = C₁ := hVert 3 1 C₁ (tetra_edgeVertex h01).2
  have hV2 : tetraVertex B 2 = C₂ := hVert 3 2 C₂ (tetra_edgeVertex h12).2
  have hV3 : tetraVertex B 3 = C₃ := hVert 0 2 C₃ (tetra_edgeVertex h23).2
  let : (endpointHom B).KanComplex := catInfinity.kanComplex_hom _ _
  have hComm : CoherentNerveTetrahedronCommutes B :=
    (exists_nerveTetrahedron_iff_coherentNerveTetrahedronCommutes B).1 ⟨⟨σ, rfl⟩⟩
  let hHom03 : endpointHom B = (C₀ ⟶[SSet.{u + 2}] C₃) :=
    congrArg₂ (fun x y : catInfinitySimplicial.{u + 1} ↦ x ⟶[SSet.{u + 2}] y) hV0 hV3
  let mkB (t : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}) := (boundary 2).ι ≫ t
  let e₂ := catInfinity.twoSimplexEquiv.{u + 1} (mkB (stdSimplex.δ 2 ≫ σ))
    (by dsimp only [mkB]; rw [← Category.assoc, boundary.ι_ι]; exact h01_2)
    (by dsimp only [mkB]; rw [← Category.assoc, boundary.ι_ι]; exact h13_2)
    (by dsimp only [mkB]; rw [← Category.assoc, boundary.ι_ι]; exact h03_2)
    ⟨stdSimplex.δ 2 ≫ σ, rfl⟩
  let e₀ := catInfinity.twoSimplexEquiv.{u + 1} (mkB (stdSimplex.δ 0 ≫ σ))
    (by dsimp only [mkB]; rw [← Category.assoc, boundary.ι_ι]; exact h12_0)
    (by dsimp only [mkB]; rw [← Category.assoc, boundary.ι_ι]; exact h23)
    (by dsimp only [mkB]; rw [← Category.assoc, boundary.ι_ι]; exact h13)
    ⟨stdSimplex.δ 0 ≫ σ, rfl⟩
  let e₁ := catInfinity.twoSimplexEquiv.{u + 1} (mkB (stdSimplex.δ 1 ≫ σ))
    (by dsimp only [mkB]; rw [← Category.assoc, boundary.ι_ι]; exact h02_1)
    (by dsimp only [mkB]; rw [← Category.assoc, boundary.ι_ι]; exact h23_1)
    (by dsimp only [mkB]; rw [← Category.assoc, boundary.ι_ι]; exact h03)
    ⟨stdSimplex.δ 1 ≫ σ, rfl⟩
  let e₃ := catInfinity.twoSimplexEquiv.{u + 1} (mkB (stdSimplex.δ 3 ≫ σ))
    (by dsimp only [mkB]; rw [← Category.assoc, boundary.ι_ι]; exact h01)
    (by dsimp only [mkB]; rw [← Category.assoc, boundary.ι_ι]; exact h12)
    (by dsimp only [mkB]; rw [← Category.assoc, boundary.ι_ι]; exact h02)
    ⟨stdSimplex.δ 3 ≫ σ, rfl⟩
  let e0L : Edge ((catInfinity.homVertexEquiv.{u + 1} C₀ C₃).symm (f₀₁ ≫ f₁₃))
                 ((catInfinity.homVertexEquiv.{u + 1} C₀ C₃).symm (f₀₁ ≫ f₁₂ ≫ f₂₃)) :=
    (enrichedCompositionEdge (Edge.id ((catInfinity.homVertexEquiv.{u + 1} C₀ C₁).symm f₀₁)) e₀).ofEq
      (catInfinity.homVertexEquiv_symm_comp f₀₁ f₁₃)
      (catInfinity.homVertexEquiv_symm_comp f₀₁ (f₁₂ ≫ f₂₃))
  let e3R : Edge ((catInfinity.homVertexEquiv.{u + 1} C₀ C₃).symm (f₀₂ ≫ f₂₃))
                 ((catInfinity.homVertexEquiv.{u + 1} C₀ C₃).symm (f₀₁ ≫ f₁₂ ≫ f₂₃)) :=
    (enrichedCompositionEdge e₃ (Edge.id ((catInfinity.homVertexEquiv.{u + 1} C₂ C₃).symm f₂₃))).ofEq
      (catInfinity.homVertexEquiv_symm_comp f₀₂ f₂₃)
      ((catInfinity.homVertexEquiv_symm_comp (f₀₁ ≫ f₁₂) f₂₃).trans
        (congrArg (catInfinity.homVertexEquiv.{u + 1} C₀ C₃).symm (Category.assoc f₀₁ f₁₂ f₂₃)))
  have hSide_2 : coherentNerveTetrahedronSide B 1 0 ≫ eqToHom hHom03 =
      SSet.yonedaEquiv.symm e₂.edge :=
    tetra_trianglePath_eq_twoSimplex 2 h01_2 h13_2 h03_2 hV0 hV3
  have hSide_1 : coherentNerveTetrahedronSide B 0 0 ≫ eqToHom hHom03 =
      SSet.yonedaEquiv.symm e₁.edge :=
    tetra_trianglePath_eq_twoSimplex 1 h02_1 h23_1 h03 hV0 hV3
  have hSide_0 : coherentNerveTetrahedronSide B 0 1 ≫ eqToHom hHom03 =
      SSet.yonedaEquiv.symm e0L.edge := by
    change (lift (edgePath 0 1 (by decide) ≫ tetraFaceMap B 3 0 1)
          (trianglePath ≫ tetraFaceMap B 0 0 2) ≫
          eComp SSet.{u + 2} (tetraVertex B 0) (tetraVertex B 1) (tetraVertex B 3)) ≫
        eqToHom hHom03 = _
    rw [eComp_eqToHom_cast hV0 hV1 hV3, Category.assoc,
      tetra_shortEdge_eq_const 3 0 1 (by decide) 2 f₀₁ hV0 hV1 rfl rfl h01,
      tetra_trianglePath_eq_twoSimplex 0 h12_0 h23 h13 hV1 hV3]
    exact (enrichedCompositionEdge_const_left f₀₁ e₀).symm
  have hSide_3 : coherentNerveTetrahedronSide B 1 1 ≫ eqToHom hHom03 =
      SSet.yonedaEquiv.symm e3R.edge := by
    change (lift (trianglePath ≫ tetraFaceMap B 3 0 2)
          (edgePath 1 2 (by decide) ≫ tetraFaceMap B 0 1 2) ≫
          eComp SSet.{u + 2} (tetraVertex B 0) (tetraVertex B 2) (tetraVertex B 3)) ≫
        eqToHom hHom03 = _
    rw [eComp_eqToHom_cast hV0 hV2 hV3,
      tetra_trianglePath_eq_twoSimplex 3 h01 h12 h02 hV0 hV2,
      Category.assoc (edgePath 1 2 (by decide)),
      tetra_shortEdge_eq_const 0 1 2 (by decide) 0 f₂₃ hV2 hV3 rfl rfl h23]
    exact (enrichedCompositionEdge_const_right f₂₃ e₃).symm
  have hFgSq : SSet.FundamentalGroupoid.homMk e₂ ≫ SSet.FundamentalGroupoid.homMk e0L =
      SSet.FundamentalGroupoid.homMk e₁ ≫ SSet.FundamentalGroupoid.homMk e3R :=
    tetraSquare_map_commutes hComm (eqToHom hHom03) e₂ e0L e₁ e3R hSide_2 hSide_0 hSide_1 hSide_3
  have hNatSq := natIsoOfHomEdge_square e₂ e0L e₁ e3R hFgSq
  have hW0 := natIsoOfHomEdge_whiskerLeft f₀₁ e₀ e0L (enrichedCompositionEdge_const_left f₀₁ e₀)
  have hW3 := natIsoOfHomEdge_whiskerRight f₂₃ e₃ e3R (enrichedCompositionEdge_const_right f₂₃ e₃)
  rw [natIsoOfTwoSimplex_eq_natIsoOfHomEdge, natIsoOfTwoSimplex_eq_natIsoOfHomEdge,
    natIsoOfTwoSimplex_eq_natIsoOfHomEdge, natIsoOfTwoSimplex_eq_natIsoOfHomEdge]
  ext x
  have hNatApp := congrArg (fun α : mapHomotopyCategory f₀₃ ≅
      mapHomotopyCategory (f₀₁ ≫ f₁₂ ≫ f₂₃) ↦ α.hom.app x) hNatSq
  have hW0App := congrArg (fun α : mapHomotopyCategory (f₀₁ ≫ f₁₃) ≅
      mapHomotopyCategory (f₀₁ ≫ f₁₂ ≫ f₂₃) ↦ α.hom.app x) hW0
  have hW3App := congrArg (fun α : mapHomotopyCategory (f₀₂ ≫ f₂₃) ≅
      mapHomotopyCategory (f₀₁ ≫ f₁₂ ≫ f₂₃) ↦ α.hom.app x) hW3
  change ((natIsoOfHomEdge e₂).hom.app x ≫ (eqToIso (map_comp_eq f₀₁ f₁₃)).hom.app x) ≫
      ((natIsoOfHomEdge e₀).hom.app ((mapHomotopyCategory f₀₁).obj x) ≫
        (eqToIso (map_comp_eq f₁₂ f₂₃)).hom.app ((mapHomotopyCategory f₀₁).obj x)) ≫
      𝟙 _ =
    ((natIsoOfHomEdge e₁).hom.app x ≫ (eqToIso (map_comp_eq f₀₂ f₂₃)).hom.app x) ≫
      (mapHomotopyCategory f₂₃).map ((natIsoOfHomEdge e₃).hom.app x ≫
        (eqToIso (map_comp_eq f₀₁ f₁₂)).hom.app x)
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app] at hNatApp hW0App hW3App
  rw [hW0App, hW3App] at hNatApp
  simp only [Functor.map_comp, eqToIso.hom, eqToHom_app, eqToHom_map, Category.comp_id,
    Category.assoc] at hNatApp ⊢
  have hC := congrArg (· ≫ eqToHom (congrArg
      (fun F : C₀.1.HomotopyCategory ⥤ C₃.1.HomotopyCategory ↦ F.obj x)
      (by rw [map_comp_eq f₀₁ (f₁₂ ≫ f₂₃), map_comp_eq f₁₂ f₂₃]))) hNatApp
  simp only [eqToHom_refl, Category.comp_id] at hC
  exact hC

private theorem natIsoOfTwoSimplex_of_constant_path {C₀ C₁ C₂ : SmallQuasicategory.{u + 1}}
    {f : C₀.1 ⟶ C₁.1} {g : C₁.1 ⟶ C₂.1} {h : C₀.1 ⟶ C₂.1}
    (τ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
    (hf : stdSimplex.δ (2 : Fin 3) ≫ τ = ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f).val)
    (hg : stdSimplex.δ (0 : Fin 3) ≫ τ = ((catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm g).val)
    (hh : stdSimplex.δ (1 : Fin 3) ≫ τ = ((catInfinity.edgeEquiv.{u + 1} C₀ C₂).symm h).val)
    (hconst : ∃ a, coherentNerveTrianglePath τ = SSet.const a) :
    ∃ hfg : h = f ≫ g,
      natIsoOfTwoSimplex τ hf hg hh =
        eqToIso (congrArg mapHomotopyCategory hfg) ≪≫ eqToIso (map_comp_eq f g) := by
  obtain ⟨k, hk⟩ := twoSimplexEquiv_edge_eq_path τ hf hg hh
  obtain ⟨a, ha⟩ := hconst
  rw [ha, SSet.const_comp] at hk
  let b := (boundary 2).ι ≫ τ
  let e' := catInfinity.twoSimplexEquiv.{u + 1} b
    (by dsimp only [b]; rw [← Category.assoc, boundary.ι_ι]; exact hf)
    (by dsimp only [b]; rw [← Category.assoc, boundary.ι_ι]; exact hg)
    (by dsimp only [b]; rw [← Category.assoc, boundary.ι_ι]; exact hh) ⟨τ, rfl⟩
  have he' : e'.edge = (Edge.id ((eqToHom k).app (op ⦋0⦌) a)).edge := by
    have := congrArg SSet.yonedaEquiv hk
    rw [Equiv.apply_symm_apply, yonedaEquiv_const_path] at this
    exact this
  have hfg_v : (catInfinity.homVertexEquiv.{u + 1} C₀ C₂).symm h =
      (catInfinity.homVertexEquiv.{u + 1} C₀ C₂).symm (f ≫ g) := by
    have hs := e'.src_eq.symm.trans ((congrArg ((C₀ ⟶[SSet.{u + 2}] C₂).δ 1) he').trans
      (Edge.id _).src_eq)
    have ht := e'.tgt_eq.symm.trans ((congrArg ((C₀ ⟶[SSet.{u + 2}] C₂).δ 0) he').trans
      (Edge.id _).tgt_eq)
    exact hs.trans ht.symm
  have hfg : h = f ≫ g := (catInfinity.homVertexEquiv.{u + 1} C₀ C₂).symm.injective hfg_v
  subst hfg
  refine ⟨rfl, ?_⟩
  rw [natIsoOfTwoSimplex_eq_natIsoOfHomEdge]
  have hEdgeId : e' = Edge.id ((catInfinity.homVertexEquiv.{u + 1} C₀ C₂).symm (f ≫ g)) := by
    apply Edge.ext
    rw [he']
    have hs : (eqToHom k).app (op ⦋0⦌) a = (catInfinity.homVertexEquiv.{u + 1} C₀ C₂).symm (f ≫ g) :=
      ((Edge.id _).src_eq.symm.trans (congrArg ((C₀ ⟶[SSet.{u + 2}] C₂).δ 1) he'.symm)).trans e'.src_eq
    rw [hs]
  change natIsoOfHomEdge e' ≪≫ _ = _
  rw [hEdgeId, natIsoOfHomEdge_id, eqToIso_refl]

private theorem coherentNerveTrianglePath_ordinaryToSimplicialNerve
    {D : SmallSimplicialCategory.{u + 2}}
    (c : (nerve (ForgetEnrichment SSet.{u + 2} D)) _⦋2⦌) :
    ∃ a, coherentNerveTrianglePath (SSet.yonedaEquiv.symm
      ((ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} D)).app (op ⦋2⦌) c)) =
      SSet.const a := by
  let τ := SSet.yonedaEquiv.symm
    ((ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} D)).app (op ⦋2⦌) c)
  have hYon : SSet.yonedaEquiv τ = ordinaryChainSimplex c := Equiv.apply_symm_apply _ _
  have hMap := ordinaryChainSimplex_map c (node 0) (node 2) (by decide : (0 : Fin 3) ≤ 2)
  have hGen : ∀ (G : cosimplicialThickening.{u + 2}.obj ⦋2⦌ ⟶ D)
      (hG : G = ordinaryChainSimplex c),
      ∃ a, trianglePath ≫ G.map (node 0) (node 2) = SSet.const a := by
    rintro G rfl
    rw [hMap, ← Category.assoc]
    have hUnit : trianglePath ≫ toUnit (node (0 : Fin 3) ⟶[SSet.{u + 2}] node 2) =
        toUnit (Δ[1] : SSet.{u + 2}) :=
      SemiCartesianMonoidalCategory.toUnit_unique _ _
    rw [hUnit, ← const_app_eq_toUnit_comp]
    exact ⟨_, rfl⟩
  exact hGen (SSet.yonedaEquiv τ) hYon

private theorem strictSquareIso_eq_of_const_isos
    {A B C D : SSet.{u + 1}}
    {t : A ⟶ B} {r : B ⟶ D} {l : A ⟶ C} {b : C ⟶ D} {d : A ⟶ D}
    (iU : mapHomotopyCategory d ≅ mapHomotopyCategory t ⋙ mapHomotopyCategory r)
    (iL : mapHomotopyCategory d ≅ mapHomotopyCategory l ⋙ mapHomotopyCategory b)
    (hUeq : d = t ≫ r) (hLeq : d = l ≫ b)
    (hU : iU = eqToIso (congrArg mapHomotopyCategory hUeq) ≪≫ eqToIso (map_comp_eq t r))
    (hL : iL = eqToIso (congrArg mapHomotopyCategory hLeq) ≪≫ eqToIso (map_comp_eq l b)) :
    iU.symm ≪≫ iL = strictSquareIso (hUeq.symm.trans hLeq) := by
  subst hU hL hUeq
  unfold strictSquareIso
  ext x
  simp [eqToIso, eqToHom_app, eqToHom_trans]

/-- For a square `σ : Δ[1] ⊗ Δ[1] ⟶ rTop.{u}` whose image in `largeCatInfinity.{u}` factors
through `ordinaryToSimplicialNerve` (i.e., arises from a strictly commutative square in
`ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}`), `toposSquareIso σ` coincides with
`strictSquareIso w`. -/
theorem toposSquareIso_of_ordinary
    (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hOrd : ∃ g : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶
        nerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}),
      g ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}) =
        σ ≫ rTop.ι) :
    ∃ (w : squareTop σ ≫ squareRight σ = squareLeft σ ≫ squareBottom σ),
      toposSquareIso σ = strictSquareIso w := by
  obtain ⟨g, hg⟩ := hOrd
  have hConst (t : (Δ[2] : SSet.{u + 2}) ⟶ (Δ[1] : SSet.{u + 2}) ⊗ Δ[1]) :
      ∃ a, coherentNerveTrianglePath (t ≫ σ ≫ rTop.ι) = SSet.const a := by
    rw [← hg, ← Category.assoc]
    have hEq : (t ≫ g) ≫
        ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}) =
        SSet.yonedaEquiv.symm
          ((ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})).app
            (op ⦋2⦌) (SSet.yonedaEquiv (t ≫ g))) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hEq]
    exact coherentNerveTrianglePath_ordinaryToSimplicialNerve (SSet.yonedaEquiv (t ≫ g))
  obtain ⟨hUeq, hUiso⟩ := natIsoOfTwoSimplex_of_constant_path
    (squareUpperTriangle ≫ σ ≫ rTop.ι)
    (by
      rw [← Category.assoc, δ_two_squareUpperTriangle, ← Category.assoc]
      exact coherentEdge_eq_symm (squareTopEdge σ ≫ rTop.ι)
        (squareTopEdge_src σ) (squareTopEdge_tgt σ))
    (by
      rw [← Category.assoc, δ_zero_squareUpperTriangle, ← Category.assoc]
      exact coherentEdge_eq_symm (squareRightEdge σ ≫ rTop.ι)
        (squareRightEdge_src σ) (squareRightEdge_tgt σ))
    (by
      rw [← Category.assoc, δ_one_squareUpperTriangle, ← Category.assoc]
      exact coherentEdge_eq_symm (squareDiagEdge σ ≫ rTop.ι)
        (squareDiagEdge_src σ) (squareDiagEdge_tgt σ))
    (hConst squareUpperTriangle)
  obtain ⟨hLeq, hLiso⟩ := natIsoOfTwoSimplex_of_constant_path
    (squareLowerTriangle ≫ σ ≫ rTop.ι)
    (by
      rw [← Category.assoc, δ_two_squareLowerTriangle, ← Category.assoc]
      exact coherentEdge_eq_symm (squareLeftEdge σ ≫ rTop.ι)
        (squareLeftEdge_src σ) (squareLeftEdge_tgt σ))
    (by
      rw [← Category.assoc, δ_zero_squareLowerTriangle, ← Category.assoc]
      exact coherentEdge_eq_symm (squareBottomEdge σ ≫ rTop.ι)
        (squareBottomEdge_src σ) (squareBottomEdge_tgt σ))
    (by
      rw [← Category.assoc, δ_one_squareLowerTriangle, ← Category.assoc]
      exact coherentEdge_eq_symm (squareDiagEdge σ ≫ rTop.ι)
        (squareDiagEdge_src σ) (squareDiagEdge_tgt σ))
    (hConst squareLowerTriangle)
  exact ⟨hUeq.symm.trans hLeq, strictSquareIso_eq_of_const_isos _ _ hUeq hLeq hUiso hLiso⟩

end ThreeSimplexCoherence

/-! ### Section 4: Horizontal Prism Coherence for `P : Δ[2] ⊗ Δ[1] ⟶ rTop.{u}` -/

section HorizontalPrism

variable (P : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})

private def hPrismSimplexHom1 (k : Fin 3) : ⦋3⦌ ⟶ ⦋2⦌ :=
  match k with
  | 0 => SimplexCategory.Hom.mk ⟨![0, 1, 2, 2], by decide⟩
  | 1 => SimplexCategory.Hom.mk ⟨![0, 1, 1, 2], by decide⟩
  | 2 => SimplexCategory.Hom.mk ⟨![0, 0, 1, 2], by decide⟩

private def hPrismSimplexHom2 (k : Fin 3) : ⦋3⦌ ⟶ ⦋1⦌ :=
  match k with
  | 0 => SimplexCategory.Hom.mk ⟨![0, 0, 0, 1], by decide⟩
  | 1 => SimplexCategory.Hom.mk ⟨![0, 0, 1, 1], by decide⟩
  | 2 => SimplexCategory.Hom.mk ⟨![0, 1, 1, 1], by decide⟩

/-- The three 3-simplices decomposing `Δ[2] ⊗ Δ[1]`:
- `0`: `(0,0) → (1,0) → (2,0) → (2,1)`
- `1`: `(0,0) → (1,0) → (1,1) → (2,1)`
- `2`: `(0,0) → (0,1) → (1,1) → (2,1)`. -/
private def hPrismSimplex (k : Fin 3) : (Δ[3] : SSet.{u + 2}) ⟶ (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] :=
  lift (stdSimplex.map (hPrismSimplexHom1 k)) (stdSimplex.map (hPrismSimplexHom2 k))

private theorem natIsoOfTwoSimplex_congr
    {C₀ C₁ C₂ : SmallQuasicategory.{u + 1}}
    {f : C₀.1 ⟶ C₁.1} {g : C₁.1 ⟶ C₂.1} {h : C₀.1 ⟶ C₂.1}
    {τ₁ τ₂ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}} (hτ : τ₁ = τ₂)
    (hf₁ : stdSimplex.δ (2 : Fin 3) ≫ τ₁ = ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f).val)
    (hg₁ : stdSimplex.δ (0 : Fin 3) ≫ τ₁ = ((catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm g).val)
    (hh₁ : stdSimplex.δ (1 : Fin 3) ≫ τ₁ = ((catInfinity.edgeEquiv.{u + 1} C₀ C₂).symm h).val)
    (hf₂ : stdSimplex.δ (2 : Fin 3) ≫ τ₂ = ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f).val)
    (hg₂ : stdSimplex.δ (0 : Fin 3) ≫ τ₂ = ((catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm g).val)
    (hh₂ : stdSimplex.δ (1 : Fin 3) ≫ τ₂ = ((catInfinity.edgeEquiv.{u + 1} C₀ C₂).symm h).val) :
    natIsoOfTwoSimplex τ₁ hf₁ hg₁ hh₁ = natIsoOfTwoSimplex τ₂ hf₂ hg₂ hh₂ := by
  subst hτ; rfl

private theorem edgeFunctor_transport_eq {e₁ e₂ : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}}
    (he : e₁ = e₂) {A B A' B' : SmallQuasicategory.{u + 1}} (hA : A = A') (hB : B = B')
    (hs₁ : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv e₁)) = A)
    (ht₁ : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv e₁)) = B)
    (hs₂ : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv e₂)) = A')
    (ht₂ : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv e₂)) = B') :
    eqToHom (congrArg Subtype.val hs₁).symm ≫ edgeFunctor (SSet.yonedaEquiv e₁) ≫
      eqToHom (congrArg Subtype.val ht₁) =
    eqToHom (congrArg Subtype.val hA) ≫
      (eqToHom (congrArg Subtype.val hs₂).symm ≫ edgeFunctor (SSet.yonedaEquiv e₂) ≫
        eqToHom (congrArg Subtype.val ht₂)) ≫
      eqToHom (congrArg Subtype.val hB).symm := by
  subst he hA hB; simp

private theorem exists_adj_of_eqToHom_conj {X X' Y Y' : SSet.{u + 1}} (hX : X = X') (hY : Y = Y')
    {f : X ⟶ Y} {g : X' ⟶ Y'} (hf : f = eqToHom hX ≫ g ≫ eqToHom hY.symm)
    (L : Y.HomotopyCategory ⥤ X.HomotopyCategory) (a : L ⊣ mapHomotopyCategory f) :
    ∃ L' : Y'.HomotopyCategory ⥤ X'.HomotopyCategory, Nonempty (L' ⊣ mapHomotopyCategory g) := by
  subst hX hY
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf; subst hf
  exact ⟨L, ⟨a⟩⟩

private theorem catEquiv_of_eqToHom_conj {X X' Y Y' : SSet.{u + 1}} (hX : X = X') (hY : Y = Y')
    {f : X ⟶ Y} {g : X' ⟶ Y'} (hf : f = eqToHom hX ≫ g ≫ eqToHom hY.symm)
    (h : SSet.categoricalEquivalences f) : SSet.categoricalEquivalences g := by
  subst hX hY
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf; subst hf; exact h

private theorem isLeftAdjointableSquare_of_twoSimplices_congr
    {A B D E A' B' D' E' : SmallQuasicategory.{u + 1}}
    (eA : A = A') (eB : B = B') (eD : D = D') (eE : E = E')
    {t : A.1 ⟶ B.1} {r : B.1 ⟶ E.1} {l : A.1 ⟶ D.1} {b : D.1 ⟶ E.1} {d : A.1 ⟶ E.1}
    {t' : A'.1 ⟶ B'.1} {r' : B'.1 ⟶ E'.1} {l' : A'.1 ⟶ D'.1} {b' : D'.1 ⟶ E'.1} {d' : A'.1 ⟶ E'.1}
    (ht : t = eqToHom (congrArg Subtype.val eA) ≫ t' ≫ eqToHom (congrArg Subtype.val eB).symm)
    (hr : r = eqToHom (congrArg Subtype.val eB) ≫ r' ≫ eqToHom (congrArg Subtype.val eE).symm)
    (hl : l = eqToHom (congrArg Subtype.val eA) ≫ l' ≫ eqToHom (congrArg Subtype.val eD).symm)
    (hb : b = eqToHom (congrArg Subtype.val eD) ≫ b' ≫ eqToHom (congrArg Subtype.val eE).symm)
    (hd : d = eqToHom (congrArg Subtype.val eA) ≫ d' ≫ eqToHom (congrArg Subtype.val eE).symm)
    {sU sL sU' sL' : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}}
    (hsU : sU = sU') (hsL : sL = sL')
    (hu2 : stdSimplex.δ 2 ≫ sU = ((catInfinity.edgeEquiv.{u + 1} A B).symm t).val)
    (hu0 : stdSimplex.δ 0 ≫ sU = ((catInfinity.edgeEquiv.{u + 1} B E).symm r).val)
    (hu1 : stdSimplex.δ 1 ≫ sU = ((catInfinity.edgeEquiv.{u + 1} A E).symm d).val)
    (hl2 : stdSimplex.δ 2 ≫ sL = ((catInfinity.edgeEquiv.{u + 1} A D).symm l).val)
    (hl0 : stdSimplex.δ 0 ≫ sL = ((catInfinity.edgeEquiv.{u + 1} D E).symm b).val)
    (hl1 : stdSimplex.δ 1 ≫ sL = ((catInfinity.edgeEquiv.{u + 1} A E).symm d).val)
    (hu2' : stdSimplex.δ 2 ≫ sU' = ((catInfinity.edgeEquiv.{u + 1} A' B').symm t').val)
    (hu0' : stdSimplex.δ 0 ≫ sU' = ((catInfinity.edgeEquiv.{u + 1} B' E').symm r').val)
    (hu1' : stdSimplex.δ 1 ≫ sU' = ((catInfinity.edgeEquiv.{u + 1} A' E').symm d').val)
    (hl2' : stdSimplex.δ 2 ≫ sL' = ((catInfinity.edgeEquiv.{u + 1} A' D').symm l').val)
    (hl0' : stdSimplex.δ 0 ≫ sL' = ((catInfinity.edgeEquiv.{u + 1} D' E').symm b').val)
    (hl1' : stdSimplex.δ 1 ≫ sL' = ((catInfinity.edgeEquiv.{u + 1} A' E').symm d').val) :
    IsLeftAdjointableSquare ((natIsoOfTwoSimplex sU hu2 hu0 hu1).symm ≪≫ natIsoOfTwoSimplex sL hl2 hl0 hl1) ↔
    IsLeftAdjointableSquare ((natIsoOfTwoSimplex sU' hu2' hu0' hu1').symm ≪≫ natIsoOfTwoSimplex sL' hl2' hl0' hl1') := by
  subst eA eB eD eE hsU hsL
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at ht hr hl hb hd
  subst ht hr hl hb hd
  exact Iff.rfl

private theorem horizontalPrism_iso_algebra
    {A₀ A₁ A₂ B₀ B₁ B₂ : Type*} [Category* A₀] [Category* A₁] [Category* A₂]
    [Category* B₀] [Category* B₁] [Category* B₂]
    {q₁' : A₀ ⥤ A₁} {q₂' : A₁ ⥤ A₂} {q₃' : A₀ ⥤ A₂}
    {q₁ : B₀ ⥤ B₁} {q₂ : B₁ ⥤ B₂} {q₃ : B₀ ⥤ B₂}
    {p₀ : A₀ ⥤ B₀} {p₁ : A₁ ⥤ B₁} {p₂ : A₂ ⥤ B₂}
    {dL : A₀ ⥤ B₁} {dR : A₁ ⥤ B₂} {dO : A₀ ⥤ B₂}
    {T_top : q₃' ≅ q₁' ⋙ q₂'} {U_R : dR ≅ q₂' ⋙ p₂} {U_O : dO ≅ q₃' ⋙ p₂}
    {M₁ : dO ≅ q₁' ⋙ dR} {U_L : dL ≅ q₁' ⋙ p₁} {L_R : dR ≅ p₁ ⋙ q₂}
    {M₂ : dO ≅ dL ⋙ q₂} {L_L : dL ≅ p₀ ⋙ q₁} {T_bot : q₃ ≅ q₁ ⋙ q₂}
    {L_O : dO ≅ p₀ ⋙ q₃}
    (eq0 : M₁ ≪≫ Functor.isoWhiskerLeft q₁' U_R ≪≫ (Functor.associator _ _ _).symm =
      U_O ≪≫ Functor.isoWhiskerRight T_top p₂)
    (eq1 : M₁ ≪≫ Functor.isoWhiskerLeft q₁' L_R ≪≫ (Functor.associator _ _ _).symm =
      M₂ ≪≫ Functor.isoWhiskerRight U_L q₂)
    (eq2 : L_O ≪≫ Functor.isoWhiskerLeft p₀ T_bot ≪≫ (Functor.associator _ _ _).symm =
      M₂ ≪≫ Functor.isoWhiskerRight L_L q₂) :
    U_O.symm ≪≫ L_O = Functor.isoWhiskerRight T_top p₂ ≪≫
      (Functor.associator q₁' q₂' p₂ ≪≫
        Functor.isoWhiskerLeft q₁' (U_R.symm ≪≫ L_R) ≪≫
        (Functor.associator q₁' p₁ q₂).symm ≪≫
        Functor.isoWhiskerRight (U_L.symm ≪≫ L_L) q₂ ≪≫
        Functor.associator p₀ q₁ q₂) ≪≫
      Functor.isoWhiskerLeft p₀ T_bot.symm := by
  ext x
  have h0 := congrArg (fun α ↦ α.hom.app x) eq0
  have h1 := congrArg (fun α ↦ α.hom.app x) eq1
  have h2 := congrArg (fun α ↦ α.hom.app x) eq2
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.comp_id, Category.id_comp,
    Functor.comp_obj] at h0 h1 h2 ⊢
  have h0' : p₂.map (T_top.hom.app x) ≫ U_R.inv.app (q₁'.obj x) = U_O.inv.app x ≫ M₁.hom.app x := by
    rw [← cancel_epi (U_O.hom.app x), ← cancel_mono (U_R.hom.app (q₁'.obj x))]
    simp only [Category.assoc, Iso.inv_hom_id_app, Iso.hom_inv_id_app_assoc]
    erw [Category.comp_id]
    exact h0.symm
  have h2' : M₂.hom.app x ≫ q₂.map (L_L.hom.app x) ≫ T_bot.inv.app (p₀.obj x) = L_O.hom.app x := by
    rw [← Category.assoc, ← h2, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  simp only [Category.assoc]
  rw [← Category.assoc (p₂.map (T_top.hom.app x)), h0', Category.assoc (U_O.inv.app x),
    ← Category.assoc (M₁.hom.app x), h1, Functor.map_comp, Category.assoc (M₂.hom.app x),
    Category.assoc (q₂.map (U_L.inv.app x)), ← Category.assoc (q₂.map (U_L.hom.app x)),
    ← Functor.map_comp, Iso.hom_inv_id_app, q₂.map_id, Category.id_comp, h2']

private theorem leftSquareInclusion_app_zero (a b : Fin 2) :
    (leftSquareInclusion.{u}).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm a, stdSimplex.obj₀Equiv.symm b) =
      (stdSimplex.obj₀Equiv.symm a.castSucc, stdSimplex.obj₀Equiv.symm b) := by
  fin_cases a <;> fin_cases b <;>
    (apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl)

private theorem rightSquareInclusion_app_zero (a b : Fin 2) :
    (rightSquareInclusion.{u}).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm a, stdSimplex.obj₀Equiv.symm b) =
      (stdSimplex.obj₀Equiv.symm a.succ, stdSimplex.obj₀Equiv.symm b) := by
  fin_cases a <;> fin_cases b <;>
    (apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl)

private theorem outerSquareInclusion_app_zero (a b : Fin 2) :
    (outerSquareInclusion.{u}).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm a, stdSimplex.obj₀Equiv.symm b) =
      (stdSimplex.obj₀Equiv.symm (if a = 0 then 0 else 2), stdSimplex.obj₀Equiv.symm b) := by
  fin_cases a <;> fin_cases b <;>
    (apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl)

private def hPrismVertex (i : Fin 3) (j : Fin 2) : (largeCatInfinity.{u}) _⦋0⦌ :=
  (P ≫ rTop.ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j)

private def hPrismObj (i : Fin 3) (j : Fin 2) : SmallQuasicategory.{u + 1} :=
  catInfinity.vertexEquiv.{u + 1} (hPrismVertex P i j)

private def hPrismEdge (i₁ i₂ : Fin 3) (h₁₂ : i₁ ≤ i₂) (j₁ j₂ : Fin 2) (hj : j₁ ≤ j₂) :
    (Δ[1] : SSet.{u + 2}) ⟶ (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] :=
  lift (stdSimplex.map (SimplexCategory.Hom.mk ⟨![i₁, i₂], by
          intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩))
       (stdSimplex.map (SimplexCategory.Hom.mk ⟨![j₁, j₂], by
          intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩))

private theorem hPrismEdge_src (i₁ i₂ : Fin 3) (h₁₂ : i₁ ≤ i₂) (j₁ j₂ : Fin 2) (hj : j₁ ≤ j₂) :
    catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1
        (SSet.yonedaEquiv (hPrismEdge i₁ i₂ h₁₂ j₁ j₂ hj ≫ P ≫ rTop.ι))) =
      hPrismObj P i₁ j₁ := by
  congr 1
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
  have hs : stdSimplex.δ (1 : Fin 2) ≫ hPrismEdge.{u} i₁ i₂ h₁₂ j₁ j₂ hj =
      SSet.const (stdSimplex.obj₀Equiv.symm i₁, stdSimplex.obj₀Equiv.symm j₁) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
  rw [hs, SSet.const_comp, SSet.yonedaEquiv_const]
  rfl

private theorem hPrismEdge_tgt (i₁ i₂ : Fin 3) (h₁₂ : i₁ ≤ i₂) (j₁ j₂ : Fin 2) (hj : j₁ ≤ j₂) :
    catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0
        (SSet.yonedaEquiv (hPrismEdge i₁ i₂ h₁₂ j₁ j₂ hj ≫ P ≫ rTop.ι))) =
      hPrismObj P i₂ j₂ := by
  congr 1
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
  have ht : stdSimplex.δ (0 : Fin 2) ≫ hPrismEdge.{u} i₁ i₂ h₁₂ j₁ j₂ hj =
      SSet.const (stdSimplex.obj₀Equiv.symm i₂, stdSimplex.obj₀Equiv.symm j₂) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
  rw [ht, SSet.const_comp, SSet.yonedaEquiv_const]
  rfl

private def hPrismFunc (i₁ i₂ : Fin 3) (h₁₂ : i₁ ≤ i₂) (j₁ j₂ : Fin 2) (hj : j₁ ≤ j₂) :
    (hPrismObj P i₁ j₁).1 ⟶ (hPrismObj P i₂ j₂).1 :=
  eqToHom (congrArg Subtype.val (hPrismEdge_src P i₁ i₂ h₁₂ j₁ j₂ hj)).symm ≫
    edgeFunctor (SSet.yonedaEquiv (hPrismEdge i₁ i₂ h₁₂ j₁ j₂ hj ≫ P ≫ rTop.ι)) ≫
    eqToHom (congrArg Subtype.val (hPrismEdge_tgt P i₁ i₂ h₁₂ j₁ j₂ hj))

private theorem hPrismFunc_edge (i₁ i₂ : Fin 3) (h₁₂ : i₁ ≤ i₂) (j₁ j₂ : Fin 2) (hj : j₁ ≤ j₂) :
    hPrismEdge i₁ i₂ h₁₂ j₁ j₂ hj ≫ P ≫ rTop.ι =
      ((catInfinity.edgeEquiv.{u + 1} (hPrismObj P i₁ j₁) (hPrismObj P i₂ j₂)).symm
        (hPrismFunc P i₁ i₂ h₁₂ j₁ j₂ hj)).val :=
  coherentEdge_eq_symm (hPrismEdge i₁ i₂ h₁₂ j₁ j₂ hj ≫ P ≫ rTop.ι)
    (hPrismEdge_src P i₁ i₂ h₁₂ j₁ j₂ hj) (hPrismEdge_tgt P i₁ i₂ h₁₂ j₁ j₂ hj)

private theorem hPrism_faceEq (k : Fin 3) (j : Fin 3) (l : Fin 4)
    (i₁ i₂ : Fin 3) (h₁₂ : i₁ ≤ i₂) (j₁ j₂ : Fin 2) (hj : j₁ ≤ j₂)
    (h10 : (SimplexCategory.δ j ≫ SimplexCategory.δ l ≫ hPrismSimplexHom1 k).toOrderHom 0 = i₁)
    (h11 : (SimplexCategory.δ j ≫ SimplexCategory.δ l ≫ hPrismSimplexHom1 k).toOrderHom 1 = i₂)
    (h20 : (SimplexCategory.δ j ≫ SimplexCategory.δ l ≫ hPrismSimplexHom2 k).toOrderHom 0 = j₁)
    (h21 : (SimplexCategory.δ j ≫ SimplexCategory.δ l ≫ hPrismSimplexHom2 k).toOrderHom 1 = j₂) :
    stdSimplex.δ j ≫ stdSimplex.δ l ≫ hPrismSimplex.{u} k ≫ P ≫ rTop.ι =
      ((catInfinity.edgeEquiv.{u + 1} (hPrismObj P i₁ j₁) (hPrismObj P i₂ j₂)).symm
        (hPrismFunc P i₁ i₂ h₁₂ j₁ j₂ hj)).val := by
  have h : stdSimplex.δ j ≫ stdSimplex.δ l ≫ hPrismSimplex.{u} k = hPrismEdge i₁ i₂ h₁₂ j₁ j₂ hj := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, hPrismSimplex, hPrismEdge, lift_fst]
      change stdSimplex.map (SimplexCategory.δ j) ≫ stdSimplex.map (SimplexCategory.δ l) ≫ _ = _
      rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
      congr 1; apply SimplexCategory.Hom.ext; ext t
      fin_cases t
      · exact congrArg Fin.val h10
      · exact congrArg Fin.val h11
    · simp only [Category.assoc, hPrismSimplex, hPrismEdge, lift_snd]
      change stdSimplex.map (SimplexCategory.δ j) ≫ stdSimplex.map (SimplexCategory.δ l) ≫ _ = _
      rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
      congr 1; apply SimplexCategory.Hom.ext; ext t
      fin_cases t
      · exact congrArg Fin.val h20
      · exact congrArg Fin.val h21
  have hAssoc : stdSimplex.δ j ≫ stdSimplex.δ l ≫ hPrismSimplex.{u} k ≫ P ≫ rTop.ι =
      (stdSimplex.δ j ≫ stdSimplex.δ l ≫ hPrismSimplex.{u} k) ≫ P ≫ rTop.ι := by
    simp only [Category.assoc]
  rw [hAssoc, h]
  exact hPrismFunc_edge P i₁ i₂ h₁₂ j₁ j₂ hj

private theorem δ_hPrismSimplex_eq {k₁ k₂ : Fin 3} {l₁ l₂ : Fin 4}
    (h1 : SimplexCategory.δ l₁ ≫ hPrismSimplexHom1 k₁ = SimplexCategory.δ l₂ ≫ hPrismSimplexHom1 k₂)
    (h2 : SimplexCategory.δ l₁ ≫ hPrismSimplexHom2 k₁ = SimplexCategory.δ l₂ ≫ hPrismSimplexHom2 k₂) :
    stdSimplex.δ l₁ ≫ hPrismSimplex.{u} k₁ = stdSimplex.δ l₂ ≫ hPrismSimplex.{u} k₂ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, hPrismSimplex, lift_fst]
    change stdSimplex.map (SimplexCategory.δ l₁) ≫ _ = stdSimplex.map (SimplexCategory.δ l₂) ≫ _
    rw [← stdSimplex.map_comp, ← stdSimplex.map_comp, h1]
  · simp only [Category.assoc, hPrismSimplex, lift_snd]
    change stdSimplex.map (SimplexCategory.δ l₁) ≫ _ = stdSimplex.map (SimplexCategory.δ l₂) ≫ _
    rw [← stdSimplex.map_comp, ← stdSimplex.map_comp, h2]

private theorem lift_comp_incl_eq_hPrismEdge {s : (Δ[1] : SSet.{u + 2}) ⟶ (Δ[1] : SSet.{u + 2}) ⊗ Δ[1]}
    {f : (Δ[1] : SSet.{u + 2}) ⟶ Δ[2]} {i₁ i₂ : Fin 3} (h₁₂ : i₁ ≤ i₂) (j₁ j₂ : Fin 2) (hj : j₁ ≤ j₂)
    {a₁ : ⦋1⦌ ⟶ ⦋1⦌} {a₂ : ⦋1⦌ ⟶ ⦋1⦌} {b₁ : ⦋1⦌ ⟶ ⦋2⦌}
    (hs1 : s ≫ fst _ _ = stdSimplex.map a₁) (hs2 : s ≫ snd _ _ = stdSimplex.map a₂)
    (hf : f = stdSimplex.map b₁)
    (h10 : (a₁ ≫ b₁).toOrderHom 0 = i₁) (h11 : (a₁ ≫ b₁).toOrderHom 1 = i₂)
    (h20 : a₂.toOrderHom 0 = j₁) (h21 : a₂.toOrderHom 1 = j₂) :
    s ≫ (f ▷ (Δ[1] : SSet.{u + 2})) = hPrismEdge.{u} i₁ i₂ h₁₂ j₁ j₂ hj := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, whiskerRight_fst, ← Category.assoc, hs1, hf, ← stdSimplex.map_comp]
    simp only [hPrismEdge, lift_fst]
    congr 1; apply SimplexCategory.Hom.ext; ext t
    fin_cases t
    · exact congrArg Fin.val h10
    · exact congrArg Fin.val h11
  · rw [Category.assoc, whiskerRight_snd, hs2]
    simp only [hPrismEdge, lift_snd]
    congr 1; apply SimplexCategory.Hom.ext; ext t
    fin_cases t
    · exact congrArg Fin.val h20
    · exact congrArg Fin.val h21

private theorem tri_comp_incl_eq_δ_hPrismSimplex
    {t : (Δ[2] : SSet.{u + 2}) ⟶ (Δ[1] : SSet.{u + 2}) ⊗ Δ[1]}
    {f : (Δ[1] : SSet.{u + 2}) ⟶ Δ[2]} {l : Fin 4} {k : Fin 3}
    {a₁ : ⦋2⦌ ⟶ ⦋1⦌} {a₂ : ⦋2⦌ ⟶ ⦋1⦌} {b₁ : ⦋1⦌ ⟶ ⦋2⦌}
    (ht1 : t ≫ fst _ _ = stdSimplex.map a₁) (ht2 : t ≫ snd _ _ = stdSimplex.map a₂)
    (hf : f = stdSimplex.map b₁)
    (h1 : a₁ ≫ b₁ = SimplexCategory.δ l ≫ hPrismSimplexHom1 k)
    (h2 : a₂ = SimplexCategory.δ l ≫ hPrismSimplexHom2 k) :
    t ≫ (f ▷ (Δ[1] : SSet.{u + 2})) = stdSimplex.δ l ≫ hPrismSimplex.{u} k := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, whiskerRight_fst, ← Category.assoc, ht1, hf, ← stdSimplex.map_comp, h1]
    simp only [Category.assoc, hPrismSimplex, lift_fst]
    change _ = stdSimplex.map (SimplexCategory.δ l) ≫ stdSimplex.map (hPrismSimplexHom1 k)
    rw [← stdSimplex.map_comp]
  · rw [Category.assoc, whiskerRight_snd, ht2, h2]
    simp only [Category.assoc, hPrismSimplex, lift_snd]
    change _ = stdSimplex.map (SimplexCategory.δ l) ≫ stdSimplex.map (hPrismSimplexHom2 k)
    rw [← stdSimplex.map_comp]

private theorem squareUpperTriangle_fst :
    squareUpperTriangle.{u} ≫ fst _ _ =
      stdSimplex.map (SimplexCategory.Hom.mk ⟨![0, 1, 1], by decide⟩) :=
  lift_fst _ _

private theorem squareUpperTriangle_snd :
    squareUpperTriangle.{u} ≫ snd _ _ =
      stdSimplex.map (SimplexCategory.Hom.mk ⟨![0, 0, 1], by decide⟩) :=
  lift_snd _ _

private theorem squareLowerTriangle_fst :
    squareLowerTriangle.{u} ≫ fst _ _ =
      stdSimplex.map (SimplexCategory.Hom.mk ⟨![0, 0, 1], by decide⟩) :=
  lift_fst _ _

private theorem squareLowerTriangle_snd :
    squareLowerTriangle.{u} ≫ snd _ _ =
      stdSimplex.map (SimplexCategory.Hom.mk ⟨![0, 1, 1], by decide⟩) :=
  lift_snd _ _

private theorem hPrism_sqIff {σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}}
    {i₀ i₁ : Fin 3} (h01 : i₀ ≤ i₁)
    (h00 : squareCornerVertex σ 0 0 = hPrismVertex P i₀ 0)
    (h10 : squareCornerVertex σ 1 0 = hPrismVertex P i₁ 0)
    (h01' : squareCornerVertex σ 0 1 = hPrismVertex P i₀ 1)
    (h11 : squareCornerVertex σ 1 1 = hPrismVertex P i₁ 1)
    (hTopE : squareTopEdge σ ≫ rTop.ι = hPrismEdge i₀ i₁ h01 0 0 (by decide) ≫ P ≫ rTop.ι)
    (hBotE : squareBottomEdge σ ≫ rTop.ι = hPrismEdge i₀ i₁ h01 1 1 (by decide) ≫ P ≫ rTop.ι)
    (hLeftE : squareLeftEdge σ ≫ rTop.ι = hPrismEdge i₀ i₀ (le_refl _) 0 1 (by decide) ≫ P ≫ rTop.ι)
    (hRightE : squareRightEdge σ ≫ rTop.ι = hPrismEdge i₁ i₁ (le_refl _) 0 1 (by decide) ≫ P ≫ rTop.ι)
    (hDiagE : squareDiagEdge σ ≫ rTop.ι = hPrismEdge i₀ i₁ h01 0 1 (by decide) ≫ P ≫ rTop.ι)
    {τU τL : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}}
    (hτU : squareUpperTriangle ≫ σ ≫ rTop.ι = τU)
    (hτL : squareLowerTriangle ≫ σ ≫ rTop.ι = τL)
    (hU2 : stdSimplex.δ (2 : Fin 3) ≫ τU =
      ((catInfinity.edgeEquiv.{u + 1} (hPrismObj P i₀ 0) (hPrismObj P i₁ 0)).symm
        (hPrismFunc P i₀ i₁ h01 0 0 (by decide))).val)
    (hU0 : stdSimplex.δ (0 : Fin 3) ≫ τU =
      ((catInfinity.edgeEquiv.{u + 1} (hPrismObj P i₁ 0) (hPrismObj P i₁ 1)).symm
        (hPrismFunc P i₁ i₁ (le_refl _) 0 1 (by decide))).val)
    (hU1 : stdSimplex.δ (1 : Fin 3) ≫ τU =
      ((catInfinity.edgeEquiv.{u + 1} (hPrismObj P i₀ 0) (hPrismObj P i₁ 1)).symm
        (hPrismFunc P i₀ i₁ h01 0 1 (by decide))).val)
    (hL2 : stdSimplex.δ (2 : Fin 3) ≫ τL =
      ((catInfinity.edgeEquiv.{u + 1} (hPrismObj P i₀ 0) (hPrismObj P i₀ 1)).symm
        (hPrismFunc P i₀ i₀ (le_refl _) 0 1 (by decide))).val)
    (hL0 : stdSimplex.δ (0 : Fin 3) ≫ τL =
      ((catInfinity.edgeEquiv.{u + 1} (hPrismObj P i₀ 1) (hPrismObj P i₁ 1)).symm
        (hPrismFunc P i₀ i₁ h01 1 1 (by decide))).val)
    (hL1 : stdSimplex.δ (1 : Fin 3) ≫ τL =
      ((catInfinity.edgeEquiv.{u + 1} (hPrismObj P i₀ 0) (hPrismObj P i₁ 1)).symm
        (hPrismFunc P i₀ i₁ h01 0 1 (by decide))).val) :
    IsLeftAdjointableToposSquare σ ↔
      IsLeftAdjointableSquare
        ((natIsoOfTwoSimplex τU hU2 hU0 hU1).symm ≪≫ natIsoOfTwoSimplex τL hL2 hL0 hL1) := by
  unfold IsLeftAdjointableToposSquare toposSquareIso
  exact isLeftAdjointableSquare_of_twoSimplices_congr
    (congrArg (catInfinity.vertexEquiv.{u + 1}) h00)
    (congrArg (catInfinity.vertexEquiv.{u + 1}) h10)
    (congrArg (catInfinity.vertexEquiv.{u + 1}) h01')
    (congrArg (catInfinity.vertexEquiv.{u + 1}) h11)
    (edgeFunctor_transport_eq hTopE
      (congrArg (catInfinity.vertexEquiv.{u + 1}) h00)
      (congrArg (catInfinity.vertexEquiv.{u + 1}) h10)
      (squareTopEdge_src σ) (squareTopEdge_tgt σ)
      (hPrismEdge_src P i₀ i₁ h01 0 0 (by decide)) (hPrismEdge_tgt P i₀ i₁ h01 0 0 (by decide)))
    (edgeFunctor_transport_eq hRightE
      (congrArg (catInfinity.vertexEquiv.{u + 1}) h10)
      (congrArg (catInfinity.vertexEquiv.{u + 1}) h11)
      (squareRightEdge_src σ) (squareRightEdge_tgt σ)
      (hPrismEdge_src P i₁ i₁ (le_refl _) 0 1 (by decide)) (hPrismEdge_tgt P i₁ i₁ (le_refl _) 0 1 (by decide)))
    (edgeFunctor_transport_eq hLeftE
      (congrArg (catInfinity.vertexEquiv.{u + 1}) h00)
      (congrArg (catInfinity.vertexEquiv.{u + 1}) h01')
      (squareLeftEdge_src σ) (squareLeftEdge_tgt σ)
      (hPrismEdge_src P i₀ i₀ (le_refl _) 0 1 (by decide)) (hPrismEdge_tgt P i₀ i₀ (le_refl _) 0 1 (by decide)))
    (edgeFunctor_transport_eq hBotE
      (congrArg (catInfinity.vertexEquiv.{u + 1}) h01')
      (congrArg (catInfinity.vertexEquiv.{u + 1}) h11)
      (squareBottomEdge_src σ) (squareBottomEdge_tgt σ)
      (hPrismEdge_src P i₀ i₁ h01 1 1 (by decide)) (hPrismEdge_tgt P i₀ i₁ h01 1 1 (by decide)))
    (edgeFunctor_transport_eq hDiagE
      (congrArg (catInfinity.vertexEquiv.{u + 1}) h00)
      (congrArg (catInfinity.vertexEquiv.{u + 1}) h11)
      (squareDiagEdge_src σ) (squareDiagEdge_tgt σ)
      (hPrismEdge_src P i₀ i₁ h01 0 1 (by decide)) (hPrismEdge_tgt P i₀ i₁ h01 0 1 (by decide)))
    hτU hτL _ _ _ _ _ _ hU2 hU0 hU1 hL2 hL0 hL1

private theorem ι₀_fst : (SSet.ι₀ : (Δ[1] : SSet.{u + 2}) ⟶ Δ[1] ⊗ Δ[1]) ≫ fst _ _ =
    stdSimplex.map (𝟙 ⦋1⦌) := by simp [SSet.ι₀]

private theorem ι₀_snd : (SSet.ι₀ : (Δ[1] : SSet.{u + 2}) ⟶ Δ[1] ⊗ Δ[1]) ≫ snd _ _ =
    stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) := by
  simp only [SSet.ι₀, lift_snd]
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t <;> rfl

private theorem ι₁_fst : (SSet.ι₁ : (Δ[1] : SSet.{u + 2}) ⟶ Δ[1] ⊗ Δ[1]) ≫ fst _ _ =
    stdSimplex.map (𝟙 ⦋1⦌) := by simp [SSet.ι₁]

private theorem ι₁_snd : (SSet.ι₁ : (Δ[1] : SSet.{u + 2}) ⟶ Δ[1] ⊗ Δ[1]) ≫ snd _ _ =
    stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1) := by
  simp only [SSet.ι₁, lift_snd]
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t <;> rfl

private theorem leftCyl_fst (i : Fin 2) :
    (leftCylinderEndpoint i (Δ[1] : SSet.{u + 2})) ≫ fst _ _ =
      stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ i) := by
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases i <;> fin_cases t <;> rfl

private theorem leftCyl_snd (i : Fin 2) :
    (leftCylinderEndpoint i (Δ[1] : SSet.{u + 2})) ≫ snd _ _ =
      stdSimplex.map (𝟙 ⦋1⦌) := by
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases i <;> fin_cases t <;> rfl

private theorem squareDiag_fst : (squareDiag.{u}) ≫ fst _ _ = stdSimplex.map (𝟙 ⦋1⦌) := by
  simp [squareDiag]

private theorem squareDiag_snd : (squareDiag.{u}) ≫ snd _ _ = stdSimplex.map (𝟙 ⦋1⦌) := by
  simp [squareDiag]

private theorem hPrism_adj_q1 :
    ∃ L₁ : (hPrismObj P 1 1).1.HomotopyCategory ⥤ (hPrismObj P 0 1).1.HomotopyCategory,
      Nonempty (L₁ ⊣ mapHomotopyCategory (hPrismFunc P 0 1 (by decide) 1 1 (by decide))) := by
  have hL (a b : Fin 2) :
      squareCornerVertex (leftSquareInclusion ≫ P) a b = hPrismVertex P a.castSucc b :=
    congrArg ((P ≫ rTop.ι).app (op ⦋0⦌)) (leftSquareInclusion_app_zero a b)
  have hE' : squareBottomEdge (leftSquareInclusion ≫ P) ≫ rTop.ι =
      hPrismEdge 0 1 (by decide) 1 1 (by decide) ≫ P ≫ rTop.ι := by
    rw [squareBottomEdge, ← Category.assoc, Category.assoc]
    exact congrArg (· ≫ P ≫ rTop.ι)
      (lift_comp_incl_eq_hPrismEdge (by decide) 1 1 (by decide) ι₁_fst ι₁_snd rfl rfl rfl rfl rfl)
  obtain ⟨⟨L₁, ⟨a₁⟩⟩, -⟩ := exists_horizontal_adjunctions (leftSquareInclusion ≫ P)
  exact exists_adj_of_eqToHom_conj (congrArg vertexCarrier (hL 0 1))
    (congrArg vertexCarrier (hL 1 1))
    (edgeFunctor_transport_eq hE' (congrArg catInfinity.vertexEquiv (hL 0 1))
      (congrArg catInfinity.vertexEquiv (hL 1 1))
      (squareBottomEdge_src (leftSquareInclusion ≫ P))
      (squareBottomEdge_tgt (leftSquareInclusion ≫ P))
      (hPrismEdge_src P 0 1 (by decide) 1 1 (by decide))
      (hPrismEdge_tgt P 0 1 (by decide) 1 1 (by decide))) L₁ a₁

private theorem hPrism_adj_q1' :
    ∃ L₁' : (hPrismObj P 1 0).1.HomotopyCategory ⥤ (hPrismObj P 0 0).1.HomotopyCategory,
      Nonempty (L₁' ⊣ mapHomotopyCategory (hPrismFunc P 0 1 (by decide) 0 0 (by decide))) := by
  have hL (a b : Fin 2) :
      squareCornerVertex (leftSquareInclusion ≫ P) a b = hPrismVertex P a.castSucc b :=
    congrArg ((P ≫ rTop.ι).app (op ⦋0⦌)) (leftSquareInclusion_app_zero a b)
  have hE' : squareTopEdge (leftSquareInclusion ≫ P) ≫ rTop.ι =
      hPrismEdge 0 1 (by decide) 0 0 (by decide) ≫ P ≫ rTop.ι := by
    rw [squareTopEdge, ← Category.assoc, Category.assoc]
    exact congrArg (· ≫ P ≫ rTop.ι)
      (lift_comp_incl_eq_hPrismEdge (by decide) 0 0 (by decide) ι₀_fst ι₀_snd rfl rfl rfl rfl rfl)
  obtain ⟨-, ⟨L₁', ⟨a₁'⟩⟩⟩ := exists_horizontal_adjunctions (leftSquareInclusion ≫ P)
  exact exists_adj_of_eqToHom_conj (congrArg vertexCarrier (hL 0 0))
    (congrArg vertexCarrier (hL 1 0))
    (edgeFunctor_transport_eq hE' (congrArg catInfinity.vertexEquiv (hL 0 0))
      (congrArg catInfinity.vertexEquiv (hL 1 0))
      (squareTopEdge_src (leftSquareInclusion ≫ P))
      (squareTopEdge_tgt (leftSquareInclusion ≫ P))
      (hPrismEdge_src P 0 1 (by decide) 0 0 (by decide))
      (hPrismEdge_tgt P 0 1 (by decide) 0 0 (by decide))) L₁' a₁'

private theorem hPrism_eqTopR :
    SSet.categoricalEquivalences (squareTop (rightSquareInclusion ≫ P)) →
      SSet.categoricalEquivalences (hPrismFunc P 1 2 (by decide) 0 0 (by decide)) := by
  intro h
  have hR (a b : Fin 2) :
      squareCornerVertex (rightSquareInclusion ≫ P) a b = hPrismVertex P a.succ b :=
    congrArg ((P ≫ rTop.ι).app (op ⦋0⦌)) (rightSquareInclusion_app_zero a b)
  have hE' : squareTopEdge (rightSquareInclusion ≫ P) ≫ rTop.ι =
      hPrismEdge 1 2 (by decide) 0 0 (by decide) ≫ P ≫ rTop.ι := by
    rw [squareTopEdge, ← Category.assoc, Category.assoc]
    exact congrArg (· ≫ P ≫ rTop.ι)
      (lift_comp_incl_eq_hPrismEdge (by decide) 0 0 (by decide) ι₀_fst ι₀_snd rfl rfl rfl rfl rfl)
  exact catEquiv_of_eqToHom_conj (congrArg vertexCarrier (hR 0 0))
    (congrArg vertexCarrier (hR 1 0))
    (edgeFunctor_transport_eq hE' (congrArg catInfinity.vertexEquiv (hR 0 0))
      (congrArg catInfinity.vertexEquiv (hR 1 0))
      (squareTopEdge_src (rightSquareInclusion ≫ P))
      (squareTopEdge_tgt (rightSquareInclusion ≫ P))
      (hPrismEdge_src P 1 2 (by decide) 0 0 (by decide))
      (hPrismEdge_tgt P 1 2 (by decide) 0 0 (by decide))) h

private theorem hPrism_eqBotR :
    SSet.categoricalEquivalences (squareBottom (rightSquareInclusion ≫ P)) →
      SSet.categoricalEquivalences (hPrismFunc P 1 2 (by decide) 1 1 (by decide)) := by
  intro h
  have hR (a b : Fin 2) :
      squareCornerVertex (rightSquareInclusion ≫ P) a b = hPrismVertex P a.succ b :=
    congrArg ((P ≫ rTop.ι).app (op ⦋0⦌)) (rightSquareInclusion_app_zero a b)
  have hE' : squareBottomEdge (rightSquareInclusion ≫ P) ≫ rTop.ι =
      hPrismEdge 1 2 (by decide) 1 1 (by decide) ≫ P ≫ rTop.ι := by
    rw [squareBottomEdge, ← Category.assoc, Category.assoc]
    exact congrArg (· ≫ P ≫ rTop.ι)
      (lift_comp_incl_eq_hPrismEdge (by decide) 1 1 (by decide) ι₁_fst ι₁_snd rfl rfl rfl rfl rfl)
  exact catEquiv_of_eqToHom_conj (congrArg vertexCarrier (hR 0 1))
    (congrArg vertexCarrier (hR 1 1))
    (edgeFunctor_transport_eq hE' (congrArg catInfinity.vertexEquiv (hR 0 1))
      (congrArg catInfinity.vertexEquiv (hR 1 1))
      (squareBottomEdge_src (rightSquareInclusion ≫ P))
      (squareBottomEdge_tgt (rightSquareInclusion ≫ P))
      (hPrismEdge_src P 1 2 (by decide) 1 1 (by decide))
      (hPrismEdge_tgt P 1 2 (by decide) 1 1 (by decide))) h

/-- Extract the horizontal prism coherence data for `P : Δ[2] ⊗ Δ[1] ⟶ rTop.{u}` without nested
existential unification: packages the left/right/outer left-adjointability equivalences and the
pasting equation relating the three squares. -/
private structure HorizontalPrismCoherenceData where
  ηL : mapHomotopyCategory (hPrismFunc P 0 1 (by decide) 0 0 (by decide)) ⋙
        mapHomotopyCategory (hPrismFunc P 1 1 (by decide) 0 1 (by decide)) ≅
      mapHomotopyCategory (hPrismFunc P 0 0 (by decide) 0 1 (by decide)) ⋙
        mapHomotopyCategory (hPrismFunc P 0 1 (by decide) 1 1 (by decide))
  ηR : mapHomotopyCategory (hPrismFunc P 1 2 (by decide) 0 0 (by decide)) ⋙
        mapHomotopyCategory (hPrismFunc P 2 2 (by decide) 0 1 (by decide)) ≅
      mapHomotopyCategory (hPrismFunc P 1 1 (by decide) 0 1 (by decide)) ⋙
        mapHomotopyCategory (hPrismFunc P 1 2 (by decide) 1 1 (by decide))
  ηO : mapHomotopyCategory (hPrismFunc P 0 2 (by decide) 0 0 (by decide)) ⋙
        mapHomotopyCategory (hPrismFunc P 2 2 (by decide) 0 1 (by decide)) ≅
      mapHomotopyCategory (hPrismFunc P 0 0 (by decide) 0 1 (by decide)) ⋙
        mapHomotopyCategory (hPrismFunc P 0 2 (by decide) 1 1 (by decide))
  τTop : mapHomotopyCategory (hPrismFunc P 0 2 (by decide) 0 0 (by decide)) ≅
      mapHomotopyCategory (hPrismFunc P 0 1 (by decide) 0 0 (by decide)) ⋙
        mapHomotopyCategory (hPrismFunc P 1 2 (by decide) 0 0 (by decide))
  τBot : mapHomotopyCategory (hPrismFunc P 0 2 (by decide) 1 1 (by decide)) ≅
      mapHomotopyCategory (hPrismFunc P 0 1 (by decide) 1 1 (by decide)) ⋙
        mapHomotopyCategory (hPrismFunc P 1 2 (by decide) 1 1 (by decide))
  leftIff : IsLeftAdjointableToposSquare (leftSquareInclusion ≫ P) ↔ IsLeftAdjointableSquare ηL
  rightIff : IsLeftAdjointableToposSquare (rightSquareInclusion ≫ P) ↔ IsLeftAdjointableSquare ηR
  outerIff : IsLeftAdjointableToposSquare (outerSquareInclusion ≫ P) ↔ IsLeftAdjointableSquare ηO
  pasteEq : ηO =
    Functor.isoWhiskerRight τTop (mapHomotopyCategory (hPrismFunc P 2 2 (by decide) 0 1 (by decide))) ≪≫
      (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (mapHomotopyCategory (hPrismFunc P 0 1 (by decide) 0 0 (by decide))) ηR ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight ηL (mapHomotopyCategory (hPrismFunc P 1 2 (by decide) 1 1 (by decide))) ≪≫
        Functor.associator _ _ _) ≪≫
      Functor.isoWhiskerLeft (mapHomotopyCategory (hPrismFunc P 0 0 (by decide) 0 1 (by decide))) τBot.symm

set_option maxHeartbeats 400000 in
private def horizontalPrismCoherenceData : HorizontalPrismCoherenceData P := by
  have he01_00_0 := hPrism_faceEq P 0 2 3 0 1 (by decide) 0 0 (by decide) rfl rfl rfl rfl
  have he12_00_0 := hPrism_faceEq P 0 0 3 1 2 (by decide) 0 0 (by decide) rfl rfl rfl rfl
  have he02_00_0 := hPrism_faceEq P 0 1 3 0 2 (by decide) 0 0 (by decide) rfl rfl rfl rfl
  have he22_01_0 := hPrism_faceEq P 0 0 0 2 2 (by decide) 0 1 (by decide) rfl rfl rfl rfl
  have he12_01_0 := hPrism_faceEq P 0 1 0 1 2 (by decide) 0 1 (by decide) rfl rfl rfl rfl
  have he02_01_0 := hPrism_faceEq P 0 1 1 0 2 (by decide) 0 1 (by decide) rfl rfl rfl rfl
  have he01_00_1 := hPrism_faceEq P 1 2 3 0 1 (by decide) 0 0 (by decide) rfl rfl rfl rfl
  have he11_01_1 := hPrism_faceEq P 1 0 3 1 1 (by decide) 0 1 (by decide) rfl rfl rfl rfl
  have he01_01_1 := hPrism_faceEq P 1 1 3 0 1 (by decide) 0 1 (by decide) rfl rfl rfl rfl
  have he12_11_1 := hPrism_faceEq P 1 0 0 1 2 (by decide) 1 1 (by decide) rfl rfl rfl rfl
  have he12_01_1 := hPrism_faceEq P 1 1 0 1 2 (by decide) 0 1 (by decide) rfl rfl rfl rfl
  have he02_01_1 := hPrism_faceEq P 1 1 1 0 2 (by decide) 0 1 (by decide) rfl rfl rfl rfl
  have he00_01_2 := hPrism_faceEq P 2 2 3 0 0 (by decide) 0 1 (by decide) rfl rfl rfl rfl
  have he01_11_2 := hPrism_faceEq P 2 0 3 0 1 (by decide) 1 1 (by decide) rfl rfl rfl rfl
  have he01_01_2 := hPrism_faceEq P 2 1 3 0 1 (by decide) 0 1 (by decide) rfl rfl rfl rfl
  have he12_11_2 := hPrism_faceEq P 2 0 0 1 2 (by decide) 1 1 (by decide) rfl rfl rfl rfl
  have he02_11_2 := hPrism_faceEq P 2 1 0 0 2 (by decide) 1 1 (by decide) rfl rfl rfl rfl
  have he02_01_2 := hPrism_faceEq P 2 1 1 0 2 (by decide) 0 1 (by decide) rfl rfl rfl rfl
  have hCoh0 := natIsoOfTwoSimplex_threeSimplex_coherence (hPrismSimplex 0 ≫ P ≫ rTop.ι)
    he01_00_0 he12_00_0 he02_00_0 he22_01_0 he12_01_0 he02_01_0
    (by rw [← Category.assoc, δ_two_zero, Category.assoc]; exact he12_00_0)
    (by rw [← Category.assoc, δ_two_one, Category.assoc]; exact he02_00_0)
    (by rw [← Category.assoc, δ_zero_one, Category.assoc]; exact he22_01_0)
    (by rw [← Category.assoc, δ_two_two, Category.assoc]; exact he01_00_0)
    (by rw [← Category.assoc, δ_zero_two, Category.assoc]; exact he12_01_0)
    (by rw [← Category.assoc, δ_one_two, Category.assoc]; exact he02_01_0)
  have hCoh1 := natIsoOfTwoSimplex_threeSimplex_coherence (hPrismSimplex 1 ≫ P ≫ rTop.ι)
    he01_00_1 he11_01_1 he01_01_1 he12_11_1 he12_01_1 he02_01_1
    (by rw [← Category.assoc, δ_two_zero, Category.assoc]; exact he11_01_1)
    (by rw [← Category.assoc, δ_two_one, Category.assoc]; exact he01_01_1)
    (by rw [← Category.assoc, δ_zero_one, Category.assoc]; exact he12_11_1)
    (by rw [← Category.assoc, δ_two_two, Category.assoc]; exact he01_00_1)
    (by rw [← Category.assoc, δ_zero_two, Category.assoc]; exact he12_01_1)
    (by rw [← Category.assoc, δ_one_two, Category.assoc]; exact he02_01_1)
  have hCoh2 := natIsoOfTwoSimplex_threeSimplex_coherence (hPrismSimplex 2 ≫ P ≫ rTop.ι)
    he00_01_2 he01_11_2 he01_01_2 he12_11_2 he02_11_2 he02_01_2
    (by rw [← Category.assoc, δ_two_zero, Category.assoc]; exact he01_11_2)
    (by rw [← Category.assoc, δ_two_one, Category.assoc]; exact he01_01_2)
    (by rw [← Category.assoc, δ_zero_one, Category.assoc]; exact he12_11_2)
    (by rw [← Category.assoc, δ_two_two, Category.assoc]; exact he00_01_2)
    (by rw [← Category.assoc, δ_zero_two, Category.assoc]; exact he02_11_2)
    (by rw [← Category.assoc, δ_one_two, Category.assoc]; exact he02_01_2)
  have hM1_eq : stdSimplex.δ (2 : Fin 4) ≫ hPrismSimplex.{u} 0 ≫ P ≫ rTop.ι =
      stdSimplex.δ (2 : Fin 4) ≫ hPrismSimplex.{u} 1 ≫ P ≫ rTop.ι := by
    have h : stdSimplex.δ (2 : Fin 4) ≫ hPrismSimplex.{u} 0 =
        stdSimplex.δ (2 : Fin 4) ≫ hPrismSimplex.{u} 1 :=
      δ_hPrismSimplex_eq (by ext t; fin_cases t <;> rfl) (by ext t; fin_cases t <;> rfl)
    simp only [← Category.assoc, h]
  have hM2_eq : stdSimplex.δ (1 : Fin 4) ≫ hPrismSimplex.{u} 1 ≫ P ≫ rTop.ι =
      stdSimplex.δ (1 : Fin 4) ≫ hPrismSimplex.{u} 2 ≫ P ≫ rTop.ι := by
    have h : stdSimplex.δ (1 : Fin 4) ≫ hPrismSimplex.{u} 1 =
        stdSimplex.δ (1 : Fin 4) ≫ hPrismSimplex.{u} 2 :=
      δ_hPrismSimplex_eq (by ext t; fin_cases t <;> rfl) (by ext t; fin_cases t <;> rfl)
    simp only [← Category.assoc, h]
  have eq0 : natIsoOfTwoSimplex (stdSimplex.δ (2 : Fin 4) ≫ hPrismSimplex 1 ≫ P ≫ rTop.ι)
        (by rw [← Category.assoc, δ_two_two, Category.assoc]; exact he01_00_1)
        (by rw [← Category.assoc, δ_zero_two, Category.assoc]; exact he12_01_1)
        (by rw [← Category.assoc, δ_one_two, Category.assoc]; exact he02_01_1) ≪≫
      Functor.isoWhiskerLeft (mapHomotopyCategory (hPrismFunc P 0 1 _ 0 0 _))
        (natIsoOfTwoSimplex (stdSimplex.δ (0 : Fin 4) ≫ hPrismSimplex 0 ≫ P ≫ rTop.ι)
          (by rw [← Category.assoc, δ_two_zero, Category.assoc]; exact he12_00_0) he22_01_0 he12_01_0) ≪≫
      (Functor.associator _ _ _).symm =
      natIsoOfTwoSimplex (stdSimplex.δ (1 : Fin 4) ≫ hPrismSimplex 0 ≫ P ≫ rTop.ι)
        (by rw [← Category.assoc, δ_two_one, Category.assoc]; exact he02_00_0)
        (by rw [← Category.assoc, δ_zero_one, Category.assoc]; exact he22_01_0) he02_01_0 ≪≫
      Functor.isoWhiskerRight
        (natIsoOfTwoSimplex (stdSimplex.δ (3 : Fin 4) ≫ hPrismSimplex 0 ≫ P ≫ rTop.ι)
          he01_00_0 he12_00_0 he02_00_0)
        (mapHomotopyCategory (hPrismFunc P 2 2 _ 0 1 _)) := by
    have hM1 := natIsoOfTwoSimplex_congr hM1_eq
      (by rw [← Category.assoc, δ_two_two, Category.assoc]; exact he01_00_0)
      (by rw [← Category.assoc, δ_zero_two, Category.assoc]; exact he12_01_0)
      (by rw [← Category.assoc, δ_one_two, Category.assoc]; exact he02_01_0)
      (by rw [← Category.assoc, δ_two_two, Category.assoc]; exact he01_00_1)
      (by rw [← Category.assoc, δ_zero_two, Category.assoc]; exact he12_01_1)
      (by rw [← Category.assoc, δ_one_two, Category.assoc]; exact he02_01_1)
    rwa [hM1] at hCoh0
  have eq2 : natIsoOfTwoSimplex (stdSimplex.δ (2 : Fin 4) ≫ hPrismSimplex 2 ≫ P ≫ rTop.ι)
        (by rw [← Category.assoc, δ_two_two, Category.assoc]; exact he00_01_2)
        (by rw [← Category.assoc, δ_zero_two, Category.assoc]; exact he02_11_2)
        (by rw [← Category.assoc, δ_one_two, Category.assoc]; exact he02_01_2) ≪≫
      Functor.isoWhiskerLeft (mapHomotopyCategory (hPrismFunc P 0 0 _ 0 1 _))
        (natIsoOfTwoSimplex (stdSimplex.δ (0 : Fin 4) ≫ hPrismSimplex 2 ≫ P ≫ rTop.ι)
          (by rw [← Category.assoc, δ_two_zero, Category.assoc]; exact he01_11_2) he12_11_2 he02_11_2) ≪≫
      (Functor.associator _ _ _).symm =
      natIsoOfTwoSimplex (stdSimplex.δ (1 : Fin 4) ≫ hPrismSimplex 1 ≫ P ≫ rTop.ι)
        (by rw [← Category.assoc, δ_two_one, Category.assoc]; exact he01_01_1)
        (by rw [← Category.assoc, δ_zero_one, Category.assoc]; exact he12_11_1) he02_01_1 ≪≫
      Functor.isoWhiskerRight
        (natIsoOfTwoSimplex (stdSimplex.δ (3 : Fin 4) ≫ hPrismSimplex 2 ≫ P ≫ rTop.ι)
          he00_01_2 he01_11_2 he01_01_2)
        (mapHomotopyCategory (hPrismFunc P 1 2 _ 1 1 _)) := by
    have hM2 := natIsoOfTwoSimplex_congr hM2_eq
      (by rw [← Category.assoc, δ_two_one, Category.assoc]; exact he01_01_1)
      (by rw [← Category.assoc, δ_zero_one, Category.assoc]; exact he12_11_1) he02_01_1
      (by rw [← Category.assoc, δ_two_one, Category.assoc]; exact he01_01_2)
      (by rw [← Category.assoc, δ_zero_one, Category.assoc]; exact he12_11_2) he02_01_2
    rwa [← hM2] at hCoh2
  have hL_corner (a b : Fin 2) :
      squareCornerVertex (leftSquareInclusion ≫ P) a b = hPrismVertex P a.castSucc b :=
    congrArg ((P ≫ rTop.ι).app (op ⦋0⦌)) (leftSquareInclusion_app_zero a b)
  have hR_corner (a b : Fin 2) :
      squareCornerVertex (rightSquareInclusion ≫ P) a b = hPrismVertex P a.succ b :=
    congrArg ((P ≫ rTop.ι).app (op ⦋0⦌)) (rightSquareInclusion_app_zero a b)
  have hO_corner (a b : Fin 2) :
      squareCornerVertex (outerSquareInclusion ≫ P) a b =
        hPrismVertex P (if a = 0 then 0 else 2) b :=
    congrArg ((P ≫ rTop.ι).app (op ⦋0⦌)) (outerSquareInclusion_app_zero a b)
  have hTriL_U : squareUpperTriangle.{u} ≫ (leftSquareInclusion ≫ P) ≫ rTop.ι =
      stdSimplex.δ (3 : Fin 4) ≫ hPrismSimplex 1 ≫ P ≫ rTop.ι := by
    have h : squareUpperTriangle.{u} ≫ leftSquareInclusion = stdSimplex.δ (3 : Fin 4) ≫ hPrismSimplex.{u} 1 :=
      tri_comp_incl_eq_δ_hPrismSimplex squareUpperTriangle_fst squareUpperTriangle_snd rfl
        (by ext t; fin_cases t <;> rfl) (by ext t; fin_cases t <;> rfl)
    simp only [← Category.assoc, h]
  have hTriL_L : squareLowerTriangle.{u} ≫ (leftSquareInclusion ≫ P) ≫ rTop.ι =
      stdSimplex.δ (3 : Fin 4) ≫ hPrismSimplex 2 ≫ P ≫ rTop.ι := by
    have h : squareLowerTriangle.{u} ≫ leftSquareInclusion = stdSimplex.δ (3 : Fin 4) ≫ hPrismSimplex.{u} 2 :=
      tri_comp_incl_eq_δ_hPrismSimplex squareLowerTriangle_fst squareLowerTriangle_snd rfl
        (by ext t; fin_cases t <;> rfl) (by ext t; fin_cases t <;> rfl)
    simp only [← Category.assoc, h]
  have hTriR_U : squareUpperTriangle.{u} ≫ (rightSquareInclusion ≫ P) ≫ rTop.ι =
      stdSimplex.δ (0 : Fin 4) ≫ hPrismSimplex 0 ≫ P ≫ rTop.ι := by
    have h : squareUpperTriangle.{u} ≫ rightSquareInclusion = stdSimplex.δ (0 : Fin 4) ≫ hPrismSimplex.{u} 0 :=
      tri_comp_incl_eq_δ_hPrismSimplex squareUpperTriangle_fst squareUpperTriangle_snd rfl
        (by ext t; fin_cases t <;> rfl) (by ext t; fin_cases t <;> rfl)
    simp only [← Category.assoc, h]
  have hTriR_L : squareLowerTriangle.{u} ≫ (rightSquareInclusion ≫ P) ≫ rTop.ι =
      stdSimplex.δ (0 : Fin 4) ≫ hPrismSimplex 1 ≫ P ≫ rTop.ι := by
    have h : squareLowerTriangle.{u} ≫ rightSquareInclusion = stdSimplex.δ (0 : Fin 4) ≫ hPrismSimplex.{u} 1 :=
      tri_comp_incl_eq_δ_hPrismSimplex squareLowerTriangle_fst squareLowerTriangle_snd rfl
        (by ext t; fin_cases t <;> rfl) (by ext t; fin_cases t <;> rfl)
    simp only [← Category.assoc, h]
  have hTriO_U : squareUpperTriangle.{u} ≫ (outerSquareInclusion ≫ P) ≫ rTop.ι =
      stdSimplex.δ (1 : Fin 4) ≫ hPrismSimplex 0 ≫ P ≫ rTop.ι := by
    have h : squareUpperTriangle.{u} ≫ outerSquareInclusion = stdSimplex.δ (1 : Fin 4) ≫ hPrismSimplex.{u} 0 :=
      tri_comp_incl_eq_δ_hPrismSimplex squareUpperTriangle_fst squareUpperTriangle_snd rfl
        (by ext t; fin_cases t <;> rfl) (by ext t; fin_cases t <;> rfl)
    simp only [← Category.assoc, h]
  have hTriO_L : squareLowerTriangle.{u} ≫ (outerSquareInclusion ≫ P) ≫ rTop.ι =
      stdSimplex.δ (2 : Fin 4) ≫ hPrismSimplex 2 ≫ P ≫ rTop.ι := by
    have h : squareLowerTriangle.{u} ≫ outerSquareInclusion = stdSimplex.δ (2 : Fin 4) ≫ hPrismSimplex.{u} 2 :=
      tri_comp_incl_eq_δ_hPrismSimplex squareLowerTriangle_fst squareLowerTriangle_snd rfl
        (by ext t; fin_cases t <;> rfl) (by ext t; fin_cases t <;> rfl)
    simp only [← Category.assoc, h]
  have hE (s : (Δ[1] : SSet.{u + 2}) ⟶ (Δ[2] : SSet.{u + 2}) ⊗ Δ[1])
      (i₁ i₂ : Fin 3) (h₁₂ : i₁ ≤ i₂) (j₁ j₂ : Fin 2) (hj : j₁ ≤ j₂)
      (h : s = hPrismEdge i₁ i₂ h₁₂ j₁ j₂ hj) :
      (s ≫ P) ≫ rTop.ι = hPrismEdge i₁ i₂ h₁₂ j₁ j₂ hj ≫ P ≫ rTop.ι := by
    rw [Category.assoc, h]
  have hLeftIff := hPrism_sqIff P (by decide) (hL_corner 0 0) (hL_corner 1 0) (hL_corner 0 1) (hL_corner 1 1)
      (by rw [squareTopEdge, ← Category.assoc]; exact hE _ 0 1 (by decide) 0 0 (by decide) (lift_comp_incl_eq_hPrismEdge (by decide) 0 0 (by decide) ι₀_fst ι₀_snd rfl rfl rfl rfl rfl))
      (by rw [squareBottomEdge, ← Category.assoc]; exact hE _ 0 1 (by decide) 1 1 (by decide) (lift_comp_incl_eq_hPrismEdge (by decide) 1 1 (by decide) ι₁_fst ι₁_snd rfl rfl rfl rfl rfl))
      (by rw [squareLeftEdge, ← Category.assoc]; exact hE _ 0 0 (by decide) 0 1 (by decide) (lift_comp_incl_eq_hPrismEdge (by decide) 0 1 (by decide) (leftCyl_fst 0) (leftCyl_snd 0) rfl rfl rfl rfl rfl))
      (by rw [squareRightEdge, ← Category.assoc]; exact hE _ 1 1 (by decide) 0 1 (by decide) (lift_comp_incl_eq_hPrismEdge (by decide) 0 1 (by decide) (leftCyl_fst 1) (leftCyl_snd 1) rfl rfl rfl rfl rfl))
      (by rw [squareDiagEdge, ← Category.assoc]; exact hE _ 0 1 (by decide) 0 1 (by decide) (lift_comp_incl_eq_hPrismEdge (by decide) 0 1 (by decide) squareDiag_fst squareDiag_snd rfl rfl rfl rfl rfl))
      hTriL_U hTriL_L he01_00_1 he11_01_1 he01_01_1 he00_01_2 he01_11_2 he01_01_2
  have hRightIff := hPrism_sqIff P (by decide) (hR_corner 0 0) (hR_corner 1 0) (hR_corner 0 1) (hR_corner 1 1)
      (by rw [squareTopEdge, ← Category.assoc]; exact hE _ 1 2 (by decide) 0 0 (by decide) (lift_comp_incl_eq_hPrismEdge (by decide) 0 0 (by decide) ι₀_fst ι₀_snd rfl rfl rfl rfl rfl))
      (by rw [squareBottomEdge, ← Category.assoc]; exact hE _ 1 2 (by decide) 1 1 (by decide) (lift_comp_incl_eq_hPrismEdge (by decide) 1 1 (by decide) ι₁_fst ι₁_snd rfl rfl rfl rfl rfl))
      (by rw [squareLeftEdge, ← Category.assoc]; exact hE _ 1 1 (by decide) 0 1 (by decide) (lift_comp_incl_eq_hPrismEdge (by decide) 0 1 (by decide) (leftCyl_fst 0) (leftCyl_snd 0) rfl rfl rfl rfl rfl))
      (by rw [squareRightEdge, ← Category.assoc]; exact hE _ 2 2 (by decide) 0 1 (by decide) (lift_comp_incl_eq_hPrismEdge (by decide) 0 1 (by decide) (leftCyl_fst 1) (leftCyl_snd 1) rfl rfl rfl rfl rfl))
      (by rw [squareDiagEdge, ← Category.assoc]; exact hE _ 1 2 (by decide) 0 1 (by decide) (lift_comp_incl_eq_hPrismEdge (by decide) 0 1 (by decide) squareDiag_fst squareDiag_snd rfl rfl rfl rfl rfl))
      hTriR_U hTriR_L
      (by rw [← Category.assoc, δ_two_zero, Category.assoc]; exact he12_00_0) he22_01_0 he12_01_0
      (by rw [← Category.assoc, δ_two_zero, Category.assoc]; exact he11_01_1) he12_11_1 he12_01_1
  have hOuterIff := hPrism_sqIff P (by decide) (hO_corner 0 0) (hO_corner 1 0) (hO_corner 0 1) (hO_corner 1 1)
      (by rw [squareTopEdge, ← Category.assoc]; exact hE _ 0 2 (by decide) 0 0 (by decide) (lift_comp_incl_eq_hPrismEdge (by decide) 0 0 (by decide) ι₀_fst ι₀_snd rfl rfl rfl rfl rfl))
      (by rw [squareBottomEdge, ← Category.assoc]; exact hE _ 0 2 (by decide) 1 1 (by decide) (lift_comp_incl_eq_hPrismEdge (by decide) 1 1 (by decide) ι₁_fst ι₁_snd rfl rfl rfl rfl rfl))
      (by rw [squareLeftEdge, ← Category.assoc]; exact hE _ 0 0 (by decide) 0 1 (by decide) (lift_comp_incl_eq_hPrismEdge (by decide) 0 1 (by decide) (leftCyl_fst 0) (leftCyl_snd 0) rfl rfl rfl rfl rfl))
      (by rw [squareRightEdge, ← Category.assoc]; exact hE _ 2 2 (by decide) 0 1 (by decide) (lift_comp_incl_eq_hPrismEdge (by decide) 0 1 (by decide) (leftCyl_fst 1) (leftCyl_snd 1) rfl rfl rfl rfl rfl))
      (by rw [squareDiagEdge, ← Category.assoc]; exact hE _ 0 2 (by decide) 0 1 (by decide) (lift_comp_incl_eq_hPrismEdge (by decide) 0 1 (by decide) squareDiag_fst squareDiag_snd rfl rfl rfl rfl rfl))
      hTriO_U hTriO_L
      (by rw [← Category.assoc, δ_two_one, Category.assoc]; exact he02_00_0)
      (by rw [← Category.assoc, δ_zero_one, Category.assoc]; exact he22_01_0) he02_01_0
      (by rw [← Category.assoc, δ_two_two, Category.assoc]; exact he00_01_2)
      (by rw [← Category.assoc, δ_zero_two, Category.assoc]; exact he02_11_2)
      (by rw [← Category.assoc, δ_one_two, Category.assoc]; exact he02_01_2)
  exact
    { ηL := (natIsoOfTwoSimplex (stdSimplex.δ (3 : Fin 4) ≫ hPrismSimplex 1 ≫ P ≫ rTop.ι)
        he01_00_1 he11_01_1 he01_01_1).symm ≪≫
        natIsoOfTwoSimplex (stdSimplex.δ (3 : Fin 4) ≫ hPrismSimplex 2 ≫ P ≫ rTop.ι)
          he00_01_2 he01_11_2 he01_01_2
      ηR := (natIsoOfTwoSimplex (stdSimplex.δ (0 : Fin 4) ≫ hPrismSimplex 0 ≫ P ≫ rTop.ι)
        (by rw [← Category.assoc, δ_two_zero, Category.assoc]; exact he12_00_0) he22_01_0 he12_01_0).symm ≪≫
        natIsoOfTwoSimplex (stdSimplex.δ (0 : Fin 4) ≫ hPrismSimplex 1 ≫ P ≫ rTop.ι)
          (by rw [← Category.assoc, δ_two_zero, Category.assoc]; exact he11_01_1) he12_11_1 he12_01_1
      ηO := (natIsoOfTwoSimplex (stdSimplex.δ (1 : Fin 4) ≫ hPrismSimplex 0 ≫ P ≫ rTop.ι)
        (by rw [← Category.assoc, δ_two_one, Category.assoc]; exact he02_00_0)
        (by rw [← Category.assoc, δ_zero_one, Category.assoc]; exact he22_01_0) he02_01_0).symm ≪≫
        natIsoOfTwoSimplex (stdSimplex.δ (2 : Fin 4) ≫ hPrismSimplex 2 ≫ P ≫ rTop.ι)
          (by rw [← Category.assoc, δ_two_two, Category.assoc]; exact he00_01_2)
          (by rw [← Category.assoc, δ_zero_two, Category.assoc]; exact he02_11_2)
          (by rw [← Category.assoc, δ_one_two, Category.assoc]; exact he02_01_2)
      τTop := natIsoOfTwoSimplex (stdSimplex.δ (3 : Fin 4) ≫ hPrismSimplex 0 ≫ P ≫ rTop.ι)
        he01_00_0 he12_00_0 he02_00_0
      τBot := natIsoOfTwoSimplex (stdSimplex.δ (0 : Fin 4) ≫ hPrismSimplex 2 ≫ P ≫ rTop.ι)
        (by rw [← Category.assoc, δ_two_zero, Category.assoc]; exact he01_11_2) he12_11_2 he02_11_2
      leftIff := hLeftIff
      rightIff := hRightIff
      outerIff := hOuterIff
      pasteEq := horizontalPrism_iso_algebra eq0 hCoh1 eq2 }

/-- **Horizontal pasting of left adjointable squares in `rTop.{u}`.** For any rectangle
`P : Δ[2] ⊗ Δ[1] ⟶ rTop.{u}`, if its left and right squares are left adjointable, then so is its
outer square. -/
theorem isLeftAdjointableToposSquare_outer_of_left_right
    (hL : IsLeftAdjointableToposSquare (leftSquareInclusion ≫ P))
    (hR : IsLeftAdjointableToposSquare (rightSquareInclusion ≫ P)) :
    IsLeftAdjointableToposSquare (outerSquareInclusion ≫ P) := by
  let D := horizontalPrismCoherenceData P
  rw [D.outerIff, D.pasteEq]
  exact (isLeftAdjointable_conj_horizontal_iff D.τTop D.τBot _).2
    (isLeftAdjointable_paste_vertical D.ηL D.ηR (D.leftIff.1 hL) (D.rightIff.1 hR))

/-- **Horizontal cancellation of equivalences in `rTop.{u}`.** For any rectangle
`P : Δ[2] ⊗ Δ[1] ⟶ rTop.{u}`, if its outer square is left adjointable and both horizontal edges
of its right square are categorical equivalences, then its left square is left adjointable. -/
theorem isLeftAdjointableToposSquare_left_of_outer_right_equiv
    (hO : IsLeftAdjointableToposSquare (outerSquareInclusion ≫ P))
    (hTopR : SSet.categoricalEquivalences (squareTop (rightSquareInclusion ≫ P)))
    (hBotR : SSet.categoricalEquivalences (squareBottom (rightSquareInclusion ≫ P))) :
    IsLeftAdjointableToposSquare (leftSquareInclusion ≫ P) := by
  let D := horizontalPrismCoherenceData P
  obtain ⟨L₁, ⟨adj₁⟩⟩ := hPrism_adj_q1 P
  obtain ⟨L₁', ⟨adj₁'⟩⟩ := hPrism_adj_q1' P
  have : (mapHomotopyCategory (hPrismFunc P 1 2 (by decide) 0 0 (by decide))).IsEquivalence :=
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      (hPrism_eqTopR P hTopR)).isEquivalence_mapHomotopyCategory
  have : (mapHomotopyCategory (hPrismFunc P 1 2 (by decide) 1 1 (by decide))).IsEquivalence :=
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      (hPrism_eqBotR P hBotR)).isEquivalence_mapHomotopyCategory
  rw [D.outerIff, D.pasteEq] at hO
  have hPaste := (isLeftAdjointable_conj_horizontal_iff D.τTop D.τBot _).1 hO
  exact D.leftIff.2 (isLeftAdjointable_of_paste_vertical_of_isEquivalence_right adj₁ adj₁' D.ηL D.ηR hPaste)

end HorizontalPrism

/-! ### Section 5: Vertical Prism Coherence and HTT Proposition 7.3.1.6(4) -/

section VerticalPrism

/-- The body of `IsCoherentToposPrism`, for three arbitrary squares of ordinary categories. -/
private def PasteCoherent
    {O₀₀ O₁₀ O₀₁ O₁₁ T₀₀ T₁₀ T₀₁ T₁₁ B₀₀ B₁₀ B₀₁ B₁₁ : Type*}
    [Category* O₀₀] [Category* O₁₀] [Category* O₀₁] [Category* O₁₁]
    [Category* T₀₀] [Category* T₁₀] [Category* T₀₁] [Category* T₁₁]
    [Category* B₀₀] [Category* B₁₀] [Category* B₀₁] [Category* B₁₁]
    {tO : O₀₀ ⥤ O₁₀} {rO : O₁₀ ⥤ O₁₁} {lO : O₀₀ ⥤ O₀₁} {bO : O₀₁ ⥤ O₁₁}
    {tT : T₀₀ ⥤ T₁₀} {rT : T₁₀ ⥤ T₁₁} {lT : T₀₀ ⥤ T₀₁} {bT : T₀₁ ⥤ T₁₁}
    {tB : B₀₀ ⥤ B₁₀} {rB : B₁₀ ⥤ B₁₁} {lB : B₀₀ ⥤ B₀₁} {bB : B₀₁ ⥤ B₁₁}
    (ηO : tO ⋙ rO ≅ lO ⋙ bO) (ηT : tT ⋙ rT ≅ lT ⋙ bT) (ηB : tB ⋙ rB ≅ lB ⋙ bB) : Prop :=
  ∃ (e₀₀ : O₀₀ ⥤ T₀₀) (e₁₀ : O₁₀ ⥤ T₁₀) (e₀₁ : T₀₁ ⥤ B₀₀) (e₁₁ : T₁₁ ⥤ B₁₀)
    (f₀₁ : B₀₁ ⥤ O₀₁) (f₁₁ : B₁₁ ⥤ O₁₁)
    (_ : e₀₀.IsEquivalence) (_ : e₁₀.IsEquivalence) (_ : e₀₁.IsEquivalence)
    (_ : e₁₁.IsEquivalence) (_ : f₀₁.IsEquivalence) (_ : f₁₁.IsEquivalence)
    (τ₀ : tO ⋙ e₁₀ ≅ e₀₀ ⋙ tT) (τ₁ : bT ⋙ e₁₁ ≅ e₀₁ ⋙ tB) (τ₂ : bB ⋙ f₁₁ ≅ f₀₁ ⋙ bO)
    (α : rO ≅ e₁₀ ⋙ (rT ⋙ (e₁₁ ⋙ (rB ⋙ f₁₁))))
    (β : lO ≅ e₀₀ ⋙ (lT ⋙ (e₀₁ ⋙ (lB ⋙ f₀₁)))),
    ηO = Functor.isoWhiskerLeft tO α ≪≫
      pasteHorizontalIso τ₀ (pasteHorizontalIso ηT (pasteHorizontalIso τ₁
        (pasteHorizontalIso ηB τ₂))) ≪≫
      Functor.isoWhiskerRight β.symm bO

/-- `IsCoherentToposPrism P` is `PasteCoherent` for the comparison isomorphisms of the three
squares of `P`. -/
private theorem isCoherentToposPrism_iff_pasteCoherent
    (P : (Δ[1] : SSet.{u + 2}) ⊗ Δ[2] ⟶ rTop.{u}) :
    IsCoherentToposPrism P ↔ PasteCoherent (toposSquareIso (prismOuterSquare P))
      (toposSquareIso (prismTopSquare P)) (toposSquareIso (prismBottomSquare P)) :=
  Iff.rfl



/-- Generalized form of the vertical prism coherence: three squares whose corners, functors and
triangles agree with the transposed faces of a horizontal prism `Q : Δ[2] ⊗ Δ[1] ⟶ rTop.{u}` are
`PasteCoherent`. The equation is the inverse of the pasting equation of `Q`. -/
private theorem pasteCoherent_of_hPrism (Q : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    {O₀₀ O₁₀ O₀₁ O₁₁ T₀₀ T₁₀ T₀₁ T₁₁ B₀₀ B₁₀ B₀₁ B₁₁ : SmallQuasicategory.{u + 1}}
    (eO₀₀ : O₀₀ = hPrismObj Q 0 0) (eO₁₀ : O₁₀ = hPrismObj Q 0 1)
    (eO₀₁ : O₀₁ = hPrismObj Q 2 0) (eO₁₁ : O₁₁ = hPrismObj Q 2 1)
    (eT₀₀ : T₀₀ = hPrismObj Q 0 0) (eT₁₀ : T₁₀ = hPrismObj Q 0 1)
    (eT₀₁ : T₀₁ = hPrismObj Q 1 0) (eT₁₁ : T₁₁ = hPrismObj Q 1 1)
    (eB₀₀ : B₀₀ = hPrismObj Q 1 0) (eB₁₀ : B₁₀ = hPrismObj Q 1 1)
    (eB₀₁ : B₀₁ = hPrismObj Q 2 0) (eB₁₁ : B₁₁ = hPrismObj Q 2 1)
    {tO : O₀₀.1 ⟶ O₁₀.1} {rO : O₁₀.1 ⟶ O₁₁.1} {lO : O₀₀.1 ⟶ O₀₁.1} {bO : O₀₁.1 ⟶ O₁₁.1}
    {dO : O₀₀.1 ⟶ O₁₁.1}
    {tT : T₀₀.1 ⟶ T₁₀.1} {rT : T₁₀.1 ⟶ T₁₁.1} {lT : T₀₀.1 ⟶ T₀₁.1} {bT : T₀₁.1 ⟶ T₁₁.1}
    {dT : T₀₀.1 ⟶ T₁₁.1}
    {tB : B₀₀.1 ⟶ B₁₀.1} {rB : B₁₀.1 ⟶ B₁₁.1} {lB : B₀₀.1 ⟶ B₀₁.1} {bB : B₀₁.1 ⟶ B₁₁.1}
    {dB : B₀₀.1 ⟶ B₁₁.1}
    (htO : tO = eqToHom (congrArg Subtype.val eO₀₀) ≫ hPrismFunc Q 0 0 (by decide) 0 1 (by decide) ≫
      eqToHom (congrArg Subtype.val eO₁₀).symm)
    (hrO : rO = eqToHom (congrArg Subtype.val eO₁₀) ≫ hPrismFunc Q 0 2 (by decide) 1 1 (by decide) ≫
      eqToHom (congrArg Subtype.val eO₁₁).symm)
    (hlO : lO = eqToHom (congrArg Subtype.val eO₀₀) ≫ hPrismFunc Q 0 2 (by decide) 0 0 (by decide) ≫
      eqToHom (congrArg Subtype.val eO₀₁).symm)
    (hbO : bO = eqToHom (congrArg Subtype.val eO₀₁) ≫ hPrismFunc Q 2 2 (by decide) 0 1 (by decide) ≫
      eqToHom (congrArg Subtype.val eO₁₁).symm)
    (hdO : dO = eqToHom (congrArg Subtype.val eO₀₀) ≫ hPrismFunc Q 0 2 (by decide) 0 1 (by decide) ≫
      eqToHom (congrArg Subtype.val eO₁₁).symm)
    (htT : tT = eqToHom (congrArg Subtype.val eT₀₀) ≫ hPrismFunc Q 0 0 (by decide) 0 1 (by decide) ≫
      eqToHom (congrArg Subtype.val eT₁₀).symm)
    (hrT : rT = eqToHom (congrArg Subtype.val eT₁₀) ≫ hPrismFunc Q 0 1 (by decide) 1 1 (by decide) ≫
      eqToHom (congrArg Subtype.val eT₁₁).symm)
    (hlT : lT = eqToHom (congrArg Subtype.val eT₀₀) ≫ hPrismFunc Q 0 1 (by decide) 0 0 (by decide) ≫
      eqToHom (congrArg Subtype.val eT₀₁).symm)
    (hbT : bT = eqToHom (congrArg Subtype.val eT₀₁) ≫ hPrismFunc Q 1 1 (by decide) 0 1 (by decide) ≫
      eqToHom (congrArg Subtype.val eT₁₁).symm)
    (hdT : dT = eqToHom (congrArg Subtype.val eT₀₀) ≫ hPrismFunc Q 0 1 (by decide) 0 1 (by decide) ≫
      eqToHom (congrArg Subtype.val eT₁₁).symm)
    (htB : tB = eqToHom (congrArg Subtype.val eB₀₀) ≫ hPrismFunc Q 1 1 (by decide) 0 1 (by decide) ≫
      eqToHom (congrArg Subtype.val eB₁₀).symm)
    (hrB : rB = eqToHom (congrArg Subtype.val eB₁₀) ≫ hPrismFunc Q 1 2 (by decide) 1 1 (by decide) ≫
      eqToHom (congrArg Subtype.val eB₁₁).symm)
    (hlB : lB = eqToHom (congrArg Subtype.val eB₀₀) ≫ hPrismFunc Q 1 2 (by decide) 0 0 (by decide) ≫
      eqToHom (congrArg Subtype.val eB₀₁).symm)
    (hbB : bB = eqToHom (congrArg Subtype.val eB₀₁) ≫ hPrismFunc Q 2 2 (by decide) 0 1 (by decide) ≫
      eqToHom (congrArg Subtype.val eB₁₁).symm)
    (hdB : dB = eqToHom (congrArg Subtype.val eB₀₀) ≫ hPrismFunc Q 1 2 (by decide) 0 1 (by decide) ≫
      eqToHom (congrArg Subtype.val eB₁₁).symm)
    {sUO sLO sUT sLT sUB sLB : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}}
    (hsUO : sUO = stdSimplex.δ (2 : Fin 4) ≫ hPrismSimplex 2 ≫ Q ≫ rTop.ι)
    (hsLO : sLO = stdSimplex.δ (1 : Fin 4) ≫ hPrismSimplex 0 ≫ Q ≫ rTop.ι)
    (hsUT : sUT = stdSimplex.δ (3 : Fin 4) ≫ hPrismSimplex 2 ≫ Q ≫ rTop.ι)
    (hsLT : sLT = stdSimplex.δ (3 : Fin 4) ≫ hPrismSimplex 1 ≫ Q ≫ rTop.ι)
    (hsUB : sUB = stdSimplex.δ (0 : Fin 4) ≫ hPrismSimplex 1 ≫ Q ≫ rTop.ι)
    (hsLB : sLB = stdSimplex.δ (0 : Fin 4) ≫ hPrismSimplex 0 ≫ Q ≫ rTop.ι)
    (hUO2 : stdSimplex.δ (2 : Fin 3) ≫ sUO =
      ((catInfinity.edgeEquiv.{u + 1} O₀₀ O₁₀).symm tO).val)
    (hUO0 : stdSimplex.δ (0 : Fin 3) ≫ sUO =
      ((catInfinity.edgeEquiv.{u + 1} O₁₀ O₁₁).symm rO).val)
    (hUO1 : stdSimplex.δ (1 : Fin 3) ≫ sUO =
      ((catInfinity.edgeEquiv.{u + 1} O₀₀ O₁₁).symm dO).val)
    (hLO2 : stdSimplex.δ (2 : Fin 3) ≫ sLO =
      ((catInfinity.edgeEquiv.{u + 1} O₀₀ O₀₁).symm lO).val)
    (hLO0 : stdSimplex.δ (0 : Fin 3) ≫ sLO =
      ((catInfinity.edgeEquiv.{u + 1} O₀₁ O₁₁).symm bO).val)
    (hLO1 : stdSimplex.δ (1 : Fin 3) ≫ sLO =
      ((catInfinity.edgeEquiv.{u + 1} O₀₀ O₁₁).symm dO).val)
    (hUT2 : stdSimplex.δ (2 : Fin 3) ≫ sUT =
      ((catInfinity.edgeEquiv.{u + 1} T₀₀ T₁₀).symm tT).val)
    (hUT0 : stdSimplex.δ (0 : Fin 3) ≫ sUT =
      ((catInfinity.edgeEquiv.{u + 1} T₁₀ T₁₁).symm rT).val)
    (hUT1 : stdSimplex.δ (1 : Fin 3) ≫ sUT =
      ((catInfinity.edgeEquiv.{u + 1} T₀₀ T₁₁).symm dT).val)
    (hLT2 : stdSimplex.δ (2 : Fin 3) ≫ sLT =
      ((catInfinity.edgeEquiv.{u + 1} T₀₀ T₀₁).symm lT).val)
    (hLT0 : stdSimplex.δ (0 : Fin 3) ≫ sLT =
      ((catInfinity.edgeEquiv.{u + 1} T₀₁ T₁₁).symm bT).val)
    (hLT1 : stdSimplex.δ (1 : Fin 3) ≫ sLT =
      ((catInfinity.edgeEquiv.{u + 1} T₀₀ T₁₁).symm dT).val)
    (hUB2 : stdSimplex.δ (2 : Fin 3) ≫ sUB =
      ((catInfinity.edgeEquiv.{u + 1} B₀₀ B₁₀).symm tB).val)
    (hUB0 : stdSimplex.δ (0 : Fin 3) ≫ sUB =
      ((catInfinity.edgeEquiv.{u + 1} B₁₀ B₁₁).symm rB).val)
    (hUB1 : stdSimplex.δ (1 : Fin 3) ≫ sUB =
      ((catInfinity.edgeEquiv.{u + 1} B₀₀ B₁₁).symm dB).val)
    (hLB2 : stdSimplex.δ (2 : Fin 3) ≫ sLB =
      ((catInfinity.edgeEquiv.{u + 1} B₀₀ B₀₁).symm lB).val)
    (hLB0 : stdSimplex.δ (0 : Fin 3) ≫ sLB =
      ((catInfinity.edgeEquiv.{u + 1} B₀₁ B₁₁).symm bB).val)
    (hLB1 : stdSimplex.δ (1 : Fin 3) ≫ sLB =
      ((catInfinity.edgeEquiv.{u + 1} B₀₀ B₁₁).symm dB).val) :
    PasteCoherent
      ((natIsoOfTwoSimplex sUO hUO2 hUO0 hUO1).symm ≪≫ natIsoOfTwoSimplex sLO hLO2 hLO0 hLO1)
      ((natIsoOfTwoSimplex sUT hUT2 hUT0 hUT1).symm ≪≫ natIsoOfTwoSimplex sLT hLT2 hLT0 hLT1)
      ((natIsoOfTwoSimplex sUB hUB2 hUB0 hUB1).symm ≪≫ natIsoOfTwoSimplex sLB hLB2 hLB0 hLB1) := by
  subst eO₀₀ eO₁₀ eO₀₁ eO₁₁ eT₀₀ eT₁₀ eT₀₁ eT₁₁ eB₀₀ eB₁₀ eB₀₁ eB₁₁
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at htO hrO hlO hbO hdO
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at htT hrT hlT hbT hdT
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at htB hrB hlB hbB hdB
  subst htO hrO hlO hbO hdO htT hrT hlT hbT hdT htB hrB hlB hbB hdB
  subst hsUO hsLO hsUT hsLT hsUB hsLB
  let D := horizontalPrismCoherenceData Q
  have hηO : D.ηO = (natIsoOfTwoSimplex _ hLO2 hLO0 hLO1).symm ≪≫
      natIsoOfTwoSimplex _ hUO2 hUO0 hUO1 := rfl
  have hηL : D.ηL = (natIsoOfTwoSimplex _ hLT2 hLT0 hLT1).symm ≪≫
      natIsoOfTwoSimplex _ hUT2 hUT0 hUT1 := rfl
  have hηR : D.ηR = (natIsoOfTwoSimplex _ hLB2 hLB0 hLB1).symm ≪≫
      natIsoOfTwoSimplex _ hUB2 hUB0 hUB1 := rfl
  have hO : (natIsoOfTwoSimplex _ hUO2 hUO0 hUO1).symm ≪≫ natIsoOfTwoSimplex _ hLO2 hLO0 hLO1 =
      D.ηO.symm := by
    rw [hηO]; ext x; simp
  have hT : (natIsoOfTwoSimplex _ hUT2 hUT0 hUT1).symm ≪≫ natIsoOfTwoSimplex _ hLT2 hLT0 hLT1 =
      D.ηL.symm := by
    rw [hηL]; ext x; simp
  have hB : (natIsoOfTwoSimplex _ hUB2 hUB0 hUB1).symm ≪≫ natIsoOfTwoSimplex _ hLB2 hLB0 hLB1 =
      D.ηR.symm := by
    rw [hηR]; ext x; simp
  clear_value D
  refine ⟨𝟭 _, 𝟭 _, 𝟭 _, 𝟭 _, 𝟭 _, 𝟭 _, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm,
    Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm,
    Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm,
    D.τBot ≪≫ Functor.isoWhiskerLeft _
      ((Functor.rightUnitor _).symm ≪≫ (Functor.leftUnitor _).symm) ≪≫
      (Functor.leftUnitor _).symm,
    D.τTop ≪≫ Functor.isoWhiskerLeft _
      ((Functor.rightUnitor _).symm ≪≫ (Functor.leftUnitor _).symm) ≪≫
      (Functor.leftUnitor _).symm, ?_⟩
  rw [hO, hT, hB, D.pasteEq]
  ext x
  simp [pasteHorizontalIso]

end VerticalPrism

/-- Faces of `Δ[1] ⊗ Δ[1]` and of its triangles, transported into `Δ[2] ⊗ Δ[1]`. -/
local macro "vprism_tac" : tactic =>
  `(tactic| (apply CartesianMonoidalCategory.hom_ext <;>
    (simp only [Category.assoc, whiskerLeft_fst, whiskerLeft_snd, braiding_hom_fst,
        braiding_hom_snd, hPrismEdge, hPrismSimplex, squareUpperTriangle, squareLowerTriangle,
        lift_fst, lift_snd];
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t <;> rfl)))

section VerticalPrismFaces

variable (P : (Δ[1] : SSet.{u + 2}) ⊗ Δ[2] ⟶ rTop.{u})

/-- A corner of a face square of a vertical prism `P` is a vertex of the transposed horizontal
prism. -/
private theorem vPrism_corner {σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}} {k : Fin 3}
    (hσ : σ = ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ k) ≫ P) (c r : Fin 2) (i : Fin 3)
    (h : (SimplexCategory.δ k).toOrderHom r = i) :
    catInfinity.vertexEquiv.{u + 1} (squareCornerVertex σ c r) =
      hPrismObj ((β_ (Δ[2] : SSet.{u + 2}) Δ[1]).hom ≫ P) i c := by
  subst h hσ
  apply congrArg catInfinity.vertexEquiv.{u + 1}
  change (P ≫ rTop.ι).app (op ⦋0⦌) (((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ k).app (op ⦋0⦌) _) =
    (P ≫ rTop.ι).app (op ⦋0⦌) ((β_ (Δ[2] : SSet.{u + 2}) Δ[1]).hom.app (op ⦋0⦌) _)
  apply congrArg ((P ≫ rTop.ι).app (op ⦋0⦌))
  fin_cases k <;> fin_cases c <;> fin_cases r <;>
    (apply Prod.ext <;> apply stdSimplex.ext <;> intro t <;> fin_cases t <;> rfl)

/-- An edge of a face square of a vertical prism `P`, as an edge of the transposed horizontal
prism. -/
private theorem vPrism_edge (k : Fin 3) (s : (Δ[1] : SSet.{u + 2}) ⟶ Δ[1] ⊗ Δ[1])
    {i₁ i₂ : Fin 3} (h₁₂ : i₁ ≤ i₂) {j₁ j₂ : Fin 2} (hj : j₁ ≤ j₂)
    (hs : s ≫ ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ k) =
      hPrismEdge i₁ i₂ h₁₂ j₁ j₂ hj ≫ (β_ (Δ[2] : SSet.{u + 2}) Δ[1]).hom) :
    (s ≫ ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ k) ≫ P) ≫ rTop.ι =
      hPrismEdge i₁ i₂ h₁₂ j₁ j₂ hj ≫ ((β_ (Δ[2] : SSet.{u + 2}) Δ[1]).hom ≫ P) ≫ rTop.ι := by
  rw [← Category.assoc s, hs]
  simp only [Category.assoc]

/-- A triangle of a face square of a vertical prism `P`, as a face of a 3-simplex of the
transposed horizontal prism. -/
private theorem vPrism_triangle (k : Fin 3) (t : (Δ[2] : SSet.{u + 2}) ⟶ Δ[1] ⊗ Δ[1])
    (l : Fin 4) (m : Fin 3)
    (hs : t ≫ ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ k) =
      stdSimplex.δ l ≫ hPrismSimplex m ≫ (β_ (Δ[2] : SSet.{u + 2}) Δ[1]).hom) :
    t ≫ (((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ k) ≫ P) ≫ rTop.ι =
      stdSimplex.δ l ≫ hPrismSimplex m ≫ ((β_ (Δ[2] : SSet.{u + 2}) Δ[1]).hom ≫ P) ≫ rTop.ι := by
  rw [← Category.assoc t, ← Category.assoc t, hs]
  simp only [Category.assoc]

/-- The comparison isomorphism of a square in `rTop.{u}` is built from the natural isomorphisms
of its two triangles. -/
private theorem toposSquareIso_eq_natIso (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}) :
    ∃ (h₁ : stdSimplex.δ (2 : Fin 3) ≫ squareUpperTriangle ≫ σ ≫ rTop.ι =
        ((catInfinity.edgeEquiv.{u + 1} (catInfinity.vertexEquiv (squareCornerVertex σ 0 0))
          (catInfinity.vertexEquiv (squareCornerVertex σ 1 0))).symm (squareTop σ)).val)
      (h₂ : stdSimplex.δ (0 : Fin 3) ≫ squareUpperTriangle ≫ σ ≫ rTop.ι =
        ((catInfinity.edgeEquiv.{u + 1} (catInfinity.vertexEquiv (squareCornerVertex σ 1 0))
          (catInfinity.vertexEquiv (squareCornerVertex σ 1 1))).symm (squareRight σ)).val)
      (h₃ : stdSimplex.δ (1 : Fin 3) ≫ squareUpperTriangle ≫ σ ≫ rTop.ι =
        ((catInfinity.edgeEquiv.{u + 1} (catInfinity.vertexEquiv (squareCornerVertex σ 0 0))
          (catInfinity.vertexEquiv (squareCornerVertex σ 1 1))).symm (squareDiagonal σ)).val)
      (h₄ : stdSimplex.δ (2 : Fin 3) ≫ squareLowerTriangle ≫ σ ≫ rTop.ι =
        ((catInfinity.edgeEquiv.{u + 1} (catInfinity.vertexEquiv (squareCornerVertex σ 0 0))
          (catInfinity.vertexEquiv (squareCornerVertex σ 0 1))).symm (squareLeft σ)).val)
      (h₅ : stdSimplex.δ (0 : Fin 3) ≫ squareLowerTriangle ≫ σ ≫ rTop.ι =
        ((catInfinity.edgeEquiv.{u + 1} (catInfinity.vertexEquiv (squareCornerVertex σ 0 1))
          (catInfinity.vertexEquiv (squareCornerVertex σ 1 1))).symm (squareBottom σ)).val)
      (h₆ : stdSimplex.δ (1 : Fin 3) ≫ squareLowerTriangle ≫ σ ≫ rTop.ι =
        ((catInfinity.edgeEquiv.{u + 1} (catInfinity.vertexEquiv (squareCornerVertex σ 0 0))
          (catInfinity.vertexEquiv (squareCornerVertex σ 1 1))).symm (squareDiagonal σ)).val),
      toposSquareIso σ = (natIsoOfTwoSimplex _ h₁ h₂ h₃).symm ≪≫ natIsoOfTwoSimplex _ h₄ h₅ h₆ :=
  ⟨_, _, _, _, _, _, rfl⟩

/-- The top functor of a face square of a vertical prism, as a functor of the transposed
horizontal prism. -/
private theorem vPrism_squareTop {σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}} {k : Fin 3}
    (hσ : σ = ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ k) ≫ P) (a : Fin 3)
    (ha : (SimplexCategory.δ k).toOrderHom 0 = a) :
    squareTop σ =
      eqToHom (congrArg Subtype.val (vPrism_corner P hσ 0 0 a ha)) ≫
        hPrismFunc ((β_ (Δ[2] : SSet.{u + 2}) Δ[1]).hom ≫ P) a a le_rfl 0 1 (by decide) ≫
        eqToHom (congrArg Subtype.val (vPrism_corner P hσ 1 0 a ha)).symm := by
  subst hσ
  exact edgeFunctor_transport_eq
    (vPrism_edge P k SSet.ι₀ le_rfl (by decide) (by subst ha; fin_cases k <;> vprism_tac))
    (vPrism_corner P rfl 0 0 a ha) (vPrism_corner P rfl 1 0 a ha)
    (squareTopEdge_src _) (squareTopEdge_tgt _) (hPrismEdge_src _ _ _ _ _ _ _)
    (hPrismEdge_tgt _ _ _ _ _ _ _)

/-- The bottom functor of a face square of a vertical prism, as a functor of the transposed
horizontal prism. -/
private theorem vPrism_squareBottom {σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}} {k : Fin 3}
    (hσ : σ = ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ k) ≫ P) (b : Fin 3)
    (hb : (SimplexCategory.δ k).toOrderHom 1 = b) :
    squareBottom σ =
      eqToHom (congrArg Subtype.val (vPrism_corner P hσ 0 1 b hb)) ≫
        hPrismFunc ((β_ (Δ[2] : SSet.{u + 2}) Δ[1]).hom ≫ P) b b le_rfl 0 1 (by decide) ≫
        eqToHom (congrArg Subtype.val (vPrism_corner P hσ 1 1 b hb)).symm := by
  subst hσ
  exact edgeFunctor_transport_eq
    (vPrism_edge P k SSet.ι₁ le_rfl (by decide) (by subst hb; fin_cases k <;> vprism_tac))
    (vPrism_corner P rfl 0 1 b hb) (vPrism_corner P rfl 1 1 b hb)
    (squareBottomEdge_src _) (squareBottomEdge_tgt _) (hPrismEdge_src _ _ _ _ _ _ _)
    (hPrismEdge_tgt _ _ _ _ _ _ _)

/-- The right functor of a face square of a vertical prism, as a functor of the transposed
horizontal prism. -/
private theorem vPrism_squareRight {σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}} {k : Fin 3}
    (hσ : σ = ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ k) ≫ P) (a b : Fin 3)
    (ha : (SimplexCategory.δ k).toOrderHom 0 = a)
    (hb : (SimplexCategory.δ k).toOrderHom 1 = b) (hab : a ≤ b) :
    squareRight σ =
      eqToHom (congrArg Subtype.val (vPrism_corner P hσ 1 0 a ha)) ≫
        hPrismFunc ((β_ (Δ[2] : SSet.{u + 2}) Δ[1]).hom ≫ P) a b hab 1 1 (by decide) ≫
        eqToHom (congrArg Subtype.val (vPrism_corner P hσ 1 1 b hb)).symm := by
  subst hσ
  exact edgeFunctor_transport_eq
    (vPrism_edge P k (leftCylinderEndpoint 1 Δ[1]) hab (by decide)
      (by subst ha hb; fin_cases k <;> vprism_tac))
    (vPrism_corner P rfl 1 0 a ha) (vPrism_corner P rfl 1 1 b hb)
    (squareRightEdge_src _) (squareRightEdge_tgt _) (hPrismEdge_src _ _ _ _ _ _ _)
    (hPrismEdge_tgt _ _ _ _ _ _ _)

/-- The left functor of a face square of a vertical prism, as a functor of the transposed
horizontal prism. -/
private theorem vPrism_squareLeft {σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}} {k : Fin 3}
    (hσ : σ = ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ k) ≫ P) (a b : Fin 3)
    (ha : (SimplexCategory.δ k).toOrderHom 0 = a)
    (hb : (SimplexCategory.δ k).toOrderHom 1 = b) (hab : a ≤ b) :
    squareLeft σ =
      eqToHom (congrArg Subtype.val (vPrism_corner P hσ 0 0 a ha)) ≫
        hPrismFunc ((β_ (Δ[2] : SSet.{u + 2}) Δ[1]).hom ≫ P) a b hab 0 0 (by decide) ≫
        eqToHom (congrArg Subtype.val (vPrism_corner P hσ 0 1 b hb)).symm := by
  subst hσ
  exact edgeFunctor_transport_eq
    (vPrism_edge P k (leftCylinderEndpoint 0 Δ[1]) hab (by decide)
      (by subst ha hb; fin_cases k <;> vprism_tac))
    (vPrism_corner P rfl 0 0 a ha) (vPrism_corner P rfl 0 1 b hb)
    (squareLeftEdge_src _) (squareLeftEdge_tgt _) (hPrismEdge_src _ _ _ _ _ _ _)
    (hPrismEdge_tgt _ _ _ _ _ _ _)

/-- The diagonal functor of a face square of a vertical prism, as a functor of the transposed
horizontal prism. -/
private theorem vPrism_squareDiagonal {σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}} {k : Fin 3}
    (hσ : σ = ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ k) ≫ P) (a b : Fin 3)
    (ha : (SimplexCategory.δ k).toOrderHom 0 = a)
    (hb : (SimplexCategory.δ k).toOrderHom 1 = b) (hab : a ≤ b) :
    squareDiagonal σ =
      eqToHom (congrArg Subtype.val (vPrism_corner P hσ 0 0 a ha)) ≫
        hPrismFunc ((β_ (Δ[2] : SSet.{u + 2}) Δ[1]).hom ≫ P) a b hab 0 1 (by decide) ≫
        eqToHom (congrArg Subtype.val (vPrism_corner P hσ 1 1 b hb)).symm := by
  subst hσ
  exact edgeFunctor_transport_eq
    (vPrism_edge P k squareDiag hab (by decide) (by subst ha hb; fin_cases k <;> vprism_tac))
    (vPrism_corner P rfl 0 0 a ha) (vPrism_corner P rfl 1 1 b hb)
    (squareDiagEdge_src _) (squareDiagEdge_tgt _) (hPrismEdge_src _ _ _ _ _ _ _)
    (hPrismEdge_tgt _ _ _ _ _ _ _)

end VerticalPrismFaces

/-- **The 3-simplex coherence of the square comparisons of HTT Definition 7.3.1.4.** Every prism
`P : Δ[1] ⊗ Δ[2] ⟶ rTop.{u}` is coherent: the comparison isomorphism `toposSquareIso` of its outer
square is the vertical pasting of the comparison isomorphisms of its upper and lower squares,
conjugated by the natural isomorphisms extracted from the two vertical 2-simplices of `P`.
The shared corners are matched by identity functors. -/
theorem isCoherentToposPrism (P : (Δ[1] : SSet.{u + 2}) ⊗ Δ[2] ⟶ rTop.{u}) :
    IsCoherentToposPrism P := by
  rw [isCoherentToposPrism_iff_pasteCoherent]
  obtain ⟨hUO2, hUO0, hUO1, hLO2, hLO0, hLO1, hO⟩ :=
    toposSquareIso_eq_natIso (prismOuterSquare P)
  obtain ⟨hUT2, hUT0, hUT1, hLT2, hLT0, hLT1, hT⟩ := toposSquareIso_eq_natIso (prismTopSquare P)
  obtain ⟨hUB2, hUB0, hUB1, hLB2, hLB0, hLB1, hB⟩ :=
    toposSquareIso_eq_natIso (prismBottomSquare P)
  rw [hO, hT, hB]
  have eO₀₀ := vPrism_corner P (σ := prismOuterSquare P) (k := 1) rfl 0 0 0 (by decide)
  have eO₁₀ := vPrism_corner P (σ := prismOuterSquare P) (k := 1) rfl 1 0 0 (by decide)
  have eO₀₁ := vPrism_corner P (σ := prismOuterSquare P) (k := 1) rfl 0 1 2 (by decide)
  have eO₁₁ := vPrism_corner P (σ := prismOuterSquare P) (k := 1) rfl 1 1 2 (by decide)
  have eT₀₀ := vPrism_corner P (σ := prismTopSquare P) (k := 2) rfl 0 0 0 (by decide)
  have eT₁₀ := vPrism_corner P (σ := prismTopSquare P) (k := 2) rfl 1 0 0 (by decide)
  have eT₀₁ := vPrism_corner P (σ := prismTopSquare P) (k := 2) rfl 0 1 1 (by decide)
  have eT₁₁ := vPrism_corner P (σ := prismTopSquare P) (k := 2) rfl 1 1 1 (by decide)
  have eB₀₀ := vPrism_corner P (σ := prismBottomSquare P) (k := 0) rfl 0 0 1 (by decide)
  have eB₁₀ := vPrism_corner P (σ := prismBottomSquare P) (k := 0) rfl 1 0 1 (by decide)
  have eB₀₁ := vPrism_corner P (σ := prismBottomSquare P) (k := 0) rfl 0 1 2 (by decide)
  have eB₁₁ := vPrism_corner P (σ := prismBottomSquare P) (k := 0) rfl 1 1 2 (by decide)
  let Q := (β_ (Δ[2] : SSet.{u + 2}) Δ[1]).hom ≫ P
  have htO := vPrism_squareTop P (σ := prismOuterSquare P) (k := 1) rfl 0 (by decide)
  have hrO := vPrism_squareRight P (σ := prismOuterSquare P) (k := 1) rfl 0 2
    (by decide) (by decide) (by decide)
  have hlO := vPrism_squareLeft P (σ := prismOuterSquare P) (k := 1) rfl 0 2
    (by decide) (by decide) (by decide)
  have hbO := vPrism_squareBottom P (σ := prismOuterSquare P) (k := 1) rfl 2 (by decide)
  have hdO := vPrism_squareDiagonal P (σ := prismOuterSquare P) (k := 1) rfl 0 2
    (by decide) (by decide) (by decide)
  have htT := vPrism_squareTop P (σ := prismTopSquare P) (k := 2) rfl 0 (by decide)
  have hrT := vPrism_squareRight P (σ := prismTopSquare P) (k := 2) rfl 0 1
    (by decide) (by decide) (by decide)
  have hlT := vPrism_squareLeft P (σ := prismTopSquare P) (k := 2) rfl 0 1
    (by decide) (by decide) (by decide)
  have hbT := vPrism_squareBottom P (σ := prismTopSquare P) (k := 2) rfl 1 (by decide)
  have hdT := vPrism_squareDiagonal P (σ := prismTopSquare P) (k := 2) rfl 0 1
    (by decide) (by decide) (by decide)
  have htB := vPrism_squareTop P (σ := prismBottomSquare P) (k := 0) rfl 1 (by decide)
  have hrB := vPrism_squareRight P (σ := prismBottomSquare P) (k := 0) rfl 1 2
    (by decide) (by decide) (by decide)
  have hlB := vPrism_squareLeft P (σ := prismBottomSquare P) (k := 0) rfl 1 2
    (by decide) (by decide) (by decide)
  have hbB := vPrism_squareBottom P (σ := prismBottomSquare P) (k := 0) rfl 2 (by decide)
  have hdB := vPrism_squareDiagonal P (σ := prismBottomSquare P) (k := 0) rfl 1 2
    (by decide) (by decide) (by decide)
  have hsUO : squareUpperTriangle ≫ prismOuterSquare P ≫ rTop.ι =
      stdSimplex.δ (2 : Fin 4) ≫ hPrismSimplex 2 ≫ Q ≫ rTop.ι :=
    vPrism_triangle P 1 squareUpperTriangle 2 2 (by vprism_tac)
  have hsLO : squareLowerTriangle ≫ prismOuterSquare P ≫ rTop.ι =
      stdSimplex.δ (1 : Fin 4) ≫ hPrismSimplex 0 ≫ Q ≫ rTop.ι :=
    vPrism_triangle P 1 squareLowerTriangle 1 0 (by vprism_tac)
  have hsUT : squareUpperTriangle ≫ prismTopSquare P ≫ rTop.ι =
      stdSimplex.δ (3 : Fin 4) ≫ hPrismSimplex 2 ≫ Q ≫ rTop.ι :=
    vPrism_triangle P 2 squareUpperTriangle 3 2 (by vprism_tac)
  have hsLT : squareLowerTriangle ≫ prismTopSquare P ≫ rTop.ι =
      stdSimplex.δ (3 : Fin 4) ≫ hPrismSimplex 1 ≫ Q ≫ rTop.ι :=
    vPrism_triangle P 2 squareLowerTriangle 3 1 (by vprism_tac)
  have hsUB : squareUpperTriangle ≫ prismBottomSquare P ≫ rTop.ι =
      stdSimplex.δ (0 : Fin 4) ≫ hPrismSimplex 1 ≫ Q ≫ rTop.ι :=
    vPrism_triangle P 0 squareUpperTriangle 0 1 (by vprism_tac)
  have hsLB : squareLowerTriangle ≫ prismBottomSquare P ≫ rTop.ι =
      stdSimplex.δ (0 : Fin 4) ≫ hPrismSimplex 0 ≫ Q ≫ rTop.ι :=
    vPrism_triangle P 0 squareLowerTriangle 0 0 (by vprism_tac)
  exact pasteCoherent_of_hPrism Q
    eO₀₀ eO₁₀ eO₀₁ eO₁₁ eT₀₀ eT₁₀ eT₀₁ eT₁₁ eB₀₀ eB₁₀ eB₀₁ eB₁₁
    htO hrO hlO hbO hdO
    htT hrT hlT hbT hdT
    htB hrB hlB hbB hdB
    hsUO hsLO hsUT hsLT hsUB hsLB
    hUO2 hUO0 hUO1 hLO2 hLO0 hLO1 hUT2 hUT0 hUT1 hLT2 hLT0 hLT1 hUB2 hUB0 hUB1 hLB2 hLB0 hLB1

/-- **The prism coherence input of HTT Proposition 7.3.1.6(4)** holds: every prism
`P : Δ[1] ⊗ Δ[2] ⟶ rTop.{u}` is coherent. -/
theorem toposPrismCoherence : ToposPrismCoherence.{u} :=
  isCoherentToposPrism

/-- **HTT Proposition 7.3.1.6(4)**, assuming only the grid input `HasCompositionGrids p q`: if
`p_* : X ⟶ Y` and `q_* : Y ⟶ Z` are proper geometric morphisms, then so is `q_* ∘ p_*`. -/
theorem isProperGeometricMorphism_comp_of_hasCompositionGrids {X Y Z : SSet.{u + 1}}
    {p : GeometricMorphism.{u, u + 1} X Y} {q : GeometricMorphism.{u, u + 1} Y Z}
    (hp : IsProperGeometricMorphism p) (hq : IsProperGeometricMorphism q)
    (hGrid : HasCompositionGrids p q) :
    IsProperGeometricMorphism (p.comp q) :=
  isProperGeometricMorphism_comp hp hq hGrid toposPrismCoherence

end

end HigherToposTheory.ToposSquareCoherence
