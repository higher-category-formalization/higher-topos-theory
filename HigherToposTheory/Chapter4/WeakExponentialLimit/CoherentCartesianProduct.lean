module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.RealizedWeakExponential
public import HigherToposTheory.Chapter4.WeakExponentialLimit.RealizedMateEquivalence
public import HigherToposTheory.Chapter4.WeakExponentialLimit.ExponentialFamily
import all HigherToposTheory.Chapter4.WeakExponentialLimit.RealizedWeakExponential
import all HigherToposTheory.Chapter4.WeakExponentialLimit.SymmetricExponentialAdjunction
import all HigherToposTheory.Chapter4.WeakExponentialLimit.CoherentMate
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.PairedUnits
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.TwistedAttachmentEndpointProbe
import all HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import all HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import all HigherToposTheory.Chapter3.CartesianExponentials
import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import all HigherToposTheory.Chapter5.AdjunctionOppositeInterval
import Mathlib.CategoryTheory.Monoidal.Closed.Functor

/-!
# Coherent Cartesian product interchange and diagram comparisons

For any quasicategory `C` with a binary product `mul : C ⊗ C ⟶ C` given as a
right adjoint to the diagonal `lift (𝟙 C) (𝟙 C) : C ⟶ C ⊗ C`, we derive:

1. `exists_coherentIso_of_rightAdjoints`: any two right adjoints to the same
   functor between quasicategories are connected by a coherent natural
   isomorphism `D ⊗ coherentIso ⟶ C` (via `Paired` and `TwistedAttachment.endpointFibrations`).
2. `exists_cartesianProductInterchange_of_diagonalAdjunction`: `Nonempty (CartesianProductInterchange mul)`.
3. `whiskerIhomUnit_isUnit` and `isQuasicategoryLeftAdjoint_ihom`:
   postcomposition on `(ihom K).obj -` preserves universal adjunction unit
   transformations (via the canonical isomorphism between `correspondence ((ihom K).map g)`
   and the fiber of `(ihom K).map (correspondence g).projection` over the constant interval).
4. `exists_cartesianProductComparison_of_diagonalAdjunction`: builds a
   `CartesianMultiplication mul` and a compatible `ProductComparison d r mul`
   whose diagonal projections agree with `cm.diagramFirstProjection` and
   `cm.diagramSecondProjection`, discharging `exists_productComparison_of_diagramIsLimit`.
5. `isLimitDiagram_realizedZ_of_diagonalAdjunction`: combines all of the above
   with `RealizedWeakExponential` and `RealizedMateEquivalence`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
open Opposite SSet HomotopicalAlgebra
open HigherToposTheory HigherToposTheory.AdjointFunctorCategories
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v w b

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

set_option backward.isDefEq.respectTransparency false

section CoherentInterchange

private def walkingIsoOpFunctor : WalkingIso.{u} ⥤ WalkingIso.{u}ᵒᵖ where
  obj x := op x
  map {x y} _ := (Codiscrete.iso y x).hom.op

private def walkingIsoOpInverse : WalkingIso.{u}ᵒᵖ ⥤ WalkingIso.{u} where
  obj x := x.unop
  map {x y} _ := (Codiscrete.iso x.unop y.unop).hom

/-- The walking isomorphism `coherentIso` is canonically self-dual, fixing
both endpoints `x₀` and `x₁`. -/
private def coherentIsoOpIso : coherentIso.{u} ≅ coherentIso.{u}.op where
  hom := nerveMap walkingIsoOpFunctor.{u} ≫ (nerveOpIso WalkingIso.{u}).hom
  inv := (nerveOpIso WalkingIso.{u}).inv ≫ nerveMap walkingIsoOpInverse.{u}
  hom_inv_id := by
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    ext d x
    rfl
  inv_hom_id := by
    have hcomp : nerveMap walkingIsoOpInverse.{u} ≫ nerveMap walkingIsoOpFunctor.{u} =
        𝟙 (nerve WalkingIso.{u}ᵒᵖ) := by
      ext d x
      rfl
    rw [Category.assoc, ← Category.assoc (nerveMap _), hcomp, Category.id_comp, Iso.inv_hom_id]

private theorem coherentIsoOpIso_x₀ :
    (coherentIsoOpIso.{u}).hom.app (op ⦋0⦌) coherentIso.x₀ =
      opObjEquiv.symm coherentIso.x₀ := by
  apply opObjEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact ComposableArrows.ext₀ rfl

private theorem coherentIsoOpIso_x₁ :
    (coherentIsoOpIso.{u}).hom.app (op ⦋0⦌) coherentIso.x₁ =
      opObjEquiv.symm coherentIso.x₁ := by
  apply opObjEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact ComposableArrows.ext₀ rfl

private local instance subsingleton_T_point (d : SimplexCategoryᵒᵖ) :
    Subsingleton ((AdjointFunctorCategories.T (Δ[0] : SSet.{u})).obj d) := by
  constructor
  intro a b
  apply opObjEquiv.injective
  apply stdSimplex.ext
  intro i
  exact Fin.ext (by omega)

private theorem fst_T_point_comp_atPoint (C : SSet.{u}) :
    fst C (AdjointFunctorCategories.T (Δ[0] : SSet.{u})) ≫
      atPoint C (twistedPoint.{u} ≫ Tmap (𝟙 (Δ[0] : SSet.{u}))) =
    𝟙 (C ⊗ AdjointFunctorCategories.T (Δ[0] : SSet.{u})) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [atPoint]
  · ext d x
    exact Subsingleton.elim _ _

private theorem uncurry_vertex_symm {C D : SSet.{u}} (f : C ⟶ D) :
    uncurry (SSet.yonedaEquiv.symm ((functorSimplicialSetVertexEquiv C D).symm f)) =
      fst C Δ[0] ≫ f := by
  have h : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hu := uncurry_functionSpaceDiagramPoint f (Δ[0] : SSet.{u})
  rw [h, Category.id_comp] at hu
  exact hu

private theorem uncurry_diagramVertex {C D : SSet.{u}} (f : C ⟶ D) :
    uncurry (SSet.yonedaEquiv.symm (diagramVertex f)) = fst C Δ[0] ≫ f :=
  uncurry_vertex_symm f

private theorem mem_funLeft_zero {C D : SSet.{u}} (f : C ⟶ D)
    (hf : ∃ g : D ⟶ C, IsQuasicategoryLeftAdjoint f g) :
    (functorSimplicialSetVertexEquiv C D).symm f ∈ (FunLeft C D).obj (op ⦋0⦌) := by
  intro i
  have hi : i = 𝟙 ⦋0⦌ := Subsingleton.elim i (𝟙 ⦋0⦌)
  subst hi
  change ∃ g : D ⟶ C, IsQuasicategoryLeftAdjoint
    (functorSimplicialSetVertexEquiv C D
      (((functorSimplicialSet C D).map (𝟙 (op ⦋0⦌)))
        ((functorSimplicialSetVertexEquiv C D).symm f))) g
  rw [CategoryTheory.Functor.map_id, types_id_apply, Equiv.apply_symm_apply]
  exact hf

private theorem mem_funRight_zero {C D : SSet.{u}} (g : D ⟶ C)
    (hg : ∃ f : C ⟶ D, IsQuasicategoryLeftAdjoint f g) :
    (functorSimplicialSetVertexEquiv D C).symm g ∈ (FunRight D C).obj (op ⦋0⦌) := by
  intro i
  have hi : i = 𝟙 ⦋0⦌ := Subsingleton.elim i (𝟙 ⦋0⦌)
  subst hi
  change ∃ f : C ⟶ D, IsQuasicategoryLeftAdjoint f
    (functorSimplicialSetVertexEquiv D C
      (((functorSimplicialSet D C).map (𝟙 (op ⦋0⦌)))
        ((functorSimplicialSetVertexEquiv D C).symm g)))
  rw [CategoryTheory.Functor.map_id, types_id_apply, Equiv.apply_symm_apply]
  exact hg

private theorem leftAt_vertex {C D : SSet.{u}} [D.Quasicategory]
    (f : C ⟶ D) (hf : ∃ g : D ⟶ C, IsQuasicategoryLeftAdjoint f g) :
    let v : (FunLeft C D : SSet) _⦋0⦌ :=
      ⟨(functorSimplicialSetVertexEquiv C D).symm f, mem_funLeft_zero f hf⟩
    leftAt (SSet.yonedaEquiv.symm v) (𝟙 (Δ[0] : SSet.{u})) = f := by
  intro v
  unfold leftAt leftFamily atPoint
  change lift (𝟙 C) (stdSimplex.isTerminalObj₀.from C ≫ 𝟙 Δ[0]) ≫
    uncurry (SSet.yonedaEquiv.symm ((functorSimplicialSetVertexEquiv C D).symm f)) = f
  rw [Category.comp_id, uncurry_vertex_symm, lift_fst_assoc, Category.id_comp]

private theorem rightAt_vertex {C D : SSet.{u}} [C.Quasicategory]
    (g : D ⟶ C) (hg : ∃ f : C ⟶ D, IsQuasicategoryLeftAdjoint f g) :
    let v : (FunRight D C : SSet) _⦋0⦌ :=
      ⟨(functorSimplicialSetVertexEquiv D C).symm g, mem_funRight_zero g hg⟩
    let r : (Δ[0] : SSet.{u}) ⟶ (FunRight D C : SSet).op :=
      SSet.yonedaEquiv.symm (opObjEquiv.symm v)
    rightAt r (𝟙 (Δ[0] : SSet.{u})) = g := by
  intro v r
  unfold rightAt rightFamily atPoint
  have hr : opFunctor.map r ≫ opFunctorCompOpFunctorIso.hom.app _ ≫ (FunRight D C).ι =
      (stdSimplex.opIso ⦋0⦌).hom ≫
        SSet.yonedaEquiv.symm ((functorSimplicialSetVertexEquiv D C).symm g) := by
    have h1 : (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map r ≫
        opFunctorCompOpFunctorIso.hom.app _ ≫ (FunRight D C).ι =
        SSet.yonedaEquiv.symm ((functorSimplicialSetVertexEquiv D C).symm g) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      have hr' : r = SSet.const (opObjEquiv.symm v) := SSet.yonedaEquiv_symm_zero _
      rw [hr', ← Category.assoc, opFunctor_map_const_vertex, Iso.inv_hom_id_assoc,
        SSet.const_comp, SSet.yonedaEquiv_const]
      rfl
    have h2 := congrArg ((stdSimplex.opIso ⦋0⦌).hom ≫ ·) h1
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp] at h2
    exact h2
  rw [hr, uncurry_natural_left]
  change lift (𝟙 D) _ ≫ (D ◁ (stdSimplex.opIso ⦋0⦌).hom) ≫
    uncurry (SSet.yonedaEquiv.symm ((functorSimplicialSetVertexEquiv D C).symm g)) = g
  rw [uncurry_vertex_symm, ← Category.assoc, lift_whiskerLeft, lift_fst_assoc, Category.id_comp]

/-- Build a 0-simplex of `Paired C D` from a concrete adjunction unit transformation. -/
private def pairedVertexOfUnit {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit) :
    (Paired C D) _⦋0⦌ := by
  have hadj : IsQuasicategoryLeftAdjoint f g :=
    (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).2 ⟨η, hη⟩
  let vf : (FunLeft C D : SSet) _⦋0⦌ :=
    ⟨(functorSimplicialSetVertexEquiv C D).symm f, mem_funLeft_zero f ⟨g, hadj⟩⟩
  let vg : (FunRight D C : SSet) _⦋0⦌ :=
    ⟨(functorSimplicialSetVertexEquiv D C).symm g, mem_funRight_zero g ⟨f, hadj⟩⟩
  let l : (Δ[0] : SSet.{u}) ⟶ (FunLeft C D : SSet) := SSet.yonedaEquiv.symm vf
  let r : (Δ[0] : SSet.{u}) ⟶ (FunRight D C : SSet).op := SSet.yonedaEquiv.symm (opObjEquiv.symm vg)
  have hl : leftAt l (𝟙 (Δ[0] : SSet.{u})) = f := leftAt_vertex f ⟨g, hadj⟩
  have hr : rightAt r (𝟙 (Δ[0] : SSet.{u})) = g := rightAt_vertex g ⟨f, hadj⟩
  have hcomp : composite l r = fst C (T (Δ[0] : SSet.{u})) ≫ f ≫ g := by
    have h1 := composite_at l r (𝟙 (Δ[0] : SSet.{u}))
    rw [hl, hr] at h1
    have h2 := congrArg (fst C (T (Δ[0] : SSet.{u})) ≫ ·) h1
    rw [← Category.assoc, fst_T_point_comp_atPoint, Category.id_comp] at h2
    exact h2
  let fam : Families C D (Δ[0] : SSet.{u}) :=
    { left := l
      right := r
      unitFamily :=
        { h := (fst C (T (Δ[0] : SSet.{u})) ▷ (Δ[1] : SSet.{u})) ≫ η.h
          h₀ := by
            change IntervalCorrespondence.intervalFace _ 0 ≫ _ = _
            rw [← Category.assoc, intervalFace_whiskerRight, Category.assoc]
            exact (congrArg (fst C (T (Δ[0] : SSet.{u})) ≫ ·) η.h₀).trans (Category.comp_id _)
          h₁ := by
            change IntervalCorrespondence.intervalFace _ 1 ≫ _ = _
            rw [← Category.assoc, intervalFace_whiskerRight, Category.assoc]
            exact (congrArg (fst C (T (Δ[0] : SSet.{u})) ≫ ·) η.h₁).trans hcomp.symm
          rel := by
            apply SSet.hom_ext
            intro d
            apply ConcreteCategory.hom_ext
            rintro ⟨⟨_, h⟩, _⟩
            exact False.elim h } }
  refine ⟨fam, fun a ↦ ?_⟩
  have ha : a = 𝟙 (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.hom_ext _ _
  subst ha
  change IsUniversalUnit (leftAt l (𝟙 _)) (rightAt r (𝟙 _))
    ((atPoint C (twistedPoint ≫ Tmap (𝟙 _)) ▷ (Δ[1] : SSet.{u})) ≫
      (fst C (T (Δ[0] : SSet.{u})) ▷ (Δ[1] : SSet.{u})) ≫ η.h)
  rw [hl, hr, ← MonoidalCategory.comp_whiskerRight_assoc, atPoint_fst, id_whiskerRight,
    Category.id_comp]
  exact ⟨η, rfl, hη⟩

/-- Any two right adjoints to the same functor between quasicategories are
connected by a coherent natural isomorphism `D ⊗ coherentIso ⟶ C`. -/
theorem exists_coherentIso_of_rightAdjoints {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g₁ g₂ : D ⟶ C}
    (h₁ : IsQuasicategoryLeftAdjoint f g₁) (h₂ : IsQuasicategoryLeftAdjoint f g₂) :
    ∃ H : D ⊗ coherentIso.{u} ⟶ C,
      lift (𝟙 D) (SSet.const coherentIso.x₀) ≫ H = g₁ ∧
      lift (𝟙 D) (SSet.const coherentIso.x₁) ≫ H = g₂ := by
  obtain ⟨η₁, hη₁⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g₁).1 h₁
  obtain ⟨η₂, hη₂⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g₂).1 h₂
  let p₁ : (Paired C D) _⦋0⦌ := pairedVertexOfUnit η₁ hη₁
  let p₂ : (Paired C D) _⦋0⦌ := pairedVertexOfUnit η₂ hη₂
  have hSameLeft : (leftEndpoint C D).app (op ⦋0⦌) p₁ = (leftEndpoint C D).app (op ⦋0⦌) p₂ := by
    change SSet.yonedaEquiv p₁.val.left = SSet.yonedaEquiv p₂.val.left
    rfl
  let vf := (leftEndpoint C D).app (op ⦋0⦌) p₁
  let S₀ : coherentIso.{u}.Subcomplex := Subcomplex.ofSimplex coherentIso.x₀
  let S₁ : coherentIso.{u}.Subcomplex := Subcomplex.ofSimplex coherentIso.x₁
  let A : coherentIso.{u}.Subcomplex := S₀ ⊔ S₁
  have hDisj : ∀ (d : SimplexCategoryᵒᵖ) (s : coherentIso.{u}.obj d),
      s ∈ S₀.obj d → s ∈ S₁.obj d → False := by
    intro d s hs₀ hs₁
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hs₀ hs₁
    obtain ⟨φ₀, hφ₀⟩ := hs₀
    obtain ⟨φ₁, hφ₁⟩ := hs₁
    have h0 := congrArg (fun u : coherentIso.{u}.obj d ↦ u.obj 0) (hφ₀.trans hφ₁.symm)
    change WalkingIso.zero = WalkingIso.one at h0
    have hb := congrArg WalkingIso.equivBool h0
    exact Bool.false_ne_true hb
  classical
  let u : (A : SSet.{u}) ⟶ Paired C D :=
    { app := fun d ↦ ↾fun s ↦
        if s.val ∈ S₀.obj d then (SSet.const p₁ : coherentIso.{u} ⟶ Paired C D).app d s.val
        else (SSet.const p₂ : coherentIso.{u} ⟶ Paired C D).app d s.val
      naturality := fun {d e} φ ↦ by
        apply ConcreteCategory.hom_ext
        rintro ⟨s, hs⟩
        change (if coherentIso.map φ s ∈ S₀.obj e then _ else _) =
          (Paired C D).map φ (if s ∈ S₀.obj d then _ else _)
        by_cases h0 : s ∈ S₀.obj d
        · have h0' : coherentIso.map φ s ∈ S₀.obj e := S₀.map φ h0
          simp only [h0, h0', ↓reduceIte]
          exact ((SSet.const p₁ : coherentIso.{u} ⟶ Paired C D).naturality_apply φ s).symm
        · have h1 : s ∈ S₁.obj d := hs.resolve_left h0
          have h1' : coherentIso.map φ s ∈ S₁.obj e := S₁.map φ h1
          have h0' : coherentIso.map φ s ∉ S₀.obj e := fun hc ↦ hDisj e _ hc h1'
          simp only [h0, h0', ↓reduceIte]
          exact ((SSet.const p₂ : coherentIso.{u} ⟶ Paired C D).naturality_apply φ s).symm }
  have huLeft : u ≫ leftEndpoint C D = A.ι ≫ SSet.const vf := by
    ext d ⟨s, hs⟩
    change (leftEndpoint C D).app d (if s ∈ S₀.obj d then _ else _) =
      (SSet.const vf : coherentIso.{u} ⟶ (FunLeft C D : SSet)).app d s
    by_cases h0 : s ∈ S₀.obj d
    · simp only [h0, ↓reduceIte]
      exact congrArg (fun k : coherentIso.{u} ⟶ (FunLeft C D : SSet) ↦ k.app d s)
        (SSet.const_comp (X := coherentIso.{u}) p₁ (leftEndpoint C D))
    · simp only [h0, ↓reduceIte]
      exact (congrArg (fun k : coherentIso.{u} ⟶ (FunLeft C D : SSet) ↦ k.app d s)
        (SSet.const_comp (X := coherentIso.{u}) p₂ (leftEndpoint C D))).trans
          (congrArg (fun v ↦ (SSet.const v : coherentIso.{u} ⟶ _).app d s) hSameLeft.symm)
  have hLift : HasLiftingProperty A.ι (leftEndpoint C D) :=
    TwistedAttachment.endpointFibrations.1 A.ι inferInstance
  let sq : CommSq u A.ι (leftEndpoint C D) (SSet.const vf) := ⟨huLeft⟩
  let γ : coherentIso.{u} ⟶ Paired C D := sq.lift
  have hγ0 : SSet.const (X := (Δ[0] : SSet.{u})) coherentIso.x₀ ≫ γ =
      SSet.const (X := (Δ[0] : SSet.{u})) p₁ := by
    let j₀ : (Δ[0] : SSet.{u}) ⟶ (A : SSet.{u}) :=
      Subcomplex.lift (SSet.const coherentIso.x₀) (by
        rw [Subcomplex.range_eq_ofSimplex]
        exact le_sup_left)
    have hj₀ : j₀ ≫ A.ι = SSet.const coherentIso.x₀ := Subcomplex.lift_ι _ _
    rw [← hj₀, Category.assoc, sq.fac_left]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    have hmem : coherentIso.x₀ ∈ S₀.obj (op ⦋0⦌) := Subcomplex.mem_ofSimplex_obj coherentIso.x₀
    change (if coherentIso.x₀ ∈ S₀.obj (op ⦋0⦌) then _ else _) = _
    simp only [hmem, ↓reduceIte]
    exact SSet.yonedaEquiv_const p₁
  have hγ1 : SSet.const (X := (Δ[0] : SSet.{u})) coherentIso.x₁ ≫ γ =
      SSet.const (X := (Δ[0] : SSet.{u})) p₂ := by
    let j₁ : (Δ[0] : SSet.{u}) ⟶ (A : SSet.{u}) :=
      Subcomplex.lift (SSet.const coherentIso.x₁) (by
        rw [Subcomplex.range_eq_ofSimplex]
        exact le_sup_right)
    have hj₁ : j₁ ≫ A.ι = SSet.const coherentIso.x₁ := Subcomplex.lift_ι _ _
    rw [← hj₁, Category.assoc, sq.fac_left]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    have hmem : coherentIso.x₁ ∉ S₀.obj (op ⦋0⦌) :=
      fun hc ↦ hDisj _ _ hc (Subcomplex.mem_ofSimplex_obj coherentIso.x₁)
    change (if coherentIso.x₁ ∈ S₀.obj (op ⦋0⦌) then _ else _) = _
    simp only [hmem, ↓reduceIte]
    exact SSet.yonedaEquiv_const p₂
  let r : coherentIso.{u} ⟶ (FunRight D C : SSet).op := γ ≫ rightEndpoint C D
  let H : D ⊗ coherentIso.{u} ⟶ C := (D ◁ (coherentIsoOpIso.{u}).hom) ≫ rightFamily r
  have hPoint (x : coherentIso.{u} _⦋0⦌)
      (hx : (coherentIsoOpIso.{u}).hom.app (op ⦋0⦌) x = opObjEquiv.symm x) :
      lift (𝟙 D) (SSet.const x) ≫ H = rightAt r (SSet.const x) := by
    have hx' : SSet.const x ≫ (coherentIsoOpIso.{u}).hom =
        (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (SSet.const x) := by
      rw [SSet.const_comp, hx, opFunctor_map_const_vertex, Iso.inv_hom_id_assoc]
    change lift (𝟙 D) (SSet.const x) ≫ (D ◁ (coherentIsoOpIso.{u}).hom) ≫ rightFamily r =
      atPoint D ((stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (SSet.const x)) ≫ rightFamily r
    rw [← Category.assoc, lift_whiskerLeft, ← hx']
    rfl
  refine ⟨H, ?_, ?_⟩
  · rw [hPoint coherentIso.x₀ coherentIsoOpIso_x₀]
    have h1 : rightAt r (SSet.const coherentIso.x₀) =
        rightAt (SSet.const coherentIso.x₀ ≫ r) (𝟙 (Δ[0] : SSet.{u})) := by
      have h := rightAt_comp (r := r) (j := SSet.const coherentIso.x₀) (a := 𝟙 (Δ[0] : SSet.{u}))
      rw [Category.id_comp] at h
      exact h.symm
    rw [h1]
    have h2 : SSet.const coherentIso.x₀ ≫ r = p₁.val.right := by
      dsimp only [r]
      rw [← Category.assoc, hγ0, SSet.const_comp, ← SSet.yonedaEquiv_symm_zero,
        rightEndpoint_app_yoneda]
    rw [h2]
    exact rightAt_vertex g₁ ⟨f, h₁⟩
  · rw [hPoint coherentIso.x₁ coherentIsoOpIso_x₁]
    have h1 : rightAt r (SSet.const coherentIso.x₁) =
        rightAt (SSet.const coherentIso.x₁ ≫ r) (𝟙 (Δ[0] : SSet.{u})) := by
      have h := rightAt_comp (r := r) (j := SSet.const coherentIso.x₁) (a := 𝟙 (Δ[0] : SSet.{u}))
      rw [Category.id_comp] at h
      exact h.symm
    rw [h1]
    have h2 : SSet.const coherentIso.x₁ ≫ r = p₂.val.right := by
      dsimp only [r]
      rw [← Category.assoc, hγ1, SSet.const_comp, ← SSet.yonedaEquiv_symm_zero,
        rightEndpoint_app_yoneda]
    rw [h2]
    exact rightAt_vertex g₂ ⟨f, h₂⟩

private theorem diag_comp_braiding (C : SSet.{u}) :
    lift (𝟙 C) (𝟙 C) ≫ (β_ C C).hom = lift (𝟙 C) (𝟙 C) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

private theorem isQuasicategoryLeftAdjoint_braiding_comp {C : SSet.{u}} [C.Quasicategory]
    {mul : C ⊗ C ⟶ C} (h : IsQuasicategoryLeftAdjoint (lift (𝟙 C) (𝟙 C)) mul) :
    IsQuasicategoryLeftAdjoint (lift (𝟙 C) (𝟙 C)) ((β_ C C).hom ≫ mul) := by
  let Δ := lift (𝟙 C) (𝟙 C)
  let : (C ⊗ C).Quasicategory := quasicategory_tensor
  let : C.op.Quasicategory := quasicategory_op
  let : (C ⊗ C).op.Quasicategory := quasicategory_op
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation Δ mul).1 h
  let η' : AdjunctionUnitTransformation Δ ((β_ C C).hom ≫ mul) :=
    { h := η.h
      h₀ := η.h₀
      h₁ := η.h₁.trans (by
        change Δ ≫ mul = Δ ≫ (β_ C C).hom ≫ mul
        rw [← Category.assoc, diag_comp_braiding])
      rel := η.rel }
  apply (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation Δ ((β_ C C).hom ≫ mul)).2
  refine ⟨η', fun x y ↦ ?_⟩
  let b := opFunctor.map (β_ C C).hom
  let bi := opFunctor.map (β_ C C).inv
  have hbbi : b ≫ bi = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  have hbib : bi ≫ b = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  have hΔx : b.app (op ⦋0⦌) (opObjEquiv.symm (Δ.app (op ⦋0⦌) x)) =
      opObjEquiv.symm (Δ.app (op ⦋0⦌) x) := by
    apply opObjEquiv.injective
    change ((β_ C C).hom).app (op ⦋0⦌) (Δ.app (op ⦋0⦌) x) = Δ.app (op ⦋0⦌) x
    exact congrArg (fun k : C ⟶ C ⊗ C ↦ k.app (op ⦋0⦌) x) (diag_comp_braiding C)
  let y' : (C ⊗ C) _⦋0⦌ := ((β_ C C).hom).app (op ⦋0⦌) y
  have hy' : b.app (op ⦋0⦌) (opObjEquiv.symm y) = opObjEquiv.symm y' := rfl
  have hSpaceEq : LeanFormalizations.Quasicategories.rightMappingSpace
      (b.app (op ⦋0⦌) (opObjEquiv.symm y)) (b.app (op ⦋0⦌) (opObjEquiv.symm (Δ.app (op ⦋0⦌) x))) =
      LeanFormalizations.Quasicategories.rightMappingSpace (opObjEquiv.symm y')
        (opObjEquiv.symm (Δ.app (op ⦋0⦌) x)) := by
    rw [hy', hΔx]
  let mapB : LeanFormalizations.Quasicategories.rightMappingSpace (opObjEquiv.symm y)
      (opObjEquiv.symm (Δ.app (op ⦋0⦌) x)) ⟶
      LeanFormalizations.Quasicategories.rightMappingSpace (opObjEquiv.symm y')
        (opObjEquiv.symm (Δ.app (op ⦋0⦌) x)) :=
    LeanFormalizations.Quasicategories.rightMappingSpaceMap b (opObjEquiv.symm y)
      (opObjEquiv.symm (Δ.app (op ⦋0⦌) x)) ≫ eqToHom hSpaceEq
  have hIsoB : IsIso mapB := by
    have hbi (v : (C ⊗ C).op _⦋0⦌) : bi.app (op ⦋0⦌) (b.app (op ⦋0⦌) v) = v :=
      congrArg (fun k : (C ⊗ C).op ⟶ (C ⊗ C).op ↦ k.app (op ⦋0⦌) v) hbbi
    have hSpaceEq2 : LeanFormalizations.Quasicategories.rightMappingSpace
        (bi.app (op ⦋0⦌) (b.app (op ⦋0⦌) (opObjEquiv.symm y)))
        (bi.app (op ⦋0⦌) (b.app (op ⦋0⦌) (opObjEquiv.symm (Δ.app (op ⦋0⦌) x)))) =
        LeanFormalizations.Quasicategories.rightMappingSpace (opObjEquiv.symm y)
          (opObjEquiv.symm (Δ.app (op ⦋0⦌) x)) := by
      rw [hbi, hbi]
    let mapBi : LeanFormalizations.Quasicategories.rightMappingSpace (opObjEquiv.symm y')
        (opObjEquiv.symm (Δ.app (op ⦋0⦌) x)) ⟶
        LeanFormalizations.Quasicategories.rightMappingSpace (opObjEquiv.symm y)
          (opObjEquiv.symm (Δ.app (op ⦋0⦌) x)) :=
      eqToHom hSpaceEq.symm ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMap bi
          (b.app (op ⦋0⦌) (opObjEquiv.symm y))
          (b.app (op ⦋0⦌) (opObjEquiv.symm (Δ.app (op ⦋0⦌) x))) ≫
        eqToHom hSpaceEq2
    refine ⟨⟨mapBi, ?_, ?_⟩⟩
    · dsimp only [mapB, mapBi]
      rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← Category.assoc,
        ← LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp]
      have hcomp_id : LeanFormalizations.Quasicategories.rightMappingSpaceMap (b ≫ bi)
          (opObjEquiv.symm y) (opObjEquiv.symm (Δ.app (op ⦋0⦌) x)) ≫ eqToHom hSpaceEq2 = 𝟙 _ := by
        have h : ∀ (f : (C ⊗ C).op ⟶ (C ⊗ C).op) (hf : f = 𝟙 _),
            LeanFormalizations.Quasicategories.rightMappingSpaceMap f
              (opObjEquiv.symm y) (opObjEquiv.symm (Δ.app (op ⦋0⦌) x)) ≫
              eqToHom (by subst hf; rfl) = 𝟙 _ := by
          rintro _ rfl
          rw [eqToHom_refl, Category.comp_id]
          exact LeanFormalizations.Quasicategories.rightMappingSpaceMap_id _ _
        exact h (b ≫ bi) hbbi
      exact hcomp_id
    · dsimp only [mapB, mapBi]
      rw [Category.assoc, Category.assoc]
      have hcomp_id : LeanFormalizations.Quasicategories.rightMappingSpaceMap bi
          (b.app (op ⦋0⦌) (opObjEquiv.symm y))
          (b.app (op ⦋0⦌) (opObjEquiv.symm (Δ.app (op ⦋0⦌) x))) ≫ eqToHom hSpaceEq2 ≫
          LeanFormalizations.Quasicategories.rightMappingSpaceMap b (opObjEquiv.symm y)
            (opObjEquiv.symm (Δ.app (op ⦋0⦌) x)) = 𝟙 _ := by
        have hnat : ∀ (u₁ u₂ v₁ v₂ : (C ⊗ C).op _⦋0⦌) (hu₁ : u₁ = v₁) (hu₂ : u₂ = v₂) (p₁ p₂),
            eqToHom p₁ ≫
              LeanFormalizations.Quasicategories.rightMappingSpaceMap b v₁ v₂ =
            LeanFormalizations.Quasicategories.rightMappingSpaceMap b u₁ u₂ ≫
              eqToHom p₂ := by
          rintro _ _ _ _ rfl rfl _ _
          simp
        rw [hnat _ _ _ _ (hbi (opObjEquiv.symm y)) (hbi (opObjEquiv.symm (Δ.app (op ⦋0⦌) x)))
            hSpaceEq2 (by rw [hbi, hbi]),
          ← Category.assoc, ← LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp]
        have h : ∀ (f : (C ⊗ C).op ⟶ (C ⊗ C).op) (hf : f = 𝟙 _),
            LeanFormalizations.Quasicategories.rightMappingSpaceMap f
              (b.app (op ⦋0⦌) (opObjEquiv.symm y))
              (b.app (op ⦋0⦌) (opObjEquiv.symm (Δ.app (op ⦋0⦌) x))) ≫
              eqToHom (by subst hf; rfl) = 𝟙 _ := by
          intro f hf
          subst hf
          rw [eqToHom_refl, Category.comp_id]
          exact LeanFormalizations.Quasicategories.rightMappingSpaceMap_id _ _
        exact h (bi ≫ b) hbib
      calc eqToHom hSpaceEq.symm ≫
            (LeanFormalizations.Quasicategories.rightMappingSpaceMap bi
                (b.app (op ⦋0⦌) (opObjEquiv.symm y))
                (b.app (op ⦋0⦌) (opObjEquiv.symm (Δ.app (op ⦋0⦌) x))) ≫
              eqToHom hSpaceEq2) ≫
            LeanFormalizations.Quasicategories.rightMappingSpaceMap b (opObjEquiv.symm y)
              (opObjEquiv.symm (Δ.app (op ⦋0⦌) x)) ≫
            eqToHom hSpaceEq
          = eqToHom hSpaceEq.symm ≫
              (LeanFormalizations.Quasicategories.rightMappingSpaceMap bi
                  (b.app (op ⦋0⦌) (opObjEquiv.symm y))
                  (b.app (op ⦋0⦌) (opObjEquiv.symm (Δ.app (op ⦋0⦌) x))) ≫
                eqToHom hSpaceEq2 ≫
                LeanFormalizations.Quasicategories.rightMappingSpaceMap b (opObjEquiv.symm y)
                  (opObjEquiv.symm (Δ.app (op ⦋0⦌) x))) ≫
              eqToHom hSpaceEq := by simp only [Category.assoc]
        _ = eqToHom hSpaceEq.symm ≫ 𝟙 _ ≫ eqToHom hSpaceEq := by rw [hcomp_id]
        _ = 𝟙 _ := by rw [Category.id_comp, eqToHom_trans, eqToHom_refl]
  have hcomp : η'.mappingSpaceComparison x y = mapB ≫ η.mappingSpaceComparison x y' := by
    unfold AdjunctionUnitTransformation.mappingSpaceComparison mapB
    rw [Category.assoc]
    have hmap : LeanFormalizations.Quasicategories.rightMappingSpaceMap
        (opFunctor.map ((β_ C C).hom ≫ mul)) (opObjEquiv.symm y)
        (opObjEquiv.symm (Δ.app (op ⦋0⦌) x)) =
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap b (opObjEquiv.symm y)
          (opObjEquiv.symm (Δ.app (op ⦋0⦌) x)) ≫ eqToHom hSpaceEq) ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map mul)
          (opObjEquiv.symm y') (opObjEquiv.symm (Δ.app (op ⦋0⦌) x)) := by
      have h1 : ∀ (g : (C ⊗ C).op ⟶ C.op) (hg : g = b ≫ opFunctor.map mul),
          LeanFormalizations.Quasicategories.rightMappingSpaceMap g (opObjEquiv.symm y)
            (opObjEquiv.symm (Δ.app (op ⦋0⦌) x)) =
          (LeanFormalizations.Quasicategories.rightMappingSpaceMap b (opObjEquiv.symm y)
            (opObjEquiv.symm (Δ.app (op ⦋0⦌) x)) ≫ eqToHom hSpaceEq) ≫
          LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map mul)
            (opObjEquiv.symm y') (opObjEquiv.symm (Δ.app (op ⦋0⦌) x)) ≫
          eqToHom (by
            subst hg
            change LeanFormalizations.Quasicategories.rightMappingSpace
                ((opFunctor.map mul).app (op ⦋0⦌) (opObjEquiv.symm y'))
                ((opFunctor.map mul).app (op ⦋0⦌) (opObjEquiv.symm (Δ.app (op ⦋0⦌) x))) =
              LeanFormalizations.Quasicategories.rightMappingSpace
                ((opFunctor.map mul).app (op ⦋0⦌) (b.app (op ⦋0⦌) (opObjEquiv.symm y)))
                ((opFunctor.map mul).app (op ⦋0⦌) (b.app (op ⦋0⦌) (opObjEquiv.symm (Δ.app (op ⦋0⦌) x))))
            rw [hy', hΔx]) := by
        intro g hg
        subst hg
        rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp, Category.assoc]
        have hnat : ∀ (u₁ u₂ v₁ v₂ : (C ⊗ C).op _⦋0⦌) (hu₁ : u₁ = v₁) (hu₂ : u₂ = v₂) (p₁ p₂),
            LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map mul) u₁ u₂ =
              eqToHom p₁ ≫
              LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map mul) v₁ v₂ ≫
              eqToHom p₂ := by
          rintro _ _ _ _ rfl rfl _ _
          simp
        exact congrArg (LeanFormalizations.Quasicategories.rightMappingSpaceMap b _ _ ≫ ·)
          (hnat _ _ _ _ hy' hΔx _ _)
      simpa only [eqToHom_refl, Category.comp_id] using
        h1 (opFunctor.map ((β_ C C).hom ≫ mul)) (opFunctor.map_comp _ _)
    rw [hmap, Category.assoc]
    congr 1
  rw [hcomp, Functor.map_comp]
  have := hη x y'
  infer_instance

/-- Any right adjoint `mul : C ⊗ C ⟶ C` to the diagonal `lift (𝟙 C) (𝟙 C)`
admits a coherent Cartesian interchange `CartesianProductInterchange mul`. -/
theorem exists_cartesianProductInterchange_of_diagonalAdjunction {C : SSet.{u}} [C.Quasicategory]
    {mul : C ⊗ C ⟶ C} (h : IsQuasicategoryLeftAdjoint (lift (𝟙 C) (𝟙 C)) mul) :
    Nonempty (CartesianProductInterchange mul) := by
  let : (C ⊗ C).Quasicategory := quasicategory_tensor
  obtain ⟨H, h₀, h₁⟩ := exists_coherentIso_of_rightAdjoints h (isQuasicategoryLeftAdjoint_braiding_comp h)
  exact ⟨⟨H, h₀, h₁⟩⟩

end CoherentInterchange

section IhomAdjunction

private abbrev OpF := SSet.opFunctor.{u}

private instance : OpF.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
private instance : PreservesLimits OpF.{u} :=
  SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
private instance : MonoidalClosedFunctor OpF.{u} :=
  cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts OpF SSet.opEquivalence.toAdjunction

/-- Opposite commutes with `ihom K` in any universe `u`. -/
private def ihomOpIso (K D : SSet.{u}) : ((ihom K).obj D).op ≅ (ihom K.op).obj D.op :=
  asIso ((expComparison OpF K).app D)

private theorem ihomOpIso_naturality (K : SSet.{u}) {X Y : SSet.{u}} (p : X ⟶ Y) :
    OpF.map ((ihom K).map p) ≫ (ihomOpIso K Y).hom =
      (ihomOpIso K X).hom ≫ (ihom K.op).map (OpF.map p) :=
  (expComparison OpF K).naturality p

private theorem ihomOpIso_evalAtVertex (K X : SSet.{u}) (k : K _⦋0⦌) :
    (ihomOpIso K X).hom ≫ evalAtVertex (opObjEquiv.symm k) X.op =
      OpF.map (evalAtVertex k X) := by
  change (expComparison OpF K).app X ≫ lift (SSet.const (opObjEquiv.symm k)) (𝟙 _) ≫
      (ihom.ev K.op).app X.op = OpF.map (lift (SSet.const k) (𝟙 _) ≫ (ihom.ev K).app X)
  rw [Functor.map_comp, ← Category.assoc]
  have h1 : (expComparison OpF K).app X ≫ lift (SSet.const (opObjEquiv.symm k)) (𝟙 _) =
      lift (SSet.const (opObjEquiv.symm k)) (𝟙 _) ≫ (K.op ◁ (expComparison OpF K).app X) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  rw [h1, Category.assoc]
  have hev : (K.op ◁ (expComparison OpF K).app X) ≫ (ihom.ev K.op).app X.op =
      inv (CartesianMonoidalCategory.prodComparison OpF K ((ihom K).obj X)) ≫
        OpF.map ((ihom.ev K).app X) := by
    change uncurry ((expComparison OpF K).app X) = _
    rw [uncurry_expComparison]
  rw [hev, ← Category.assoc]
  congr 1
  rw [IsIso.comp_inv_eq]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst]
    change SSet.const (opObjEquiv.symm k) = OpF.map (lift (SSet.const k) (𝟙 _)) ≫
      CartesianMonoidalCategory.prodComparison OpF K ((ihom K).obj X) ≫ fst K.op ((ihom K).obj X).op
    rw [CartesianMonoidalCategory.prodComparison_fst, ← Functor.map_comp, lift_fst]
    ext d x
    apply opObjEquiv.injective
    change K.map _ k = K.map _ k
    congr 1
  · rw [Category.assoc, lift_snd]
    change 𝟙 _ = OpF.map (lift (SSet.const k) (𝟙 _)) ≫
      CartesianMonoidalCategory.prodComparison OpF K ((ihom K).obj X) ≫ snd K.op ((ihom K).obj X).op
    rw [CartesianMonoidalCategory.prodComparison_snd, ← Functor.map_comp, lift_snd,
      CategoryTheory.Functor.map_id]

/-- HTT 3.1.2.1 dualized: for a coCartesian fibration `p : X ⟶ S`, `(ihom K).map p`
is a coCartesian fibration, and an edge of `(ihom K).obj X` is coCartesian iff
its evaluation at every vertex of `K` is coCartesian. -/
private theorem isCocartesianFibration_ihom_map {X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p) (K : SSet.{u}) :
    IsCocartesianFibration ((ihom K).map p) := by
  change IsCartesianFibration (OpF.map ((ihom K).map p))
  have hpb : IsPullback (ihomOpIso K X).hom (OpF.map ((ihom K).map p))
      ((ihom K.op).map (OpF.map p)) (ihomOpIso K S).hom :=
    IsPullback.of_horiz_isIso ⟨(ihomOpIso_naturality K p).symm⟩
  exact isCartesianFibration_of_isPullback hpb (isCartesianFibration_ihom_map hp K.op)

private theorem isCocartesianEdge_ihom_map_iff {X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p) (K : SSet.{u}) (e : (Δ[1] : SSet.{u}) ⟶ (ihom K).obj X) :
    IsCocartesianEdge ((ihom K).map p) e ↔
      ∀ k : K _⦋0⦌, IsCocartesianEdge p (e ≫ evalAtVertex k X) := by
  change IsCartesianEdge (OpF.map ((ihom K).map p)) (opEdgeMap e) ↔
    ∀ k : K _⦋0⦌, IsCartesianEdge (OpF.map p) (opEdgeMap (e ≫ evalAtVertex k X))
  have hpb : IsPullback (ihomOpIso K X).hom (OpF.map ((ihom K).map p))
      ((ihom K.op).map (OpF.map p)) (ihomOpIso K S).hom :=
    IsPullback.of_horiz_isIso ⟨(ihomOpIso_naturality K p).symm⟩
  have hpbInv : IsPullback (ihomOpIso K X).inv ((ihom K.op).map (OpF.map p))
      (OpF.map ((ihom K).map p)) (ihomOpIso K S).inv :=
    IsPullback.of_horiz_isIso ⟨by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← ihomOpIso_naturality K p, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]⟩
  have hiff : IsCartesianEdge (OpF.map ((ihom K).map p)) (opEdgeMap e) ↔
      IsCartesianEdge ((ihom K.op).map (OpF.map p)) (opEdgeMap e ≫ (ihomOpIso K X).hom) := by
    constructor
    · intro he
      have h := isCartesianEdge_of_isPullback hpbInv (opEdgeMap e ≫ (ihomOpIso K X).hom)
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
      exact h he
    · exact isCartesianEdge_of_isPullback hpb (opEdgeMap e)
  rw [hiff, isCartesianEdge_ihom_map_iff hp K.op]
  constructor
  · intro h k
    have hk := h (opObjEquiv.symm k)
    rwa [Category.assoc, ihomOpIso_evalAtVertex, ← opEdgeMap_comp] at hk
  · intro h k'
    obtain ⟨k, rfl⟩ := opObjEquiv.symm.surjective k'
    rw [Category.assoc, ihomOpIso_evalAtVertex, ← opEdgeMap_comp]
    exact h k

/-- Postcomposition with `η` on `(ihom K).obj -` gives a homotopy
`((ihom K).obj C) ⊗ Δ[1] ⟶ (ihom K).obj C`. -/
def whiskerIhomUnit {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) (K : SSet.{u}) :
    AdjunctionUnitTransformation ((ihom K).map f) ((ihom K).map g) where
  h := curry ((α_ K ((ihom K).obj C) Δ[1]).inv ≫ ((ihom.ev K).app C ▷ Δ[1]) ≫ η.h)
  h₀ := by
    change SSet.ι₀ ≫ _ = 𝟙 ((ihom K).obj C)
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have h1 : (K ◁ SSet.ι₀) ≫ (α_ K ((ihom K).obj C) Δ[1]).inv = SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> simp
      · simp [SSet.comp_const]
    rw [← Category.assoc, ← Category.assoc, h1, Category.assoc, SSet.ι₀_comp_assoc,
      show SSet.ι₀ ≫ η.h = 𝟙 C from η.h₀]
    change (ihom.ev K).app C ≫ 𝟙 ((𝟭 SSet).obj C) = _
    rw [Category.comp_id]
    exact (uncurry_id_eq_ev K C).symm
  h₁ := by
    change SSet.ι₁ ≫ _ = (ihom K).map f ≫ (ihom K).map g
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have h1 : (K ◁ SSet.ι₁) ≫ (α_ K ((ihom K).obj C) Δ[1]).inv = SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> simp
      · simp [SSet.comp_const]
    rw [← Category.assoc, ← Category.assoc, h1, Category.assoc, SSet.ι₁_comp_assoc,
      show SSet.ι₁ ≫ η.h = f ≫ g from η.h₁]
    rw [← Functor.map_comp, uncurry_eq, ihom.ev_naturality]
  rel := ((Subcomplex.isInitialBot (X := (ihom K).obj C)).isInitialObj (tensorRight Δ[1])).hom_ext _ _

open CartesianIntervalCorrespondence in
private def coloredTensorIso (K : SSet.{u}) (A : Over (Δ[1] : SSet.{u})) :
    K ⊗ (colored A : SSet.{u}) ≅ (colored (Over.mk (snd K A.left ≫ A.hom)) : SSet.{u}) where
  hom := Subcomplex.lift (K ◁ (colored A).ι) (by
    rintro d _ ⟨⟨k, a⟩, rfl⟩
    exact a.property)
  inv := lift (Subcomplex.ι _ ≫ fst K A.left)
    (Subcomplex.lift (Subcomplex.ι _ ≫ snd K A.left) (by
      rintro d _ ⟨⟨⟨k, a⟩, ha⟩, rfl⟩
      exact ha))
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Subcomplex.lift_ι_assoc, whiskerLeft_fst, Category.id_comp]
    · apply (cancel_mono (colored A).ι).1
      rw [Category.assoc, Category.assoc, lift_snd_assoc, Subcomplex.lift_ι,
        Subcomplex.lift_ι_assoc, whiskerLeft_snd, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (colored (Over.mk (snd K A.left ≫ A.hom))).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerLeft_fst, lift_fst]
    · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, Subcomplex.lift_ι]

open CartesianIntervalCorrespondence in
private theorem coloredTensorIso_hom_ι (K : SSet.{u}) (A : Over (Δ[1] : SSet.{u})) :
    (coloredTensorIso K A).hom ≫ (colored (Over.mk (snd K A.left ≫ A.hom))).ι =
      K ◁ (colored A).ι :=
  Subcomplex.lift_ι (K ◁ (colored A).ι) (by rintro d _ ⟨⟨k, a⟩, rfl⟩; exact a.property)

open CartesianIntervalCorrespondence in
private abbrev constInterval (K : SSet.{u}) : (Δ[1] : SSet.{u}) ⟶ (ihom K).obj Δ[1] :=
  curry (snd K Δ[1])

open CartesianIntervalCorrespondence in
private def correspondenceIhomHomOver {C D : SSet.{u}} (K : SSet.{u}) (g : D ⟶ C) :
    Over.mk (snd K (totalOver ((ihom K).map g)).left ≫ (totalOver ((ihom K).map g)).hom) ⟶
      totalOver g := by
  let gK := (ihom K).map g
  let A : Over (Δ[1] : SSet.{u}) := totalOver gK
  let pr := probeEquiv gK A (𝟙 A)
  let AK : Over (Δ[1] : SSet.{u}) := Over.mk (snd K A.left ≫ A.hom)
  let baseK : K ⊗ A.left ⟶ C := uncurry pr.base
  let labelK : (colored AK : SSet.{u}) ⟶ D := (coloredTensorIso K A).inv ≫ uncurry pr.label
  have commK : (colored AK).ι ≫ baseK = labelK ≫ g := by
    rw [← cancel_epi (coloredTensorIso K A).hom, ← Category.assoc, coloredTensorIso_hom_ι]
    change (K ◁ (colored A).ι) ≫ uncurry pr.base =
      (coloredTensorIso K A).hom ≫ ((coloredTensorIso K A).inv ≫ uncurry pr.label) ≫ g
    rw [← Category.assoc, Iso.hom_inv_id_assoc, ← uncurry_natural_left, pr.comm,
      uncurry_natural_right]
  exact (probeEquiv g AK).symm ⟨baseK, labelK, commK⟩

open CartesianIntervalCorrespondence in
/-- The canonical map from the total space of `correspondence ((ihom K).map g)`
into `(ihom K).obj (correspondence g).total` over `constInterval K`. -/
private def correspondenceIhomHom {C D : SSet.{u}} (K : SSet.{u}) (g : D ⟶ C) :
    (correspondence ((ihom K).map g)).total ⟶
      pullback ((ihom K).map (correspondence g).projection) (constInterval K) :=
  pullback.lift (curry (correspondenceIhomHomOver K g).left)
    (correspondence ((ihom K).map g)).projection (by
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_curry, uncurry_natural_left, uncurry_curry,
        whiskerLeft_snd]
      exact Over.w (correspondenceIhomHomOver K g))

open CartesianIntervalCorrespondence in
private def correspondenceIhomInvOver {C D : SSet.{u}} (K : SSet.{u}) (g : D ⟶ C) :
    Over.mk (pullback.snd ((ihom K).map (correspondence g).projection) (constInterval K)) ⟶
      totalOver ((ihom K).map g) := by
  let gK := (ihom K).map g
  let P := pullback ((ihom K).map (correspondence g).projection) (constInterval K)
  let pP : P ⟶ Δ[1] := pullback.snd _ _
  let A : Over (Δ[1] : SSet.{u}) := Over.mk pP
  let AK : Over (Δ[1] : SSet.{u}) := Over.mk (snd K P ≫ pP)
  have hOver : uncurry (pullback.fst _ _ : P ⟶ (ihom K).obj (correspondence g).total) ≫
      (correspondence g).projection = snd K P ≫ pP := by
    have h := congrArg uncurry (pullback.condition (f := (ihom K).map (correspondence g).projection)
      (g := constInterval K))
    rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry, whiskerLeft_snd] at h
    exact h
  let q : AK ⟶ totalOver g := Over.homMk (uncurry (pullback.fst _ _)) hOver
  let pr := probeEquiv g AK q
  let baseP : P ⟶ (ihom K).obj C := curry pr.base
  let labelP : (colored A : SSet.{u}) ⟶ (ihom K).obj D :=
    curry ((coloredTensorIso K A).hom ≫ pr.label)
  have commP : (colored A).ι ≫ baseP = labelP ≫ gK := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_natural_right, uncurry_curry,
      ← coloredTensorIso_hom_ι, Category.assoc]
    change (coloredTensorIso K A).hom ≫ (colored AK).ι ≫ pr.base =
      ((coloredTensorIso K A).hom ≫ pr.label) ≫ g
    rw [pr.comm, Category.assoc]
  exact (probeEquiv gK A).symm ⟨baseP, labelP, commP⟩

open CartesianIntervalCorrespondence in
/-- The inverse map from the pullback of `(ihom K).map (correspondence g).projection`
along `constInterval K` to `(correspondence ((ihom K).map g)).total`. -/
private def correspondenceIhomInv {C D : SSet.{u}} (K : SSet.{u}) (g : D ⟶ C) :
    pullback ((ihom K).map (correspondence g).projection) (constInterval K) ⟶
      (correspondence ((ihom K).map g)).total :=
  (correspondenceIhomInvOver K g).left

open CartesianIntervalCorrespondence in
private theorem correspondenceIhom_hom_inv {C D : SSet.{u}} (K : SSet.{u}) (g : D ⟶ C) :
    correspondenceIhomHom K g ≫ correspondenceIhomInv K g = 𝟙 _ := by
  let gK := (ihom K).map g
  let A : Over (Δ[1] : SSet.{u}) := totalOver gK
  let fHom : A ⟶ Over.mk (pullback.snd ((ihom K).map (correspondence g).projection) (constInterval K)) :=
    Over.homMk (correspondenceIhomHom K g) (pullback.lift_snd _ _ _)
  let fComp : A ⟶ A := fHom ≫ correspondenceIhomInvOver K g
  suffices h : fComp = 𝟙 A from congrArg Over.Hom.left h
  let AK := Over.mk (snd K A.left ≫ A.hom)
  let PK := Over.mk (snd K _ ≫ pullback.snd ((ihom K).map (correspondence g).projection) (constInterval K))
  let kHom : AK ⟶ PK := Over.homMk (K ◁ fHom.left) (by
    change (K ◁ fHom.left) ≫ snd K _ ≫ pullback.snd _ _ = snd K A.left ≫ A.hom
    rw [whiskerLeft_snd_assoc]
    exact congrArg (snd K A.left ≫ ·) (pullback.lift_snd _ _ _))
  have hOverQ : uncurry (pullback.fst ((ihom K).map (correspondence g).projection) (constInterval K)) ≫
      (correspondence g).projection = snd K _ ≫ pullback.snd _ _ := by
    have h := congrArg uncurry (pullback.condition (f := (ihom K).map (correspondence g).projection)
      (g := constInterval K))
    rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry, whiskerLeft_snd] at h
    exact h
  let q : PK ⟶ totalOver g := Over.homMk (uncurry (pullback.fst _ _)) hOverQ
  have hkq : kHom ≫ q = correspondenceIhomHomOver K g := by
    apply Over.OverMorphism.ext
    change (K ◁ correspondenceIhomHom K g) ≫ uncurry (pullback.fst _ _) = _
    rw [← uncurry_natural_left, correspondenceIhomHom, pullback.lift_fst, uncurry_curry]
  apply probeEquiv_ext gK
  · rw [probeEquiv_precomp_base gK fHom (correspondenceIhomInvOver K g)]
    dsimp only [correspondenceIhomInvOver]
    rw [Equiv.apply_symm_apply]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have hpre : kHom.left ≫ (probeEquiv g PK q).base = (probeEquiv g AK (kHom ≫ q)).base :=
      (probeEquiv_precomp_base g kHom q).symm
    change kHom.left ≫ (probeEquiv g PK q).base = _
    rw [hpre, hkq]
    dsimp only [correspondenceIhomHomOver]
    rw [Equiv.apply_symm_apply]
  · rw [probeEquiv_precomp_label gK fHom (correspondenceIhomInvOver K g)]
    dsimp only [correspondenceIhomInvOver]
    rw [Equiv.apply_symm_apply]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have hcol : (K ◁ coloredMap fHom) ≫ (coloredTensorIso K _).hom =
        (coloredTensorIso K A).hom ≫ coloredMap kHom := by
      apply (cancel_mono (colored PK).ι).1
      rw [Category.assoc, Category.assoc]
      let POver := Over.mk (pullback.snd ((ihom K).map (correspondence g).projection) (constInterval K))
      change (K ◁ coloredMap fHom) ≫ (coloredTensorIso K POver).hom ≫
          (colored (Over.mk (snd K POver.left ≫ POver.hom))).ι =
        (coloredTensorIso K A).hom ≫ coloredMap kHom ≫ (colored PK).ι
      rw [coloredTensorIso_hom_ι, coloredMap_ι, ← Category.assoc, coloredTensorIso_hom_ι,
        ← MonoidalCategory.whiskerLeft_comp, coloredMap_ι, MonoidalCategory.whiskerLeft_comp]
      rfl
    rw [← Category.assoc, hcol, Category.assoc]
    have hpre : coloredMap kHom ≫ (probeEquiv g PK q).label = (probeEquiv g AK (kHom ≫ q)).label :=
      (probeEquiv_precomp_label g kHom q).symm
    change (coloredTensorIso K A).hom ≫ coloredMap kHom ≫ (probeEquiv g PK q).label = _
    rw [hpre, hkq]
    dsimp only [correspondenceIhomHomOver]
    rw [Equiv.apply_symm_apply, Iso.hom_inv_id_assoc]

open CartesianIntervalCorrespondence in
private theorem correspondenceIhom_inv_hom {C D : SSet.{u}} (K : SSet.{u}) (g : D ⟶ C) :
    correspondenceIhomInv K g ≫ correspondenceIhomHom K g = 𝟙 _ := by
  let gK := (ihom K).map g
  let P := pullback ((ihom K).map (correspondence g).projection) (constInterval K)
  let pP : P ⟶ Δ[1] := pullback.snd _ _
  let A : Over (Δ[1] : SSet.{u}) := Over.mk pP
  let AK : Over (Δ[1] : SSet.{u}) := Over.mk (snd K P ≫ pP)
  apply pullback.hom_ext
  · rw [Category.id_comp, Category.assoc, correspondenceIhomHom, pullback.lift_fst]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have hOverQ : uncurry (pullback.fst ((ihom K).map (correspondence g).projection) (constInterval K)) ≫
        (correspondence g).projection = snd K P ≫ pP := by
      have h := congrArg uncurry (pullback.condition (f := (ihom K).map (correspondence g).projection)
        (g := constInterval K))
      rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry, whiskerLeft_snd] at h
      exact h
    let kInv : AK ⟶ Over.mk (snd K (totalOver gK).left ≫ (totalOver gK).hom) :=
      Over.homMk (K ◁ correspondenceIhomInv K g) (by
        change (K ◁ correspondenceIhomInv K g) ≫ snd K _ ≫ (totalOver gK).hom = snd K P ≫ pP
        rw [whiskerLeft_snd_assoc]
        exact congrArg (snd K P ≫ ·) (Over.w (correspondenceIhomInvOver K g)))
    let q : AK ⟶ totalOver g := Over.homMk (uncurry (pullback.fst _ _)) hOverQ
    suffices h : kInv ≫ correspondenceIhomHomOver K g = q from congrArg Over.Hom.left h
    apply probeEquiv_ext g
    · rw [probeEquiv_precomp_base g kInv (correspondenceIhomHomOver K g)]
      dsimp only [correspondenceIhomHomOver]
      rw [Equiv.apply_symm_apply]
      change (K ◁ (correspondenceIhomInvOver K g).left) ≫ uncurry (probeEquiv gK (totalOver gK) (𝟙 _)).base = _
      rw [← uncurry_natural_left]
      have hb := probeEquiv_precomp_base gK (correspondenceIhomInvOver K g) (𝟙 (totalOver gK))
      rw [Category.comp_id] at hb
      rw [← hb]
      dsimp only [correspondenceIhomInvOver]
      rw [Equiv.apply_symm_apply, uncurry_curry]
    · rw [probeEquiv_precomp_label g kInv (correspondenceIhomHomOver K g)]
      dsimp only [correspondenceIhomHomOver]
      rw [Equiv.apply_symm_apply]
      have hcol : coloredMap kInv ≫ (coloredTensorIso K (totalOver gK)).inv =
          (coloredTensorIso K A).inv ≫ (K ◁ coloredMap (correspondenceIhomInvOver K g)) := by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        apply (cancel_mono (colored _).ι).1
        rw [Category.assoc, Category.assoc, coloredTensorIso_hom_ι, coloredMap_ι,
          ← Category.assoc]
        change ((coloredTensorIso K A).hom ≫ (colored (Over.mk (snd K A.left ≫ A.hom))).ι) ≫
            kInv.left = _
        rw [coloredTensorIso_hom_ι, ← MonoidalCategory.whiskerLeft_comp,
          coloredMap_ι, MonoidalCategory.whiskerLeft_comp]
        rfl
      rw [← Category.assoc, hcol, Category.assoc, ← uncurry_natural_left]
      have hl := probeEquiv_precomp_label gK (correspondenceIhomInvOver K g) (𝟙 (totalOver gK))
      rw [Category.comp_id] at hl
      rw [← hl]
      dsimp only [correspondenceIhomInvOver]
      rw [Equiv.apply_symm_apply, uncurry_curry, Iso.inv_hom_id_assoc]
  · rw [Category.id_comp, Category.assoc, correspondenceIhomHom, pullback.lift_snd]
    exact Over.w (correspondenceIhomInvOver K g)

open CartesianIntervalCorrespondence in
private def correspondenceIhomIso {C D : SSet.{u}} (K : SSet.{u}) (g : D ⟶ C) :
    (correspondence ((ihom K).map g)).total ≅
      pullback ((ihom K).map (correspondence g).projection) (constInterval K) where
  hom := correspondenceIhomHom K g
  inv := correspondenceIhomInv K g
  hom_inv_id := correspondenceIhom_hom_inv K g
  inv_hom_id := correspondenceIhom_inv_hom K g

open CartesianIntervalCorrespondence in
private theorem correspondenceIhomIso_over {C D : SSet.{u}} (K : SSet.{u}) (g : D ⟶ C) :
    (correspondenceIhomIso K g).hom ≫ pullback.snd _ _ =
      (correspondence ((ihom K).map g)).projection :=
  pullback.lift_snd _ _ _

open CartesianIntervalCorrespondence in
/-- Postcomposing a map into `(correspondence g).total` along `(ihom K)` lands in
`(correspondence ((ihom K).map g)).total` via `correspondenceIhomIso`. -/
private def liftOverIhom {C D X : SSet.{u}} (K : SSet.{u}) (g : D ⟶ C)
    (b : X ⟶ Δ[1]) (m : K ⊗ X ⟶ (correspondence g).total)
    (hm : m ≫ (correspondence g).projection = snd K X ≫ b) :
    X ⟶ (correspondence ((ihom K).map g)).total :=
  pullback.lift (curry m) b (by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry, uncurry_natural_left, uncurry_curry,
      whiskerLeft_snd, hm]) ≫ (correspondenceIhomIso K g).inv

open CartesianIntervalCorrespondence in
private theorem liftOverIhom_projection {C D X : SSet.{u}} (K : SSet.{u}) (g : D ⟶ C)
    (b : X ⟶ Δ[1]) (m : K ⊗ X ⟶ (correspondence g).total)
    (hm : m ≫ (correspondence g).projection = snd K X ≫ b) :
    liftOverIhom K g b m hm ≫ (correspondence ((ihom K).map g)).projection = b := by
  unfold liftOverIhom
  rw [← correspondenceIhomIso_over K g, ← Category.assoc, Category.assoc _ (correspondenceIhomIso K g).inv,
    Iso.inv_hom_id, Category.comp_id, pullback.lift_snd]

open CartesianIntervalCorrespondence in
private theorem liftOverIhom_fst {C D X : SSet.{u}} (K : SSet.{u}) (g : D ⟶ C)
    (b : X ⟶ Δ[1]) (m : K ⊗ X ⟶ (correspondence g).total)
    (hm : m ≫ (correspondence g).projection = snd K X ≫ b) :
    liftOverIhom K g b m hm ≫ (correspondenceIhomIso K g).hom ≫ pullback.fst _ _ = curry m := by
  unfold liftOverIhom
  rw [Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]

open CartesianIntervalCorrespondence in
private theorem precomp_liftOverIhom {C D X Y : SSet.{u}} (K : SSet.{u}) (g : D ⟶ C)
    (u : Y ⟶ X) (b : X ⟶ Δ[1]) (m : K ⊗ X ⟶ (correspondence g).total)
    (hm : m ≫ (correspondence g).projection = snd K X ≫ b) :
    u ≫ liftOverIhom K g b m hm =
      liftOverIhom K g (u ≫ b) ((K ◁ u) ≫ m) (by rw [Category.assoc, hm, whiskerLeft_snd_assoc]) := by
  apply (cancel_mono (correspondenceIhomIso K g).hom).1
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, Category.assoc, liftOverIhom_fst, liftOverIhom_fst,
      ← curry_natural_left]
  · rw [Category.assoc, Category.assoc, Category.assoc, correspondenceIhomIso_over,
      liftOverIhom_projection, liftOverIhom_projection]

open CartesianIntervalCorrespondence in
private theorem sourceInclusion_ihom {C D : SSet.{u}} (K : SSet.{u}) (g : D ⟶ C) :
    (correspondence ((ihom K).map g)).sourceInclusion =
      liftOverIhom K g (SSet.const (stdSimplex.obj₀Equiv.symm 0))
        ((ihom.ev K).app C ≫ (correspondence g).sourceInclusion) (by
          rw [Category.assoc]
          have hs : (correspondence g).sourceInclusion ≫ (correspondence g).projection =
              SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
            change (sourceOver g).left ≫ (totalOver g).hom = (constantProbe C 0).hom
            exact Over.w (sourceOver g)
          rw [hs, SSet.comp_const, SSet.comp_const]) := by
  apply (cancel_mono (correspondenceIhomIso K g).hom).1
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, Category.assoc, liftOverIhom_fst]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    let gK := (ihom K).map g
    let A := Over.mk (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :
      (ihom K).obj C ⟶ Δ[1])
    let AK := Over.mk (snd K ((ihom K).obj C) ≫ A.hom)
    let kSrc : AK ⟶ Over.mk (snd K (totalOver gK).left ≫ (totalOver gK).hom) :=
      Over.homMk (K ◁ (correspondence gK).sourceInclusion) (by
        change (K ◁ (sourceOver gK).left) ≫ snd K _ ≫ (totalOver gK).hom = _
        rw [whiskerLeft_snd_assoc]
        exact congrArg (snd K _ ≫ ·) (Over.w (sourceOver gK)))
    let kEv : AK ⟶ constantProbe C 0 :=
      Over.homMk ((ihom.ev K).app C) (by simp [A, AK, constantProbe, color, SSet.comp_const])
    have hL : uncurry ((correspondence gK).sourceInclusion ≫
        (correspondenceIhomIso K g).hom ≫ pullback.fst _ _) =
        (kSrc ≫ correspondenceIhomHomOver K g).left := by
      change (K ◁ (correspondence gK).sourceInclusion) ≫
        uncurry ((correspondenceIhomIso K g).hom ≫ pullback.fst _ _) = _
      dsimp only [correspondenceIhomIso, correspondenceIhomHom]
      rw [pullback.lift_fst, uncurry_curry]
      rfl
    change uncurry ((correspondence gK).sourceInclusion ≫
      (correspondenceIhomIso K g).hom ≫ pullback.fst _ _) = _
    rw [hL]
    suffices h : kSrc ≫ correspondenceIhomHomOver K g = kEv ≫ sourceOver g from
      congrArg Over.Hom.left h
    apply probeEquiv_ext g
    · rw [probeEquiv_precomp_base g kSrc (correspondenceIhomHomOver K g),
        probeEquiv_precomp_base g kEv (sourceOver g), probeEquiv_sourceOver]
      dsimp only [correspondenceIhomHomOver]
      rw [Equiv.apply_symm_apply]
      change (K ◁ (sourceOver gK).left) ≫
        uncurry (probeEquiv gK (totalOver gK) (𝟙 (totalOver gK))).base = (ihom.ev K).app C ≫ 𝟙 C
      rw [show (ihom.ev K).app C ≫ 𝟙 C = (ihom.ev K).app C from Category.comp_id _,
        ← uncurry_natural_left]
      have hs := probeEquiv_precomp_base gK (sourceOver gK) (𝟙 (totalOver gK))
      rw [Category.comp_id, probeEquiv_sourceOver] at hs
      change uncurry ((sourceOver gK).left ≫ (probeEquiv gK (totalOver gK) (𝟙 (totalOver gK))).base) =
        (ihom.ev K).app C
      rw [← hs]
      exact uncurry_id_eq_ev K C
    · have hcol : colored AK = ⊥ := by
        rw [show AK = constantProbe (K ⊗ (ihom K).obj C) 0 from by
          dsimp only [AK, A, constantProbe, color]; congr 1]
        exact colored_zero _
      exact (hcol.symm ▸ Subcomplex.isInitialBot).hom_ext _ _
  · rw [Category.assoc, Category.assoc, Category.assoc, correspondenceIhomIso_over,
      liftOverIhom_projection]
    change (sourceOver ((ihom K).map g)).left ≫ (totalOver ((ihom K).map g)).hom =
      (constantProbe ((ihom K).obj C) 0).hom
    exact Over.w (sourceOver ((ihom K).map g))

open CartesianIntervalCorrespondence in
private theorem targetInclusion_ihom {C D : SSet.{u}} (K : SSet.{u}) (g : D ⟶ C) :
    (correspondence ((ihom K).map g)).targetInclusion =
      liftOverIhom K g (SSet.const (stdSimplex.obj₀Equiv.symm 1))
        ((ihom.ev K).app D ≫ (correspondence g).targetInclusion) (by
          rw [Category.assoc]
          have ht : (correspondence g).targetInclusion ≫ (correspondence g).projection =
              SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
            change (targetOver g).left ≫ (totalOver g).hom = (constantProbe D 1).hom
            exact Over.w (targetOver g)
          rw [ht, SSet.comp_const, SSet.comp_const]) := by
  apply (cancel_mono (correspondenceIhomIso K g).hom).1
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, Category.assoc, liftOverIhom_fst]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    let gK := (ihom K).map g
    let A := Over.mk (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :
      (ihom K).obj D ⟶ Δ[1])
    let AK := Over.mk (snd K ((ihom K).obj D) ≫ A.hom)
    let kTgt : AK ⟶ Over.mk (snd K (totalOver gK).left ≫ (totalOver gK).hom) :=
      Over.homMk (K ◁ (correspondence gK).targetInclusion) (by
        change (K ◁ (targetOver gK).left) ≫ snd K _ ≫ (totalOver gK).hom = _
        rw [whiskerLeft_snd_assoc]
        exact congrArg (snd K _ ≫ ·) (Over.w (targetOver gK)))
    let kEv : AK ⟶ constantProbe D 1 :=
      Over.homMk ((ihom.ev K).app D) (by simp [A, AK, constantProbe, color, SSet.comp_const])
    have hL : uncurry ((correspondence gK).targetInclusion ≫
        (correspondenceIhomIso K g).hom ≫ pullback.fst _ _) =
        (kTgt ≫ correspondenceIhomHomOver K g).left := by
      change (K ◁ (correspondence gK).targetInclusion) ≫
        uncurry ((correspondenceIhomIso K g).hom ≫ pullback.fst _ _) = _
      dsimp only [correspondenceIhomIso, correspondenceIhomHom]
      rw [pullback.lift_fst, uncurry_curry]
      rfl
    change uncurry ((correspondence gK).targetInclusion ≫
      (correspondenceIhomIso K g).hom ≫ pullback.fst _ _) = _
    rw [hL]
    suffices h : kTgt ≫ correspondenceIhomHomOver K g = kEv ≫ targetOver g from
      congrArg Over.Hom.left h
    apply probeEquiv_ext g
    · rw [probeEquiv_precomp_base g kTgt (correspondenceIhomHomOver K g),
        probeEquiv_precomp_base g kEv (targetOver g), probeEquiv_targetOver]
      dsimp only [correspondenceIhomHomOver]
      rw [Equiv.apply_symm_apply]
      change (K ◁ (targetOver gK).left) ≫
        uncurry (probeEquiv gK (totalOver gK) (𝟙 (totalOver gK))).base = (ihom.ev K).app D ≫ 𝟙 D ≫ g
      rw [show (ihom.ev K).app D ≫ 𝟙 D ≫ g = (ihom.ev K).app D ≫ g from by
          rw [← Category.assoc]; change ((ihom.ev K).app D ≫ 𝟙 ((𝟭 SSet).obj D)) ≫ g = _; rw [Category.comp_id],
        ← uncurry_natural_left]
      have ht := probeEquiv_precomp_base gK (targetOver gK) (𝟙 (totalOver gK))
      rw [Category.comp_id, probeEquiv_targetOver] at ht
      change uncurry ((targetOver gK).left ≫ (probeEquiv gK (totalOver gK) (𝟙 (totalOver gK))).base) =
        (ihom.ev K).app D ≫ g
      rw [← ht]
      change uncurry (𝟙 ((ihom K).obj D) ≫ gK) = _
      rw [Category.id_comp, uncurry_eq, ihom.ev_naturality]
    · rw [probeEquiv_precomp_label g kTgt (correspondenceIhomHomOver K g),
        probeEquiv_precomp_label g kEv (targetOver g), probeEquiv_targetOver]
      dsimp only [correspondenceIhomHomOver]
      rw [Equiv.apply_symm_apply]
      rw [← cancel_epi (coloredTensorIso K A).hom, ← Category.assoc]
      have hcol : ((coloredTensorIso K A).hom ≫ coloredMap kTgt) ≫
          (coloredTensorIso K (totalOver gK)).inv = K ◁ coloredMap (targetOver gK) := by
        rw [Iso.comp_inv_eq]
        apply (cancel_mono (colored _).ι).1
        rw [Category.assoc, Category.assoc, coloredMap_ι, ← Category.assoc,
          coloredTensorIso_hom_ι, coloredTensorIso_hom_ι, ← MonoidalCategory.whiskerLeft_comp,
          coloredMap_ι, MonoidalCategory.whiskerLeft_comp]
        rfl
      change ((coloredTensorIso K A).hom ≫ coloredMap kTgt) ≫
          (coloredTensorIso K (totalOver gK)).inv ≫
          uncurry (probeEquiv gK (totalOver gK) (𝟙 (totalOver gK))).label = _
      rw [← Category.assoc _ (coloredTensorIso K (totalOver gK)).inv, hcol, ← uncurry_natural_left]
      have ht := probeEquiv_precomp_label gK (targetOver gK) (𝟙 (totalOver gK))
      rw [Category.comp_id, probeEquiv_targetOver] at ht
      change uncurry (coloredMap (targetOver gK) ≫ (probeEquiv gK (totalOver gK) (𝟙 _)).label) = _
      rw [← ht]
      change uncurry ((colored A).ι ≫ 𝟙 _) = _
      rw [Category.comp_id, uncurry_eq, ← coloredTensorIso_hom_ι, Category.assoc]
      change _ = (coloredTensorIso K A).hom ≫ coloredMap kEv ≫ (colored (constantProbe D 1)).ι ≫ 𝟙 D
      rw [show (colored (constantProbe D 1)).ι ≫ 𝟙 D = (colored (constantProbe D 1)).ι from
          Category.comp_id _, coloredMap_ι]
      rfl
  · rw [Category.assoc, Category.assoc, Category.assoc, correspondenceIhomIso_over,
      liftOverIhom_projection]
    change (targetOver ((ihom K).map g)).left ≫ (totalOver ((ihom K).map g)).hom =
      (constantProbe ((ihom K).obj D) 1).hom
    exact Over.w (targetOver ((ihom K).map g))

open CartesianIntervalCorrespondence in
private theorem associatedRightCylinder_ihom {C D : SSet.{u}} (K : SSet.{u}) (g : D ⟶ C) :
    (associatedRightCylinder ((ihom K).map g)).hom =
      liftOverIhom K g (snd ((ihom K).obj D) Δ[1])
        ((α_ K ((ihom K).obj D) Δ[1]).inv ≫ ((ihom.ev K).app D ▷ Δ[1]) ≫
          (associatedRightCylinder g).hom) (by
            rw [Category.assoc, Category.assoc, (associatedRightCylinder g).over]
            have hw : ((ihom.ev K).app D ▷ Δ[1]) ≫ snd D Δ[1] = snd (K ⊗ (ihom K).obj D) Δ[1] :=
              CartesianMonoidalCategory.whiskerRight_snd _ _
            rw [hw]
            simp) := by
  apply (cancel_mono (correspondenceIhomIso K g).hom).1
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, liftOverIhom_fst]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    let gK := (ihom K).map g
    let A := prism ((ihom K).obj D)
    let AK := Over.mk (snd K (((ihom K).obj D) ⊗ Δ[1]) ≫ A.hom)
    let kCyl : AK ⟶ Over.mk (snd K (totalOver gK).left ≫ (totalOver gK).hom) :=
      Over.homMk (K ◁ (associatedRightCylinder gK).hom) (by
        change (K ◁ (associatedRightCylinder gK).hom) ≫ snd K _ ≫ (totalOver gK).hom = _
        rw [whiskerLeft_snd_assoc]
        exact congrArg (snd K _ ≫ ·) (associatedRightCylinder gK).over)
    let kEv : AK ⟶ prism D :=
      Over.homMk ((α_ K ((ihom K).obj D) Δ[1]).inv ≫ ((ihom.ev K).app D ▷ Δ[1])) (by
        change (α_ K ((ihom K).obj D) Δ[1]).inv ≫ ((ihom.ev K).app D ▷ Δ[1]) ≫ snd D Δ[1] = _
        have hw : ((ihom.ev K).app D ▷ Δ[1]) ≫ snd D Δ[1] = snd (K ⊗ (ihom K).obj D) Δ[1] :=
          CartesianMonoidalCategory.whiskerRight_snd _ _
        rw [hw]; simp [A, AK])
    have hL : uncurry ((associatedRightCylinder gK).hom ≫
        (correspondenceIhomIso K g).hom ≫ pullback.fst _ _) =
        (kCyl ≫ correspondenceIhomHomOver K g).left := by
      change (K ◁ (associatedRightCylinder gK).hom) ≫
        uncurry ((correspondenceIhomIso K g).hom ≫ pullback.fst _ _) = _
      dsimp only [correspondenceIhomIso, correspondenceIhomHom]
      rw [pullback.lift_fst, uncurry_curry]
      rfl
    change uncurry ((associatedRightCylinder gK).hom ≫
      (correspondenceIhomIso K g).hom ≫ pullback.fst _ _) = _
    rw [hL]
    suffices h : kCyl ≫ correspondenceIhomHomOver K g = kEv ≫ cylinderOver g from
      congrArg Over.Hom.left h
    apply probeEquiv_ext g
    · rw [probeEquiv_precomp_base g kCyl (correspondenceIhomHomOver K g),
        probeEquiv_precomp_base g kEv (cylinderOver g), cylinderOver_base]
      dsimp only [correspondenceIhomHomOver]
      rw [Equiv.apply_symm_apply]
      change (K ◁ (associatedRightCylinder gK).hom) ≫
        uncurry ((probeEquiv gK (totalOver gK) (𝟙 (totalOver gK))).base) = _
      rw [← uncurry_natural_left]
      have hc := probeEquiv_precomp_base gK (cylinderOver gK) (𝟙 (totalOver gK))
      rw [Category.comp_id, cylinderOver_base] at hc
      change uncurry ((cylinderOver gK).left ≫ (probeEquiv gK (totalOver gK) (𝟙 _)).base) = _
      rw [← hc, uncurry_natural_right, uncurry_eq]
      change (K ◁ fst ((ihom K).obj D) Δ[1]) ≫ (ihom.ev K).app D ≫ g =
        (α_ K ((ihom K).obj D) Δ[1]).inv ≫ ((ihom.ev K).app D ▷ Δ[1]) ≫ fst D Δ[1] ≫ g
      have hw : ((ihom.ev K).app D ▷ Δ[1]) ≫ fst D Δ[1] =
          fst (K ⊗ (ihom K).obj D) Δ[1] ≫ (ihom.ev K).app D :=
        CartesianMonoidalCategory.whiskerRight_fst _ _
      rw [← Category.assoc _ (fst D Δ[1]), hw, ← Category.assoc _ ((ihom.ev K).app D),
        ← Category.assoc _ _ g]
      apply congrArg (· ≫ g)
      rw [← Category.assoc]
      apply congrArg (· ≫ (ihom.ev K).app D)
      apply CartesianMonoidalCategory.hom_ext <;> simp
    · rw [probeEquiv_precomp_label g kCyl (correspondenceIhomHomOver K g),
        probeEquiv_precomp_label g kEv (cylinderOver g), cylinderOver_label]
      dsimp only [correspondenceIhomHomOver]
      rw [Equiv.apply_symm_apply]
      rw [← cancel_epi (coloredTensorIso K A).hom, ← Category.assoc]
      have hcol : ((coloredTensorIso K A).hom ≫ coloredMap kCyl) ≫
          (coloredTensorIso K (totalOver gK)).inv = K ◁ coloredMap (cylinderOver gK) := by
        rw [Iso.comp_inv_eq]
        apply (cancel_mono (colored _).ι).1
        rw [Category.assoc, Category.assoc, coloredMap_ι, ← Category.assoc,
          coloredTensorIso_hom_ι, coloredTensorIso_hom_ι, ← MonoidalCategory.whiskerLeft_comp,
          coloredMap_ι, MonoidalCategory.whiskerLeft_comp]
        rfl
      change ((coloredTensorIso K A).hom ≫ coloredMap kCyl) ≫
          (coloredTensorIso K (totalOver gK)).inv ≫
          uncurry (probeEquiv gK (totalOver gK) (𝟙 (totalOver gK))).label = _
      rw [← Category.assoc _ (coloredTensorIso K (totalOver gK)).inv, hcol, ← uncurry_natural_left]
      have hc := probeEquiv_precomp_label gK (cylinderOver gK) (𝟙 (totalOver gK))
      rw [Category.comp_id, cylinderOver_label] at hc
      change uncurry (coloredMap (cylinderOver gK) ≫ (probeEquiv gK (totalOver gK) (𝟙 _)).label) = _
      rw [← hc, uncurry_natural_left, uncurry_eq, ← coloredTensorIso_hom_ι, Category.assoc]
      change (coloredTensorIso K A).hom ≫ (colored AK).ι ≫ (K ◁ fst ((ihom K).obj D) Δ[1]) ≫
          (ihom.ev K).app D =
        (coloredTensorIso K A).hom ≫ coloredMap kEv ≫ (colored (prism D)).ι ≫ fst D Δ[1]
      rw [coloredMap_ι_assoc]
      congr 2
  · rw [Category.assoc, Category.assoc, correspondenceIhomIso_over, liftOverIhom_projection]
    exact (associatedRightCylinder ((ihom K).map g)).over

private theorem evalAtVertex_intervalEdge_ihom {C : SSet.{u}} (K : SSet.{u})
    (α : ((ihom K).obj C) _⦋0⦌) (k : K _⦋0⦌) :
    lift (SSet.const k) (𝟙 Δ[1]) ≫
      (K ◁ IntervalCorrespondence.intervalEdge α) ≫
      (α_ K ((ihom K).obj C) Δ[1]).inv ≫ ((ihom.ev K).app C ▷ Δ[1]) =
      IntervalCorrespondence.intervalEdge ((functorSimplicialSetVertexEquiv K C α).app (op ⦋0⦌) k) := by
  let αf : K ⟶ C := functorSimplicialSetVertexEquiv K C α
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, Category.assoc]
    change lift (SSet.const k) (𝟙 Δ[1]) ≫ (K ◁ IntervalCorrespondence.intervalEdge α) ≫
      (α_ K ((ihom K).obj C) Δ[1]).inv ≫ ((ihom.ev K).app C ▷ Δ[1]) ≫ fst C Δ[1] = _
    have hw : ((ihom.ev K).app C ▷ Δ[1]) ≫ fst C Δ[1] =
        fst (K ⊗ (ihom K).obj C) Δ[1] ≫ (ihom.ev K).app C :=
      CartesianMonoidalCategory.whiskerRight_fst _ _
    rw [hw]
    have hcomp : lift (SSet.const k) (𝟙 Δ[1]) ≫
        (K ◁ IntervalCorrespondence.intervalEdge α) ≫
        (α_ K ((ihom K).obj C) Δ[1]).inv ≫ fst (K ⊗ (ihom K).obj C) Δ[1] =
        lift (SSet.const k) (SSet.const α) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalEdge]
      · simp [IntervalCorrespondence.intervalEdge]
    rw [← Category.assoc _ _ ((ihom.ev K).app C), ← Category.assoc _ _ ((ihom.ev K).app C),
      ← Category.assoc _ _ ((ihom.ev K).app C), hcomp]
    have hα : lift (SSet.const (X := (Δ[1] : SSet.{u})) k)
          (SSet.const (X := (Δ[1] : SSet.{u})) α) ≫ (ihom.ev K).app C =
        SSet.const (X := (Δ[1] : SSet.{u})) (αf.app (op ⦋0⦌) k) := by
      have h1 : lift (SSet.const k) (SSet.const α) =
          (SSet.const k : Δ[1] ⟶ K) ≫ lift (𝟙 K) (SSet.const α) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
      rw [h1, Category.assoc]
      have h2 : lift (𝟙 K) (SSet.const α) ≫ (ihom.ev K).app C = αf := by
        have h3 : lift (𝟙 K) (SSet.const α) =
            lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ (K ◁ SSet.yonedaEquiv.symm α) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · simp [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
        rw [h3, Category.assoc, ← uncurry_eq]
        have h4 := uncurry_vertex_symm (C := K) (D := C) αf
        rw [Equiv.symm_apply_apply] at h4
        rw [h4, lift_fst_assoc, Category.id_comp]
      rw [h2, SSet.const_comp]
      rfl
    exact hα.trans (lift_fst _ _).symm
  · rw [Category.assoc, Category.assoc, Category.assoc]
    have hw : ((ihom.ev K).app C ▷ Δ[1]) ≫ snd C Δ[1] = snd (K ⊗ (ihom K).obj C) Δ[1] :=
      CartesianMonoidalCategory.whiskerRight_snd _ _
    change lift (SSet.const k) (𝟙 Δ[1]) ≫ (K ◁ IntervalCorrespondence.intervalEdge α) ≫
      (α_ K ((ihom K).obj C) Δ[1]).inv ≫ ((ihom.ev K).app C ▷ Δ[1]) ≫ snd C Δ[1] = _
    rw [hw]
    simp [IntervalCorrespondence.intervalEdge]

/-- Whiskering a universal adjunction unit transformation along `(ihom K)`
yields a universal adjunction unit transformation on functor quasicategories. -/
theorem whiskerIhomUnit_isUnit {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit) (K : SSet.{u}) :
    (whiskerIhomUnit η K).IsUnit := by
  open CartesianIntervalCorrespondence in
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  let : ((ihom K).obj D).Quasicategory := functorSimplicialSet_quasicategory K D
  let : InnerFibration (correspondence g).projection :=
    (isCartesianFibration_correspondence g).innerFibration
  obtain ⟨F, T, h₀, h₁, hOverT, h₂⟩ := exists_adjunctionCylinderTriangle_of_unitTransformation
    (correspondence g) (isCartesianFibration_correspondence g) f g η (associatedRightCylinder g)
  have hFCocart : ∀ x : C _⦋0⦌,
      IsCocartesianEdge (correspondence g).projection (IntervalCorrespondence.intervalEdge x ≫ F.hom) :=
    (isUnit_iff_cylinderComponent_isCocartesian η F T h₂ h₀ h₁).1 hη
  have hCocartP : IsCocartesianFibration (correspondence g).projection :=
    IntervalCorrespondence.isCocartesianFibration_of_associatedLeft (correspondence g) ⟨F, hFCocart⟩
  let gK := (ihom K).map g
  let fK := (ihom K).map f
  let F_K_hom : ((ihom K).obj C) ⊗ Δ[1] ⟶ (correspondence gK).total :=
    liftOverIhom K g (snd _ Δ[1])
      ((α_ K ((ihom K).obj C) Δ[1]).inv ≫ ((ihom.ev K).app C ▷ Δ[1]) ≫ F.hom) (by
        rw [Category.assoc, Category.assoc, F.over]
        have hw : ((ihom.ev K).app C ▷ Δ[1]) ≫ snd C Δ[1] = snd (K ⊗ (ihom K).obj C) Δ[1] :=
          CartesianMonoidalCategory.whiskerRight_snd _ _
        rw [hw]
        simp)
  let F_K : (correspondence gK).Cylinder (correspondence gK).sourceInclusion
      (fK ≫ (correspondence gK).targetInclusion) :=
    { hom := F_K_hom
      over := liftOverIhom_projection _ _ _ _ _
      atSource := by
        rw [precomp_liftOverIhom, sourceInclusion_ihom]
        have hb : IntervalCorrespondence.intervalFace ((ihom K).obj C) 0 ≫ snd _ Δ[1] =
            SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
          simp [IntervalCorrespondence.intervalFace]
        have hm : (K ◁ IntervalCorrespondence.intervalFace ((ihom K).obj C) 0) ≫
            (α_ K ((ihom K).obj C) Δ[1]).inv ≫ ((ihom.ev K).app C ▷ Δ[1]) ≫ F.hom =
            (ihom.ev K).app C ≫ (correspondence g).sourceInclusion := by
          have h1 : (K ◁ IntervalCorrespondence.intervalFace ((ihom K).obj C) 0) ≫
              (α_ K ((ihom K).obj C) Δ[1]).inv =
              IntervalCorrespondence.intervalFace (K ⊗ (ihom K).obj C) 0 := by
            apply CartesianMonoidalCategory.hom_ext
            · apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]
            · simp [IntervalCorrespondence.intervalFace, SSet.comp_const]
          rw [← Category.assoc, ← Category.assoc, h1, Category.assoc, ← Category.assoc _ _ F.hom,
            intervalFace_whiskerRight, Category.assoc]
          change (ihom.ev K).app C ≫ IntervalCorrespondence.intervalFace C 0 ≫ F.hom = _
          rw [F.atSource]
        dsimp only [liftOverIhom]
        congr 2
        exact congrArg curry hm
      atTarget := by
        rw [precomp_liftOverIhom, targetInclusion_ihom, precomp_liftOverIhom]
        have hb : IntervalCorrespondence.intervalFace ((ihom K).obj C) 1 ≫ snd _ Δ[1] =
            fK ≫ SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
          simp [IntervalCorrespondence.intervalFace]
        have hm : (K ◁ IntervalCorrespondence.intervalFace ((ihom K).obj C) 1) ≫
            (α_ K ((ihom K).obj C) Δ[1]).inv ≫ ((ihom.ev K).app C ▷ Δ[1]) ≫ F.hom =
            (K ◁ fK) ≫ (ihom.ev K).app D ≫ (correspondence g).targetInclusion := by
          have h1 : (K ◁ IntervalCorrespondence.intervalFace ((ihom K).obj C) 1) ≫
              (α_ K ((ihom K).obj C) Δ[1]).inv =
              IntervalCorrespondence.intervalFace (K ⊗ (ihom K).obj C) 1 := by
            apply CartesianMonoidalCategory.hom_ext
            · apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]
            · simp [IntervalCorrespondence.intervalFace, SSet.comp_const]
          rw [← Category.assoc, ← Category.assoc, h1, Category.assoc, ← Category.assoc _ _ F.hom,
            intervalFace_whiskerRight, Category.assoc]
          change (ihom.ev K).app C ≫ IntervalCorrespondence.intervalFace C 1 ≫ F.hom = _
          rw [F.atTarget, ← Category.assoc, ← Category.assoc, ← ihom.ev_naturality K f]
          simp only [Category.assoc]
          rfl
        dsimp only [liftOverIhom]
        congr 2
        exact congrArg curry hm }
  let T_K : ((ihom K).obj C) ⊗ (Δ[2] : SSet.{u}) ⟶ (correspondence gK).total :=
    liftOverIhom K g (snd _ Δ[2] ≫ stdSimplex.σ (0 : Fin 2))
      ((α_ K ((ihom K).obj C) Δ[2]).inv ≫ ((ihom.ev K).app C ▷ Δ[2]) ≫ T) (by
        rw [Category.assoc, Category.assoc, hOverT]
        have hw : ((ihom.ev K).app C ▷ Δ[2]) ≫ snd C Δ[2] = snd (K ⊗ (ihom K).obj C) Δ[2] :=
          CartesianMonoidalCategory.whiskerRight_snd _ _
        rw [← Category.assoc _ (snd C Δ[2]), hw]
        simp)
  have hassoc_δ (i : Fin 3) :
      (K ◁ (((ihom K).obj C) ◁ stdSimplex.δ i)) ≫ (α_ K ((ihom K).obj C) Δ[2]).inv ≫
        ((ihom.ev K).app C ▷ Δ[2]) =
      (α_ K ((ihom K).obj C) Δ[1]).inv ≫ ((ihom.ev K).app C ▷ Δ[1]) ≫ (C ◁ stdSimplex.δ i) := by
    rw [← Category.assoc]
    have h1 : (K ◁ (((ihom K).obj C) ◁ stdSimplex.δ i)) ≫ (α_ K ((ihom K).obj C) Δ[2]).inv =
        (α_ K ((ihom K).obj C) Δ[1]).inv ≫ ((K ⊗ (ihom K).obj C) ◁ stdSimplex.δ i) :=
      (MonoidalCategory.associator_inv_naturality_right K ((ihom K).obj C) (stdSimplex.δ i)).symm
    rw [h1, Category.assoc, MonoidalCategory.whisker_exchange]
    rfl
  have hT₂ : ((ihom K).obj C) ◁ stdSimplex.δ (2 : Fin 3) ≫ T_K =
      (whiskerIhomUnit η K).h ≫ (correspondence gK).sourceInclusion := by
    rw [precomp_liftOverIhom, sourceInclusion_ihom, precomp_liftOverIhom]
    have hb : (((ihom K).obj C) ◁ stdSimplex.δ (2 : Fin 3)) ≫ snd _ Δ[2] ≫ stdSimplex.σ (0 : Fin 2) =
        (whiskerIhomUnit η K).h ≫ SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      rw [whiskerLeft_snd_assoc, SSet.comp_const]
      have hδσ : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
          SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.ext
        intro j
        fin_cases j <;> rfl
      rw [hδσ, SSet.comp_const]
    have hm : (K ◁ (((ihom K).obj C) ◁ stdSimplex.δ (2 : Fin 3))) ≫
        (α_ K ((ihom K).obj C) Δ[2]).inv ≫ ((ihom.ev K).app C ▷ Δ[2]) ≫ T =
        (K ◁ (whiskerIhomUnit η K).h) ≫ (ihom.ev K).app C ≫ (correspondence g).sourceInclusion := by
      rw [← Category.assoc _ _ T, ← Category.assoc _ _ T, hassoc_δ, Category.assoc, Category.assoc, h₂]
      rw [← Category.assoc]
      change _ = uncurry (whiskerIhomUnit η K).h ≫ (correspondence g).sourceInclusion
      unfold whiskerIhomUnit
      rw [uncurry_curry]
      simp only [Category.assoc]
    dsimp only [liftOverIhom]
    congr 2
    exact congrArg curry hm
  have hT₀ : ((ihom K).obj C) ◁ stdSimplex.δ (0 : Fin 3) ≫ T_K =
      (fK ▷ Δ[1]) ≫ (associatedRightCylinder gK).hom := by
    rw [precomp_liftOverIhom, associatedRightCylinder_ihom, precomp_liftOverIhom]
    have hb : (((ihom K).obj C) ◁ stdSimplex.δ (0 : Fin 3)) ≫ snd _ Δ[2] ≫ stdSimplex.σ (0 : Fin 2) =
        (fK ▷ Δ[1]) ≫ snd _ Δ[1] := by
      rw [whiskerLeft_snd_assoc, CartesianMonoidalCategory.whiskerRight_snd]
      have hδσ : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) :=
        CosimplicialObject.δ_comp_σ_self' stdSimplex rfl
      rw [hδσ, Category.comp_id]
    have hm : (K ◁ (((ihom K).obj C) ◁ stdSimplex.δ (0 : Fin 3))) ≫
        (α_ K ((ihom K).obj C) Δ[2]).inv ≫ ((ihom.ev K).app C ▷ Δ[2]) ≫ T =
        (K ◁ (fK ▷ Δ[1])) ≫ (α_ K ((ihom K).obj D) Δ[1]).inv ≫
          ((ihom.ev K).app D ▷ Δ[1]) ≫ (associatedRightCylinder g).hom := by
      rw [← Category.assoc _ _ T, ← Category.assoc _ _ T, hassoc_δ, Category.assoc, Category.assoc, h₀]
      have h1 : (K ◁ (fK ▷ Δ[1])) ≫ (α_ K ((ihom K).obj D) Δ[1]).inv =
          (α_ K ((ihom K).obj C) Δ[1]).inv ≫ ((K ◁ fK) ▷ Δ[1]) :=
        (MonoidalCategory.associator_inv_naturality_middle K fK Δ[1]).symm
      rw [← Category.assoc (K ◁ _), h1, Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
        ← MonoidalCategory.comp_whiskerRight_assoc, ← ihom.ev_naturality K f]
    dsimp only [liftOverIhom]
    congr 2
    exact congrArg curry hm
  have hT₁ : ((ihom K).obj C) ◁ stdSimplex.δ (1 : Fin 3) ≫ T_K = F_K.hom := by
    dsimp only [F_K, F_K_hom]
    rw [precomp_liftOverIhom]
    have hb : (((ihom K).obj C) ◁ stdSimplex.δ (1 : Fin 3)) ≫ snd _ Δ[2] ≫ stdSimplex.σ (0 : Fin 2) =
        snd _ Δ[1] := by
      rw [whiskerLeft_snd_assoc]
      have hδσ : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) :=
        CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl
      rw [hδσ, Category.comp_id]
    have hm : (K ◁ (((ihom K).obj C) ◁ stdSimplex.δ (1 : Fin 3))) ≫
        (α_ K ((ihom K).obj C) Δ[2]).inv ≫ ((ihom.ev K).app C ▷ Δ[2]) ≫ T =
        (α_ K ((ihom K).obj C) Δ[1]).inv ≫ ((ihom.ev K).app C ▷ Δ[1]) ≫ F.hom := by
      rw [← Category.assoc _ _ T, ← Category.assoc _ _ T, hassoc_δ, Category.assoc, Category.assoc, h₁]
    dsimp only [liftOverIhom]
    congr 2
    exact congrArg curry hm
  rw [isUnit_iff_cylinderComponent_isCocartesian (whiskerIhomUnit η K) F_K T_K hT₂ hT₀ hT₁]
  intro α
  have hpb : IsPullback ((correspondenceIhomIso K g).hom ≫ pullback.fst _ _)
      (correspondence gK).projection ((ihom K).map (correspondence g).projection)
      (constInterval K) := by
    have h1 := IsPullback.of_hasPullback ((ihom K).map (correspondence g).projection) (constInterval K)
    have h2 : IsPullback (correspondenceIhomIso K g).hom (correspondence gK).projection
        (pullback.snd ((ihom K).map (correspondence g).projection) (constInterval K)) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨(correspondenceIhomIso_over K g).trans (Category.comp_id _).symm⟩
    simpa only [Category.id_comp] using h2.paste_horiz h1
  apply HigherToposTheory.isCocartesianEdge_of_isPullback hpb
  rw [Category.assoc, liftOverIhom_fst]
  rw [isCocartesianEdge_ihom_map_iff hCocartP K]
  intro k
  rw [comp_evalAtVertex, uncurry_natural_left, uncurry_curry]
  rw [← Category.assoc _ _ F.hom, ← Category.assoc _ _ F.hom, ← Category.assoc _ _ F.hom,
    evalAtVertex_intervalEdge_ihom K α k]
  exact hFCocart ((functorSimplicialSetVertexEquiv K C α).app (op ⦋0⦌) k)

/-- Postcomposition on `(ihom K).obj -` preserves quasicategory adjunctions. -/
theorem isQuasicategoryLeftAdjoint_ihom {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} (h : IsQuasicategoryLeftAdjoint f g) (K : SSet.{u}) :
    IsQuasicategoryLeftAdjoint ((ihom K).map f) ((ihom K).map g) := by
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  let : ((ihom K).obj D).Quasicategory := functorSimplicialSet_quasicategory K D
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).1 h
  exact (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2
    ⟨whiskerIhomUnit η K, whiskerIhomUnit_isUnit η hη K⟩

end IhomAdjunction

section DiagramProductComparison

private def ihomProdIso (K C : SSet.{u}) :
    (ihom K).obj (C ⊗ C) ≅ ((ihom K).obj C) ⊗ ((ihom K).obj C) where
  hom := lift ((ihom K).map (fst C C)) ((ihom K).map (snd C C))
  inv := curry (lift
    ((K ◁ fst ((ihom K).obj C) ((ihom K).obj C)) ≫ (ihom.ev K).app C)
    ((K ◁ snd ((ihom K).obj C) ((ihom K).obj C)) ≫ (ihom.ev K).app C))
  hom_inv_id := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_id_eq_ev]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        lift_fst, ihom.ev_naturality]
    · rw [Category.assoc, lift_snd, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        lift_snd, ihom.ev_naturality]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.id_comp]
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_curry, lift_fst, uncurry_eq]
    · rw [Category.assoc, lift_snd, Category.id_comp]
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_curry, lift_snd, uncurry_eq]

private def cartesianMultiplicationOfOpUnit {C : SSet.{u}} [C.Quasicategory] {mul : C ⊗ C ⟶ C}
    (ηop : AdjunctionUnitTransformation (opFunctor.map mul) (opFunctor.map (lift (𝟙 C) (𝟙 C))))
    (hηop : letI : (C ⊗ C).Quasicategory := quasicategory_tensor
      letI : (C ⊗ C).op.Quasicategory := quasicategory_op
      ηop.IsUnit) : CartesianMultiplication mul := by
  let Δ : C ⟶ C ⊗ C := lift (𝟙 C) (𝟙 C)
  let : (C ⊗ C).Quasicategory := quasicategory_tensor
  let : C.op.Quasicategory := quasicategory_op
  let : (C ⊗ C).op.Quasicategory := quasicategory_op
  let ε := ηop.opCounit
  let εEdge : DiagramEdge (mul ≫ Δ) (𝟙 (C ⊗ C)) :=
    diagramEdgeOfCylinder ε.h ε.h₀ ε.h₁
  let fstProj : DiagramEdge mul (fst C C) :=
    diagramEdgeOfCylinder (ε.h ≫ fst C C)
      (by rw [← Category.assoc, ε.h₀, Category.assoc, lift_fst, Category.comp_id])
      (by rw [← Category.assoc, ε.h₁, Category.id_comp])
  let sndProj : DiagramEdge mul (snd C C) :=
    diagramEdgeOfCylinder (ε.h ≫ snd C C)
      (by rw [← Category.assoc, ε.h₀, Category.assoc, lift_snd, Category.comp_id])
      (by rw [← Category.assoc, ε.h₁, Category.id_comp])
  have hεComp (p : (C ⊗ C) _⦋0⦌) :
      (opEdge (DiagramEdge.component εEdge p)).edge =
        (ηop.component (opObjEquiv.symm p)).edge := by
    have hC := congrArg SSet.yonedaEquiv (ηop.component_yoneda (opObjEquiv.symm p))
    rw [Equiv.apply_symm_apply] at hC
    rw [hC, opEdge_edge, component_simplex, diagramEdgeCylinder_ofCylinder]
    let s : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
    let c := (SSet.const (opObjEquiv.symm p) : (Δ[1] : SSet.{u}) ⟶ (C ⊗ C).op).app (op ⦋1⦌) s
    change opObjEquiv.symm (opObjEquiv (ηop.h.app (op ⦋1⦌)
        (c, opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app (op ⦋1⦌) s)))) =
      ηop.h.app (op ⦋1⦌) (c, s)
    rw [Equiv.symm_apply_apply]
    apply congrArg (fun u : (Δ[1] : SSet.{u}) _⦋1⦌ ↦ ηop.h.app (op ⦋1⦌) (c, u))
    apply stdSimplex.ext
    intro j
    rw [stdSimplex.opIso_inv_app_hom_apply, stdSimplex.opObjEquiv_opObjEquiv_symm_apply]
    exact Fin.rev_rev j
  have hFstMap (p : (C ⊗ C) _⦋0⦌) :
      (DiagramEdge.component εEdge p).map (fst C C) = DiagramEdge.component fstProj p := by
    apply SSet.Edge.ext
    rw [SSet.Edge.map_edge, component_simplex, component_simplex,
      diagramEdgeCylinder_ofCylinder, diagramEdgeCylinder_ofCylinder,
      ← Category.assoc, SSet.yonedaEquiv_comp]
    exact congrArg ((fst C C).app (op ⦋1⦌)) (SSet.yonedaEquiv_comp _ _).symm
  have hSndMap (p : (C ⊗ C) _⦋0⦌) :
      (DiagramEdge.component εEdge p).map (snd C C) = DiagramEdge.component sndProj p := by
    apply SSet.Edge.ext
    rw [SSet.Edge.map_edge, component_simplex, component_simplex,
      diagramEdgeCylinder_ofCylinder, diagramEdgeCylinder_ofCylinder,
      ← Category.assoc, SSet.yonedaEquiv_comp]
    exact congrArg ((snd C C).app (op ⦋1⦌)) (SSet.yonedaEquiv_comp _ _).symm
  refine ⟨fstProj, sndProj, fun pxy ↦ ?_⟩
  suffices hbij : ∀ W : C.HomotopyCategory,
      Function.Bijective (fun f : W ⟶ HomotopyCategory.mk (mul.app (op ⦋0⦌) pxy) ↦
        (f ≫ homMk (DiagramEdge.component fstProj pxy),
         f ≫ homMk (DiagramEdge.component sndProj pxy))) by
    refine BinaryFan.isLimitMk
      (fun s ↦ ((hbij s.pt).2 (s.fst, s.snd)).choose)
      (fun s ↦ congrArg Prod.fst (((hbij s.pt).2 (s.fst, s.snd)).choose_spec))
      (fun s ↦ congrArg Prod.snd (((hbij s.pt).2 (s.fst, s.snd)).choose_spec))
      (fun s m h₁ h₂ ↦ (hbij s.pt).1
        ((Prod.ext h₁ h₂).trans (((hbij s.pt).2 (s.fst, s.snd)).choose_spec).symm))
  intro W
  induction W using HomotopyCategory.rec with
  | mk w =>
    let pww : (C ⊗ C) _⦋0⦌ := (w, w)
    have hUnit := bijective_ordinaryUnit ηop hηop
      (HomotopyCategory.mk (opObjEquiv.symm pxy)) (HomotopyCategory.mk (opObjEquiv.symm w))
    let eSrc := opHomEquiv C w (mul.app (op ⦋0⦌) pxy)
    let eMid := opHomEquiv (C ⊗ C) pww pxy
    have hMidBij : Function.Bijective (fun f : HomotopyCategory.mk w ⟶
          HomotopyCategory.mk (mul.app (op ⦋0⦌) pxy) ↦
        (mapHomotopyCategory Δ).map f ≫ homMk (DiagramEdge.component εEdge pxy)) := by
      rw [← eMid.bijective.of_comp_iff']
      suffices heq : eMid ∘ (fun f : HomotopyCategory.mk w ⟶
            HomotopyCategory.mk (mul.app (op ⦋0⦌) pxy) ↦
          (mapHomotopyCategory Δ).map f ≫ homMk (DiagramEdge.component εEdge pxy)) =
          (fun g ↦ (ordinaryUnit ηop).app (HomotopyCategory.mk (opObjEquiv.symm pxy)) ≫
            (mapHomotopyCategory (opFunctor.map Δ)).map g) ∘ eSrc by
        rw [heq]
        exact hUnit.comp eSrc.bijective
      funext f
      obtain ⟨ef, rfl⟩ := exists_edge_of_homotopyCategory_hom f
      dsimp only [Function.comp_apply, eSrc, eMid, opHomEquiv, Equiv.coe_fn_mk]
      rw [mapHomotopyCategory_map_homMk, Functor.map_comp,
        opHomotopyFunctor_map_homMk, opHomotopyFunctor_map_homMk, opHomotopyFunctor_map_homMk]
      change homMk (opEdge (DiagramEdge.component εEdge pxy)) ≫ homMk (opEdge (ef.map Δ)) =
        (ordinaryUnit ηop).app (HomotopyCategory.mk (opObjEquiv.symm pxy)) ≫
          (mapHomotopyCategory (opFunctor.map Δ)).map (homMk (opEdge ef))
      rw [ordinaryUnit_app, mapHomotopyCategory_map_homMk]
      have h₁' : homMk (opEdge (DiagramEdge.component εEdge pxy)) =
          homMk (ηop.component (opObjEquiv.symm pxy)) :=
        congrArg homMk (SSet.Edge.ext (hεComp pxy))
      have h₂' : opEdge (ef.map Δ) = (opEdge ef).map (opFunctor.map Δ) :=
        SSet.Edge.ext rfl
      rw [h₁', h₂']
    have hComp : Function.Bijective
        (fun f : HomotopyCategory.mk w ⟶ HomotopyCategory.mk (mul.app (op ⦋0⦌) pxy) ↦
          ((mapHomotopyCategory (fst C C)).map ((mapHomotopyCategory Δ).map f ≫
            homMk (DiagramEdge.component εEdge pxy)),
           (mapHomotopyCategory (snd C C)).map ((mapHomotopyCategory Δ).map f ≫
            homMk (DiagramEdge.component εEdge pxy)))) :=
      (prodHom_bijective pww pxy).comp hMidBij
    suffices hfun :
        (fun f : HomotopyCategory.mk w ⟶ HomotopyCategory.mk (mul.app (op ⦋0⦌) pxy) ↦
          (f ≫ homMk (DiagramEdge.component fstProj pxy),
           f ≫ homMk (DiagramEdge.component sndProj pxy))) =
        (fun f : HomotopyCategory.mk w ⟶ HomotopyCategory.mk (mul.app (op ⦋0⦌) pxy) ↦
          ((mapHomotopyCategory (fst C C)).map ((mapHomotopyCategory Δ).map f ≫
            homMk (DiagramEdge.component εEdge pxy)),
           (mapHomotopyCategory (snd C C)).map ((mapHomotopyCategory Δ).map f ≫
            homMk (DiagramEdge.component εEdge pxy)))) by
      rwa [hfun]
    funext f
    obtain ⟨ef, rfl⟩ := exists_edge_of_homotopyCategory_hom f
    rw [Functor.map_comp, Functor.map_comp,
      mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk,
      mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk,
      mapHomotopyCategory_map_homMk, hFstMap, hSndMap]
    have hef₁ : (ef.map Δ).map (fst C C) = ef := by
      apply SSet.Edge.ext
      change (Δ ≫ fst C C).app (op ⦋1⦌) ef.edge = ef.edge
      rw [show Δ ≫ fst C C = 𝟙 C from lift_fst _ _]
      rfl
    have hef₂ : (ef.map Δ).map (snd C C) = ef := by
      apply SSet.Edge.ext
      change (Δ ≫ snd C C).app (op ⦋1⦌) ef.edge = ef.edge
      rw [show Δ ≫ snd C C = 𝟙 C from lift_snd _ _]
      rfl
    rw [hef₁, hef₂]

private def mapHomotopyCategoryEquiv {X Y : SSet.{u}} (e : X ≅ Y) :
    X.HomotopyCategory ≌ Y.HomotopyCategory :=
  Cat.equivOfIso (SSet.hoFunctor.mapIso e)

private theorem ihomOp_counit_edge_eq {C : SSet.{u}} {mul : C ⊗ C ⟶ C}
    (ηop : AdjunctionUnitTransformation (opFunctor.map mul) (opFunctor.map (lift (𝟙 C) (𝟙 C))))
    (K : SSet.{u}) (Z₁ Y₂ : K ⟶ C) :
    let Δ := lift (𝟙 C) (𝟙 C)
    let ε := ηop.opCounit
    let εK : DiagramEdge (lift Z₁ Y₂ ≫ mul ≫ Δ) (lift Z₁ Y₂) :=
      diagramEdgeOfCylinder (((lift Z₁ Y₂) ▷ Δ[1]) ≫ ε.h)
        (by rw [SSet.ι₀_comp_assoc, ε.h₀])
        (by rw [SSet.ι₁_comp_assoc, ε.h₁, Category.comp_id])
    let ι2 := ihomOpIso K (C ⊗ C)
    let u₀ : ((ihom K.op).obj (C ⊗ C).op) _⦋0⦌ :=
      ι2.hom.app (op ⦋0⦌) (opObjEquiv.symm (diagramVertex (lift Z₁ Y₂)))
    ((opEdge εK).map ι2.hom).edge = ((whiskerIhomUnit ηop K.op).component u₀).edge := by
  intro Δ ε εK ι2 u₀
  let F2 := (ihom K).obj (C ⊗ C)
  let vPair : F2 _⦋0⦌ := diagramVertex (lift Z₁ Y₂)
  let ηK := whiskerIhomUnit ηop K.op
  apply SSet.yonedaEquiv.symm.injective
  rw [ηK.component_yoneda]
  apply uncurry_injective
  have h1 : SSet.yonedaEquiv.symm ((opEdge εK).map ι2.hom).edge =
      opEdgeMap (SSet.yonedaEquiv.symm εK.edge) ≫ ι2.hom := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.Edge.map_edge, SSet.yonedaEquiv_comp]
    congr 1
    rw [opEdge_edge]
    dsimp only [opEdgeMap]
    rw [LeanFormalizations.Quasicategories.yonedaEquiv_opEdgeMap, Equiv.apply_symm_apply]
  rw [h1, uncurry_natural_left]
  have hev2 : (K.op ◁ ι2.hom) ≫ (ihom.ev K.op).app (C ⊗ C).op =
      inv (CartesianMonoidalCategory.prodComparison OpF K F2) ≫
        OpF.map ((ihom.ev K).app (C ⊗ C)) := by
    change uncurry ((expComparison OpF K).app (C ⊗ C)) = _
    rw [uncurry_expComparison]
  have hL : (K.op ◁ opEdgeMap (SSet.yonedaEquiv.symm εK.edge)) ≫ (K.op ◁ ι2.hom) ≫
      (ihom.ev K.op).app (C ⊗ C).op =
      (K.op ◁ (stdSimplex.opIso ⦋1⦌).inv) ≫
        inv (CartesianMonoidalCategory.prodComparison OpF K Δ[1]) ≫
        OpF.map (uncurry (SSet.yonedaEquiv.symm εK.edge)) := by
    rw [hev2, ← Category.assoc]
    have hnat : (K.op ◁ opEdgeMap (SSet.yonedaEquiv.symm εK.edge)) ≫
        inv (CartesianMonoidalCategory.prodComparison OpF K F2) =
        (K.op ◁ (stdSimplex.opIso ⦋1⦌).inv) ≫
          inv (CartesianMonoidalCategory.prodComparison OpF K Δ[1]) ≫
          OpF.map (K ◁ SSet.yonedaEquiv.symm εK.edge) := by
      rw [IsIso.comp_inv_eq, Category.assoc, Category.assoc,
        CartesianMonoidalCategory.prodComparison_natural_whiskerLeft,
        ← Category.assoc (inv _), IsIso.inv_hom_id, Category.id_comp]
      change K.op ◁ ((stdSimplex.opIso ⦋1⦌).inv ≫ OpF.map (SSet.yonedaEquiv.symm εK.edge)) = _
      rw [MonoidalCategory.whiskerLeft_comp]
    rw [hnat, Category.assoc, Category.assoc, ← Functor.map_comp, ← uncurry_eq]
  change (K.op ◁ (opEdgeMap (SSet.yonedaEquiv.symm εK.edge) ≫ ι2.hom)) ≫
      (ihom.ev K.op).app (C ⊗ C).op = _
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hL]
  have hεK_unc : uncurry (SSet.yonedaEquiv.symm εK.edge) = ((lift Z₁ Y₂) ▷ Δ[1]) ≫ ε.h := by
    change uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry _))) = _
    rw [Equiv.symm_apply_apply, uncurry_curry]
  rw [hεK_unc]
  change _ = uncurry (IntervalCorrespondence.intervalEdge u₀ ≫
    curry ((α_ K.op ((ihom K.op).obj (C ⊗ C).op) Δ[1]).inv ≫
      ((ihom.ev K.op).app (C ⊗ C).op ▷ Δ[1]) ≫ ηop.h))
  rw [uncurry_natural_left, uncurry_curry]
  have hcomp_rhs : (K.op ◁ IntervalCorrespondence.intervalEdge u₀) ≫
      (α_ K.op ((ihom K.op).obj (C ⊗ C).op) Δ[1]).inv ≫
      ((ihom.ev K.op).app (C ⊗ C).op ▷ Δ[1]) =
      ((OpF.map (lift Z₁ Y₂)) ▷ Δ[1]) := by
    have hcomp1 : (K.op ◁ IntervalCorrespondence.intervalEdge u₀) ≫
        (α_ K.op ((ihom K.op).obj (C ⊗ C).op) Δ[1]).inv =
        (lift (𝟙 K.op) (SSet.const u₀) ▷ Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · simp [IntervalCorrespondence.intervalEdge]
        · simp [IntervalCorrespondence.intervalEdge]
      · simp [IntervalCorrespondence.intervalEdge]
    rw [← Category.assoc, hcomp1, ← MonoidalCategory.comp_whiskerRight]
    congr 1
    have h2 : lift (𝟙 K.op) (SSet.const u₀) =
        lift (𝟙 K.op) (SSet.const (opObjEquiv.symm vPair)) ≫ (K.op ◁ ι2.hom) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [u₀, vPair, SSet.const_comp]; rfl
    rw [h2, Category.assoc, hev2]
    have h3 : lift (𝟙 K.op) (SSet.const (opObjEquiv.symm vPair)) ≫
        inv (CartesianMonoidalCategory.prodComparison OpF K F2) =
        lift (𝟙 K.op) (SSet.const (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0))) ≫
        inv (CartesianMonoidalCategory.prodComparison OpF K Δ[0]) ≫
        OpF.map (K ◁ SSet.yonedaEquiv.symm vPair) := by
      rw [IsIso.comp_inv_eq, Category.assoc, Category.assoc]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, Category.assoc]
        change lift (𝟙 K.op) _ ≫ fst K.op F2.op = _ ≫ _ ≫
          OpF.map (K ◁ SSet.yonedaEquiv.symm vPair) ≫
          CartesianMonoidalCategory.prodComparison OpF K F2 ≫ fst K.op F2.op
        rw [lift_fst, CartesianMonoidalCategory.prodComparison_fst, ← Functor.map_comp,
          whiskerLeft_fst, ← CartesianMonoidalCategory.prodComparison_fst OpF K Δ[0],
          ← Category.assoc (inv _), IsIso.inv_hom_id, Category.id_comp, lift_fst]
      · rw [Category.assoc, Category.assoc, Category.assoc]
        change lift (𝟙 K.op) _ ≫ snd K.op F2.op = _ ≫ _ ≫
          OpF.map (K ◁ SSet.yonedaEquiv.symm vPair) ≫
          CartesianMonoidalCategory.prodComparison OpF K F2 ≫ snd K.op F2.op
        rw [lift_snd, CartesianMonoidalCategory.prodComparison_snd, ← Functor.map_comp,
          whiskerLeft_snd, Functor.map_comp,
          ← CartesianMonoidalCategory.prodComparison_snd_assoc OpF K Δ[0],
          ← Category.assoc (inv _), IsIso.inv_hom_id, Category.id_comp, lift_snd_assoc]
        rw [SSet.yonedaEquiv_symm_zero, opFunctor_map_const_vertex, ← Category.assoc,
          SSet.comp_const]
    rw [← Category.assoc, h3, Category.assoc, Category.assoc, ← Functor.map_comp, ← uncurry_eq,
      uncurry_diagramVertex, Functor.map_comp]
    have h4 : lift (𝟙 K.op) (SSet.const (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0))) ≫
        inv (CartesianMonoidalCategory.prodComparison OpF K Δ[0]) ≫
        OpF.map (fst K Δ[0]) = 𝟙 K.op := by
      rw [← CartesianMonoidalCategory.prodComparison_fst OpF K Δ[0],
        ← Category.assoc (inv _), IsIso.inv_hom_id, Category.id_comp, lift_fst]
    rw [← Category.assoc _ _ (OpF.map (lift Z₁ Y₂)),
      ← Category.assoc _ _ (OpF.map (lift Z₁ Y₂)), h4, Category.id_comp]
  rw [← Category.assoc _ _ ηop.h, ← Category.assoc _ _ ηop.h, hcomp_rhs]
  ext d ⟨k, t⟩
  have hprod_app (a : K.op.obj d) (b : (Δ[1] : SSet.{u}).op.obj d) :
      (inv (CartesianMonoidalCategory.prodComparison OpF K Δ[1])).app d (a, b) =
        opObjEquiv.symm (opObjEquiv a, opObjEquiv b) := by
    apply (ConcreteCategory.bijective_of_isIso
      ((CartesianMonoidalCategory.prodComparison OpF K Δ[1]).app d)).1
    have hinv := congrArg (fun k : (K.op ⊗ Δ[1].op) ⟶ (K.op ⊗ Δ[1].op) ↦ k.app d (a, b))
      (IsIso.inv_hom_id (CartesianMonoidalCategory.prodComparison OpF K Δ[1]))
    change ((CartesianMonoidalCategory.prodComparison OpF K Δ[1]).app d
      ((inv (CartesianMonoidalCategory.prodComparison OpF K Δ[1])).app d (a, b))) = (a, b) at hinv
    rw [hinv]
    apply Prod.ext
    · have hf := congrArg (fun k : (K ⊗ Δ[1]).op ⟶ K.op ↦ k.app d
          (opObjEquiv.symm (opObjEquiv a, opObjEquiv b)))
        (CartesianMonoidalCategory.prodComparison_fst OpF K Δ[1])
      exact (Equiv.symm_apply_apply opObjEquiv a).symm.trans hf.symm
    · have hs := congrArg (fun k : (K ⊗ Δ[1]).op ⟶ Δ[1].op ↦ k.app d
          (opObjEquiv.symm (opObjEquiv a, opObjEquiv b)))
        (CartesianMonoidalCategory.prodComparison_snd OpF K Δ[1])
      exact (Equiv.symm_apply_apply opObjEquiv b).symm.trans hs.symm
  change (OpF.map (((lift Z₁ Y₂) ▷ Δ[1]) ≫ ε.h)).app d
      ((inv (CartesianMonoidalCategory.prodComparison OpF K Δ[1])).app d
        (k, (stdSimplex.opIso ⦋1⦌).inv.app d t)) =
    ηop.h.app d ((OpF.map (lift Z₁ Y₂)).app d k, t)
  rw [hprod_app]
  change opObjEquiv.symm (opObjEquiv (ηop.h.app d
      (opObjEquiv.symm ((lift Z₁ Y₂).app d (opObjEquiv k)),
       opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app d
         (opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app d t)))))) =
    ηop.h.app d (opObjEquiv.symm ((lift Z₁ Y₂).app d (opObjEquiv k)), t)
  rw [Equiv.symm_apply_apply]
  apply congrArg (fun s : (Δ[1] : SSet.{u}).obj d ↦ ηop.h.app d (_, s))
  apply stdSimplex.ext
  intro j
  rw [stdSimplex.opIso_inv_app_hom_apply, stdSimplex.opObjEquiv_opObjEquiv_symm_apply,
    stdSimplex.opIso_inv_app_hom_apply, stdSimplex.opObjEquiv_opObjEquiv_symm_apply,
    Fin.rev_rev, Fin.rev_rev]

private theorem mapHomotopyCategory_obj_mk {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    (mapHomotopyCategory f).obj (HomotopyCategory.mk x) =
      HomotopyCategory.mk (f.app (op ⦋0⦌) x) := rfl

private theorem mapHomotopyCategory_map_bijective {X Y : SSet.{u}} (e : X ≅ Y)
    (a b : X.HomotopyCategory) :
    Function.Bijective (fun f : a ⟶ b ↦ (mapHomotopyCategory e.hom).map f) := by
  let : (mapHomotopyCategory e.hom).IsEquivalence := (mapHomotopyCategoryEquiv e).isEquivalence_functor
  exact (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful (mapHomotopyCategory e.hom)).homEquiv.bijective

private theorem conj_eqToHom_bijective {C : Type*} [Category C] {a b a' b' : C}
    (ha : a = a') (hb : b = b') :
    Function.Bijective (fun f : a ⟶ b ↦ eqToHom ha.symm ≫ f ≫ eqToHom hb) :=
  ((eqToIso ha).homCongr (eqToIso hb)).bijective

private theorem op_counit_transpose_comm {FC F2 D1 D2 : SSet.{u}}
    [FC.Quasicategory] [F2.Quasicategory]
    {fΔ : FC ⟶ F2} {gM : D2 ⟶ D1} {gΔ : D1 ⟶ D2}
    (ηK : AdjunctionUnitTransformation gM gΔ)
    (ιC : FC.op ⟶ D1) (ι2 : F2.op ⟶ D2)
    (hnatΔ : opFunctor.map fΔ ≫ ι2 = ιC ≫ gΔ)
    {w vP : FC _⦋0⦌} {vPair vPairMul : F2 _⦋0⦌}
    (εK : F2.Edge vPairMul vPair)
    (hPairMul_eq : fΔ.app (op ⦋0⦌) vP = vPairMul)
    (hP' : gM.app (op ⦋0⦌) (ι2.app (op ⦋0⦌) (opObjEquiv.symm vPair)) =
      ιC.app (op ⦋0⦌) (opObjEquiv.symm vP))
    (hηK_edge : ((opEdge εK).map ι2).edge =
      (ηK.component (ι2.app (op ⦋0⦌) (opObjEquiv.symm vPair))).edge)
    (hSrcDom : (mapHomotopyCategory ιC).obj (HomotopyCategory.mk (opObjEquiv.symm vP)) =
      HomotopyCategory.mk (gM.app (op ⦋0⦌) (ι2.app (op ⦋0⦌) (opObjEquiv.symm vPair))))
    (hSrcCod : (mapHomotopyCategory ιC).obj (HomotopyCategory.mk (opObjEquiv.symm w)) =
      HomotopyCategory.mk (ιC.app (op ⦋0⦌) (opObjEquiv.symm w)))
    (hTgtDom : (mapHomotopyCategory ι2).obj (HomotopyCategory.mk (opObjEquiv.symm vPair)) =
      HomotopyCategory.mk (ι2.app (op ⦋0⦌) (opObjEquiv.symm vPair)))
    (hTgtCod : (mapHomotopyCategory ι2).obj
        (HomotopyCategory.mk (opObjEquiv.symm (fΔ.app (op ⦋0⦌) w))) =
      HomotopyCategory.mk (gΔ.app (op ⦋0⦌) (ιC.app (op ⦋0⦌) (opObjEquiv.symm w))))
    (f : HomotopyCategory.mk w ⟶ HomotopyCategory.mk vP) :
    eqToHom hTgtDom.symm ≫
      (mapHomotopyCategory ι2).map
        (opHomEquiv F2 (fΔ.app (op ⦋0⦌) w) vPair
          ((mapHomotopyCategory fΔ).map f ≫
            eqToHom (congrArg HomotopyCategory.mk hPairMul_eq) ≫ homMk εK)) ≫
      eqToHom hTgtCod =
    (ordinaryUnit ηK).app (HomotopyCategory.mk (ι2.app (op ⦋0⦌) (opObjEquiv.symm vPair))) ≫
      (mapHomotopyCategory gΔ).map
        (eqToHom hSrcDom.symm ≫
          (mapHomotopyCategory ιC).map (opHomEquiv FC w vP f) ≫
          eqToHom hSrcCod) := by
  let u₀ : D2 _⦋0⦌ := ι2.app (op ⦋0⦌) (opObjEquiv.symm vPair)
  let w₀ : D1 _⦋0⦌ := ιC.app (op ⦋0⦌) (opObjEquiv.symm w)
  have hΔw : ι2.app (op ⦋0⦌) (opObjEquiv.symm (fΔ.app (op ⦋0⦌) w)) = gΔ.app (op ⦋0⦌) w₀ :=
    congrArg (fun k : FC.op ⟶ D2 ↦ k.app (op ⦋0⦌) (opObjEquiv.symm w)) hnatΔ
  have hΔP0 : ι2.app (op ⦋0⦌) (opObjEquiv.symm (fΔ.app (op ⦋0⦌) vP)) =
      gΔ.app (op ⦋0⦌) (ιC.app (op ⦋0⦌) (opObjEquiv.symm vP)) :=
    congrArg (fun k : FC.op ⟶ D2 ↦ k.app (op ⦋0⦌) (opObjEquiv.symm vP)) hnatΔ
  have hΔP : ι2.app (op ⦋0⦌) (opObjEquiv.symm vPairMul) = gΔ.app (op ⦋0⦌) (gM.app (op ⦋0⦌) u₀) := by
    rw [hP', ← hPairMul_eq]
    exact hΔP0
  obtain ⟨ef, rfl⟩ := exists_edge_of_homotopyCategory_hom f
  have hsrc : eqToHom hSrcDom.symm ≫ (mapHomotopyCategory ιC).map (opHomEquiv FC w vP (homMk ef)) ≫
        eqToHom hSrcCod =
      eqToHom (congrArg HomotopyCategory.mk hP') ≫ homMk ((opEdge ef).map ιC) := by
    change eqToHom hSrcDom.symm ≫
      (mapHomotopyCategory ιC).map (((opHomotopyFunctor FC).map (homMk ef)).unop) ≫
      eqToHom hSrcCod = _
    rw [opHomotopyFunctor_map_homMk]
    change eqToHom hSrcDom.symm ≫ (mapHomotopyCategory ιC).map (homMk (opEdge ef)) ≫
      eqToHom hSrcCod = _
    rw [mapHomotopyCategory_map_homMk, eqToHom_refl, Category.comp_id]
  have htgt : eqToHom hTgtDom.symm ≫
        (mapHomotopyCategory ι2).map
          (opHomEquiv F2 (fΔ.app (op ⦋0⦌) w) vPair
            ((mapHomotopyCategory fΔ).map (homMk ef) ≫
              eqToHom (congrArg HomotopyCategory.mk hPairMul_eq) ≫ homMk εK)) ≫
        eqToHom hTgtCod =
      homMk ((opEdge εK).map ι2) ≫
        (mapHomotopyCategory ι2).map
          ((opHomotopyFunctor F2).map (eqToHom (congrArg HomotopyCategory.mk hPairMul_eq))).unop ≫
        homMk ((opEdge (ef.map fΔ)).map ι2) ≫
        eqToHom (congrArg HomotopyCategory.mk hΔw) := by
    change eqToHom hTgtDom.symm ≫
      (mapHomotopyCategory ι2).map (((opHomotopyFunctor F2).map
        ((mapHomotopyCategory fΔ).map (homMk ef) ≫
          eqToHom (congrArg HomotopyCategory.mk hPairMul_eq) ≫ homMk εK)).unop) ≫
      eqToHom hTgtCod = _
    rw [mapHomotopyCategory_map_homMk, Functor.map_comp, Functor.map_comp,
      opHomotopyFunctor_map_homMk, opHomotopyFunctor_map_homMk,
      CategoryTheory.unop_comp, CategoryTheory.unop_comp, Quiver.Hom.unop_op, Quiver.Hom.unop_op,
      Functor.map_comp, Functor.map_comp, mapHomotopyCategory_map_homMk,
      mapHomotopyCategory_map_homMk, eqToHom_refl, Category.id_comp, Category.assoc, Category.assoc]
  rw [hsrc, htgt, ordinaryUnit_app, Functor.map_comp, mapHomotopyCategory_map_homMk]
  have hheq1 : HEq (homMk ((opEdge εK).map ι2)) (homMk (ηK.component u₀)) :=
    homMk_heq _ _ rfl hΔP hηK_edge
  have hheq2 : HEq (homMk ((opEdge (ef.map fΔ)).map ι2))
      (homMk (((opEdge ef).map ιC).map gΔ)) := by
    apply homMk_heq _ _ hΔP0 hΔw
    exact congrArg (fun k : FC.op ⟶ D2 ↦ k.app (op ⦋1⦌) (opEdge ef).edge) hnatΔ
  have h1' : homMk ((opEdge εK).map ι2) ≫ eqToHom (congrArg HomotopyCategory.mk hΔP) =
      homMk (ηK.component u₀) := by
    simpa only [eqToHom_refl, Category.id_comp] using
      conj_eqToHom_of_heq rfl (congrArg HomotopyCategory.mk hΔP) hheq1
  have h2' : homMk ((opEdge (ef.map fΔ)).map ι2) ≫
      eqToHom (congrArg HomotopyCategory.mk hΔw) =
      eqToHom (congrArg HomotopyCategory.mk hΔP0) ≫
      homMk (((opEdge ef).map ιC).map gΔ) :=
    conj_eqToHom_of_heq _ _ hheq2
  have heqMid : (mapHomotopyCategory ι2).map
        ((opHomotopyFunctor F2).map (eqToHom (congrArg HomotopyCategory.mk hPairMul_eq))).unop ≫
      eqToHom (congrArg HomotopyCategory.mk hΔP0) =
      eqToHom (congrArg HomotopyCategory.mk hΔP) ≫
        (mapHomotopyCategory gΔ).map (eqToHom (congrArg HomotopyCategory.mk hP')) := by
    simp only [eqToHom_map, eqToHom_unop, eqToHom_trans]
  calc homMk ((opEdge εK).map ι2) ≫
        (mapHomotopyCategory ι2).map
          ((opHomotopyFunctor F2).map (eqToHom (congrArg HomotopyCategory.mk hPairMul_eq))).unop ≫
        homMk ((opEdge (ef.map fΔ)).map ι2) ≫ eqToHom (congrArg HomotopyCategory.mk hΔw)
      = homMk ((opEdge εK).map ι2) ≫
        ((mapHomotopyCategory ι2).map
          ((opHomotopyFunctor F2).map (eqToHom (congrArg HomotopyCategory.mk hPairMul_eq))).unop ≫
          eqToHom (congrArg HomotopyCategory.mk hΔP0)) ≫
        homMk (((opEdge ef).map ιC).map gΔ) := by rw [h2']; simp only [Category.assoc]
    _ = (homMk ((opEdge εK).map ι2) ≫ eqToHom (congrArg HomotopyCategory.mk hΔP)) ≫
        (mapHomotopyCategory gΔ).map (eqToHom (congrArg HomotopyCategory.mk hP')) ≫
        homMk (((opEdge ef).map ιC).map gΔ) := by rw [heqMid]; simp only [Category.assoc]
    _ = homMk (ηK.component u₀) ≫
        (mapHomotopyCategory gΔ).map (eqToHom (congrArg HomotopyCategory.mk hP')) ≫
        homMk (((opEdge ef).map ιC).map gΔ) := by rw [h1']

private theorem ihom_counit_transpose_bijective {C : SSet.{u}} [C.Quasicategory]
    {mul : C ⊗ C ⟶ C}
    (ηop : AdjunctionUnitTransformation (opFunctor.map mul) (opFunctor.map (lift (𝟙 C) (𝟙 C))))
    (hηop : letI : (C ⊗ C).Quasicategory := quasicategory_tensor
      letI : (C ⊗ C).op.Quasicategory := quasicategory_op
      ηop.IsUnit) (K : SSet.{u}) (Z₁ Y₂ : K ⟶ C)
    (w : ((ihom K).obj C) _⦋0⦌)
    (hP_eq : ((ihom K).map mul).app (op ⦋0⦌) (diagramVertex (lift Z₁ Y₂)) =
      diagramVertex (lift Z₁ Y₂ ≫ mul))
    (hPairMul_eq : ((ihom K).map (lift (𝟙 C) (𝟙 C))).app (op ⦋0⦌)
        (diagramVertex (lift Z₁ Y₂ ≫ mul)) =
      diagramVertex (lift Z₁ Y₂ ≫ mul ≫ lift (𝟙 C) (𝟙 C))) :
    let Δ : C ⟶ C ⊗ C := lift (𝟙 C) (𝟙 C)
    let ε : SSet.Homotopy (mul ≫ lift (𝟙 C) (𝟙 C)) (𝟙 (C ⊗ C)) := ηop.opCounit
    let εK : DiagramEdge (lift Z₁ Y₂ ≫ mul ≫ Δ) (lift Z₁ Y₂) :=
      diagramEdgeOfCylinder (((lift Z₁ Y₂) ▷ Δ[1]) ≫ ε.h)
        (by rw [SSet.ι₀_comp_assoc, ε.h₀])
        (by rw [SSet.ι₁_comp_assoc, ε.h₁, Category.comp_id])
    Function.Bijective
      (fun f : HomotopyCategory.mk w ⟶ HomotopyCategory.mk (diagramVertex (lift Z₁ Y₂ ≫ mul)) ↦
        (mapHomotopyCategory ((ihom K).map Δ)).map f ≫
          eqToHom (congrArg HomotopyCategory.mk hPairMul_eq) ≫ homMk εK) := by
  intro Δ ε εK
  let vP : ((ihom K).obj C) _⦋0⦌ := diagramVertex (lift Z₁ Y₂ ≫ mul)
  let : (C ⊗ C).Quasicategory := quasicategory_tensor
  let : C.op.Quasicategory := quasicategory_op
  let : (C ⊗ C).op.Quasicategory := quasicategory_op
  let : ((ihom K.op).obj C.op).Quasicategory := functorSimplicialSet_quasicategory K.op C.op
  let : ((ihom K.op).obj (C ⊗ C).op).Quasicategory :=
    functorSimplicialSet_quasicategory K.op (C ⊗ C).op
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  let : ((ihom K).obj (C ⊗ C)).Quasicategory := functorSimplicialSet_quasicategory K (C ⊗ C)
  let FC := (ihom K).obj C
  let F2 := (ihom K).obj (C ⊗ C)
  let vPair : F2 _⦋0⦌ := diagramVertex (lift Z₁ Y₂)
  let ηK := whiskerIhomUnit ηop K.op
  have hηK : ηK.IsUnit := whiskerIhomUnit_isUnit ηop hηop K.op
  let ιC := ihomOpIso K C
  let ι2 := ihomOpIso K (C ⊗ C)
  let u₀ : ((ihom K.op).obj (C ⊗ C).op) _⦋0⦌ := ι2.hom.app (op ⦋0⦌) (opObjEquiv.symm vPair)
  let w₀ : ((ihom K.op).obj C.op) _⦋0⦌ := ιC.hom.app (op ⦋0⦌) (opObjEquiv.symm w)
  have hUnit := bijective_ordinaryUnit ηK hηK (HomotopyCategory.mk u₀) (HomotopyCategory.mk w₀)
  have hP' : ((ihom K.op).map (OpF.map mul)).app (op ⦋0⦌) u₀ =
      ιC.hom.app (op ⦋0⦌) (opObjEquiv.symm vP) := by
    have hnat := congrArg (fun k : F2.op ⟶ (ihom K.op).obj C.op ↦
      k.app (op ⦋0⦌) (opObjEquiv.symm vPair)) (ihomOpIso_naturality K mul).symm
    change ((ihom K.op).map (OpF.map mul)).app (op ⦋0⦌) u₀ =
      ιC.hom.app (op ⦋0⦌) (opObjEquiv.symm (((ihom K).map mul).app (op ⦋0⦌) vPair)) at hnat
    rwa [hP_eq] at hnat
  have hΔw : ι2.hom.app (op ⦋0⦌) (opObjEquiv.symm (((ihom K).map Δ).app (op ⦋0⦌) w)) =
      ((ihom K.op).map (OpF.map Δ)).app (op ⦋0⦌) w₀ :=
    congrArg (fun k : FC.op ⟶ (ihom K.op).obj (C ⊗ C).op ↦
      k.app (op ⦋0⦌) (opObjEquiv.symm w)) (ihomOpIso_naturality K Δ)
  have hSrcDom : (mapHomotopyCategory ιC.hom).obj (HomotopyCategory.mk (opObjEquiv.symm vP)) =
      HomotopyCategory.mk (((ihom K.op).map (OpF.map mul)).app (op ⦋0⦌) u₀) :=
    (mapHomotopyCategory_obj_mk ιC.hom _).trans (congrArg HomotopyCategory.mk hP'.symm)
  have hSrcCod : (mapHomotopyCategory ιC.hom).obj (HomotopyCategory.mk (opObjEquiv.symm w)) =
      HomotopyCategory.mk w₀ :=
    mapHomotopyCategory_obj_mk ιC.hom _
  let srcMap : (HomotopyCategory.mk w ⟶ HomotopyCategory.mk vP) →
      (HomotopyCategory.mk (((ihom K.op).map (OpF.map mul)).app (op ⦋0⦌) u₀) ⟶
        HomotopyCategory.mk w₀) :=
    fun f ↦
      eqToHom hSrcDom.symm ≫
        (mapHomotopyCategory ιC.hom).map (opHomEquiv FC w vP f) ≫
        eqToHom hSrcCod
  have hSrcBij : Function.Bijective srcMap :=
    (conj_eqToHom_bijective hSrcDom hSrcCod).comp
      ((mapHomotopyCategory_map_bijective ιC _ _).comp (opHomEquiv FC w vP).bijective)
  have hTgtDom : (mapHomotopyCategory ι2.hom).obj (HomotopyCategory.mk (opObjEquiv.symm vPair)) =
      HomotopyCategory.mk u₀ :=
    mapHomotopyCategory_obj_mk ι2.hom _
  have hTgtCod : (mapHomotopyCategory ι2.hom).obj
        (HomotopyCategory.mk (opObjEquiv.symm (((ihom K).map Δ).app (op ⦋0⦌) w))) =
      HomotopyCategory.mk (((ihom K.op).map (OpF.map Δ)).app (op ⦋0⦌) w₀) :=
    (mapHomotopyCategory_obj_mk ι2.hom _).trans (congrArg HomotopyCategory.mk hΔw)
  let tgtMap : (HomotopyCategory.mk (((ihom K).map Δ).app (op ⦋0⦌) w) ⟶
        HomotopyCategory.mk vPair) →
      (HomotopyCategory.mk u₀ ⟶
        HomotopyCategory.mk (((ihom K.op).map (OpF.map Δ)).app (op ⦋0⦌) w₀)) :=
    fun g ↦
      eqToHom hTgtDom.symm ≫
        (mapHomotopyCategory ι2.hom).map (opHomEquiv F2 _ vPair g) ≫
        eqToHom hTgtCod
  have hTgtBij : Function.Bijective tgtMap :=
    (conj_eqToHom_bijective hTgtDom hTgtCod).comp
      ((mapHomotopyCategory_map_bijective ι2 _ _).comp (opHomEquiv F2 _ vPair).bijective)
  rw [← hTgtBij.of_comp_iff']
  suffices heq : tgtMap ∘
      (fun f : HomotopyCategory.mk w ⟶ HomotopyCategory.mk vP ↦
        (mapHomotopyCategory ((ihom K).map Δ)).map f ≫
          eqToHom (congrArg HomotopyCategory.mk hPairMul_eq) ≫ homMk εK) =
      (fun g ↦ (ordinaryUnit ηK).app (HomotopyCategory.mk u₀) ≫
        (mapHomotopyCategory ((ihom K.op).map (OpF.map Δ))).map g) ∘ srcMap by
    rw [heq]
    exact hUnit.comp hSrcBij
  funext f
  exact op_counit_transpose_comm ηK ιC.hom ι2.hom (ihomOpIso_naturality K Δ) εK hPairMul_eq hP'
    (ihomOp_counit_edge_eq ηop K Z₁ Y₂) hSrcDom hSrcCod hTgtDom hTgtCod f

private theorem proj_pairMap_eq {FC F2 : SSet.{u}} [FC.Quasicategory]
    (fΔ : FC ⟶ F2) (prodH : F2 ⟶ FC ⊗ FC) (πFC : FC ⊗ FC ⟶ FC)
    (hcomp_id : fΔ ≫ prodH ≫ πFC = 𝟙 FC)
    {w vP vT : FC _⦋0⦌} {vPair vPairMul : F2 _⦋0⦌}
    (εK : F2.Edge vPairMul vPair) (p : FC.Edge vP vT)
    (hPairMul_eq : fΔ.app (op ⦋0⦌) vP = vPairMul)
    (hMap : ((εK.map prodH).map πFC).edge = p.edge)
    (uProd vProd : (FC ⊗ FC) _⦋0⦌)
    (hProdV : prodH.app (op ⦋0⦌) vPair = vProd)
    (hu_obj : (mapHomotopyCategory πFC).obj (HomotopyCategory.mk uProd) = HomotopyCategory.mk w)
    (hv_obj : (mapHomotopyCategory πFC).obj (HomotopyCategory.mk vProd) = HomotopyCategory.mk vT)
    (hProdU_obj : (mapHomotopyCategory prodH).obj (HomotopyCategory.mk (fΔ.app (op ⦋0⦌) w)) =
      HomotopyCategory.mk uProd)
    (hProdV_obj : (mapHomotopyCategory prodH).obj (HomotopyCategory.mk vPair) =
      HomotopyCategory.mk vProd)
    (f : HomotopyCategory.mk w ⟶ HomotopyCategory.mk vP) :
    eqToHom hu_obj.symm ≫
      (mapHomotopyCategory πFC).map
        (eqToHom hProdU_obj.symm ≫
          (mapHomotopyCategory prodH).map
            ((mapHomotopyCategory fΔ).map f ≫
              eqToHom (congrArg HomotopyCategory.mk hPairMul_eq) ≫ homMk εK) ≫
          eqToHom hProdV_obj) ≫
      eqToHom hv_obj =
    f ≫ homMk p := by
  obtain ⟨ef, rfl⟩ := exists_edge_of_homotopyCategory_hom f
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    Functor.map_comp, Functor.map_comp, mapHomotopyCategory_map_homMk,
    mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk,
    mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk,
    eqToHom_map, eqToHom_map, eqToHom_map, eqToHom_map]
  have hsrc_w : πFC.app (op ⦋0⦌) (prodH.app (op ⦋0⦌) (fΔ.app (op ⦋0⦌) w)) = w := by
    change (fΔ ≫ prodH ≫ πFC).app (op ⦋0⦌) w = w
    rw [hcomp_id]; rfl
  have hsrc_vP : πFC.app (op ⦋0⦌) (prodH.app (op ⦋0⦌) (fΔ.app (op ⦋0⦌) vP)) = vP := by
    change (fΔ ≫ prodH ≫ πFC).app (op ⦋0⦌) vP = vP
    rw [hcomp_id]; rfl
  have hsrc_vPairMul : πFC.app (op ⦋0⦌) (prodH.app (op ⦋0⦌) vPairMul) = vP := by
    rw [← hPairMul_eq]; exact hsrc_vP
  have htgt_vPair : πFC.app (op ⦋0⦌) (prodH.app (op ⦋0⦌) vPair) = vT := by
    have hv : πFC.app (op ⦋0⦌) vProd = vT :=
      congrArg HomotopyCategory.objEquiv
        ((mapHomotopyCategory_obj_mk πFC vProd).symm.trans hv_obj)
    rw [hProdV, hv]
  have hheq_ef : HEq (homMk (((ef.map fΔ).map prodH).map πFC)) (homMk ef) := by
    apply homMk_heq _ _ hsrc_w hsrc_vP
    change (fΔ ≫ prodH ≫ πFC).app (op ⦋1⦌) ef.edge = ef.edge
    rw [hcomp_id]; rfl
  have hheq_ε : HEq (homMk ((εK.map prodH).map πFC)) (homMk p) :=
    homMk_heq _ _ hsrc_vPairMul htgt_vPair hMap
  have he1 := conj_eqToHom_of_heq (congrArg HomotopyCategory.mk hsrc_w)
    (congrArg HomotopyCategory.mk hsrc_vP) hheq_ef
  have he2 := conj_eqToHom_of_heq (congrArg HomotopyCategory.mk hsrc_vPairMul)
    (congrArg HomotopyCategory.mk htgt_vPair) hheq_ε
  let hMidEq := congrArg (mapHomotopyCategory πFC).obj
    (congrArg (mapHomotopyCategory prodH).obj (congrArg HomotopyCategory.mk hPairMul_eq))
  calc eqToHom hu_obj.symm ≫
        (eqToHom (congrArg (mapHomotopyCategory πFC).obj hProdU_obj.symm) ≫
          (homMk (((ef.map fΔ).map prodH).map πFC) ≫
            eqToHom hMidEq ≫ homMk ((εK.map prodH).map πFC)) ≫
          eqToHom (congrArg (mapHomotopyCategory πFC).obj hProdV_obj)) ≫
        eqToHom hv_obj
      = (eqToHom hu_obj.symm ≫
          eqToHom (congrArg (mapHomotopyCategory πFC).obj hProdU_obj.symm)) ≫
        homMk (((ef.map fΔ).map prodH).map πFC) ≫
        eqToHom hMidEq ≫
        (homMk ((εK.map prodH).map πFC) ≫
          (eqToHom (congrArg (mapHomotopyCategory πFC).obj hProdV_obj) ≫
            eqToHom hv_obj)) := by simp only [Category.assoc]
    _ = eqToHom (congrArg HomotopyCategory.mk hsrc_w).symm ≫
        homMk (((ef.map fΔ).map prodH).map πFC) ≫
        eqToHom hMidEq ≫
        (homMk ((εK.map prodH).map πFC) ≫ eqToHom (congrArg HomotopyCategory.mk htgt_vPair)) := by
      simp only [eqToHom_trans]
    _ = eqToHom (congrArg HomotopyCategory.mk hsrc_w).symm ≫
        homMk (((ef.map fΔ).map prodH).map πFC) ≫
        (eqToHom hMidEq ≫ eqToHom (congrArg HomotopyCategory.mk hsrc_vPairMul)) ≫ homMk p := by
      rw [he2]; simp only [Category.assoc]
    _ = eqToHom (congrArg HomotopyCategory.mk hsrc_w).symm ≫
        (homMk (((ef.map fΔ).map prodH).map πFC) ≫
          eqToHom (congrArg HomotopyCategory.mk hsrc_vP)) ≫ homMk p := by
      simp only [eqToHom_trans, Category.assoc]
    _ = (eqToHom (congrArg HomotopyCategory.mk hsrc_w).symm ≫
          eqToHom (congrArg HomotopyCategory.mk hsrc_w)) ≫ homMk ef ≫ homMk p := by
      rw [he1]; simp only [Category.assoc]
    _ = homMk ef ≫ homMk p := by rw [eqToHom_trans, eqToHom_refl, Category.id_comp]

private def isLimit_whiskeredProjections_of_opUnit {C : SSet.{u}} [C.Quasicategory]
    {mul : C ⊗ C ⟶ C}
    (ηop : AdjunctionUnitTransformation (opFunctor.map mul) (opFunctor.map (lift (𝟙 C) (𝟙 C))))
    (hηop : letI : (C ⊗ C).Quasicategory := quasicategory_tensor
      letI : (C ⊗ C).op.Quasicategory := quasicategory_op
      ηop.IsUnit) (K : SSet.{u}) (Z₁ Y₂ : K ⟶ C) :
    let cm := cartesianMultiplicationOfOpUnit ηop hηop
    let p₁ : DiagramEdge (lift Z₁ Y₂ ≫ mul) Z₁ :=
      diagramEdgeOfCylinder (((lift Z₁ Y₂) ▷ Δ[1]) ≫ diagramEdgeCylinder cm.fstProj)
        (by rw [SSet.ι₀_comp_assoc, diagramEdgeCylinder_ι₀])
        (by rw [SSet.ι₁_comp_assoc, diagramEdgeCylinder_ι₁, lift_fst])
    let p₂ : DiagramEdge (lift Z₁ Y₂ ≫ mul) Y₂ :=
      diagramEdgeOfCylinder (((lift Z₁ Y₂) ▷ Δ[1]) ≫ diagramEdgeCylinder cm.sndProj)
        (by rw [SSet.ι₀_comp_assoc, diagramEdgeCylinder_ι₀])
        (by rw [SSet.ι₁_comp_assoc, diagramEdgeCylinder_ι₁, lift_snd])
    IsLimit (BinaryFan.mk (homMk p₁) (homMk p₂)) := by
  intro cm p₁ p₂
  let Δ := lift (𝟙 C) (𝟙 C)
  let FC := (ihom K).obj C
  let F2 := (ihom K).obj (C ⊗ C)
  let : (C ⊗ C).Quasicategory := quasicategory_tensor
  let : C.op.Quasicategory := quasicategory_op
  let : (C ⊗ C).op.Quasicategory := quasicategory_op
  let : FC.Quasicategory := functorSimplicialSet_quasicategory K C
  let : F2.Quasicategory := functorSimplicialSet_quasicategory K (C ⊗ C)
  let : FC.op.Quasicategory := quasicategory_op
  let : F2.op.Quasicategory := quasicategory_op
  let : ((ihom K.op).obj C.op).Quasicategory := functorSimplicialSet_quasicategory K.op C.op
  let : ((ihom K.op).obj (C ⊗ C).op).Quasicategory :=
    functorSimplicialSet_quasicategory K.op (C ⊗ C).op
  let ηK := whiskerIhomUnit ηop K.op
  have hηK : ηK.IsUnit := whiskerIhomUnit_isUnit ηop hηop K.op
  let ε := ηop.opCounit
  let εK : DiagramEdge (lift Z₁ Y₂ ≫ mul ≫ Δ) (lift Z₁ Y₂) :=
    diagramEdgeOfCylinder (((lift Z₁ Y₂) ▷ Δ[1]) ≫ ε.h)
      (by rw [SSet.ι₀_comp_assoc, ε.h₀])
      (by rw [SSet.ι₁_comp_assoc, ε.h₁, Category.comp_id])
  let vZ₁ : FC _⦋0⦌ := diagramVertex Z₁
  let vY₂ : FC _⦋0⦌ := diagramVertex Y₂
  let vP : FC _⦋0⦌ := diagramVertex (lift Z₁ Y₂ ≫ mul)
  let vPair : F2 _⦋0⦌ := diagramVertex (lift Z₁ Y₂)
  let vPairMul : F2 _⦋0⦌ := diagramVertex (lift Z₁ Y₂ ≫ mul ≫ Δ)
  have hP_eq : ((ihom K).map mul).app (op ⦋0⦌) vPair = vP := by
    apply SSet.yonedaEquiv.symm.injective
    apply uncurry_injective
    have h1 : SSet.yonedaEquiv.symm (((ihom K).map mul).app (op ⦋0⦌) vPair) =
        SSet.yonedaEquiv.symm vPair ≫ (ihom K).map mul := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [h1, uncurry_natural_right, uncurry_diagramVertex, uncurry_diagramVertex, Category.assoc]
  have hPairMul_eq : ((ihom K).map Δ).app (op ⦋0⦌) vP = vPairMul := by
    apply SSet.yonedaEquiv.symm.injective
    apply uncurry_injective
    have h1 : SSet.yonedaEquiv.symm (((ihom K).map Δ).app (op ⦋0⦌) vP) =
        SSet.yonedaEquiv.symm vP ≫ (ihom K).map Δ := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [h1, uncurry_natural_right, uncurry_diagramVertex, uncurry_diagramVertex,
      Category.assoc, Category.assoc]
  have hFst_map : (εK.map ((ihom K).map (fst C C))).edge = p₁.edge := by
    apply SSet.yonedaEquiv.symm.injective
    apply uncurry_injective
    rw [SSet.Edge.map_edge]
    have h1 : SSet.yonedaEquiv.symm (((ihom K).map (fst C C)).app (op ⦋1⦌) εK.edge) =
        SSet.yonedaEquiv.symm εK.edge ≫ (ihom K).map (fst C C) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [h1, uncurry_natural_right]
    change uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry _))) ≫ fst C C =
      uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry _)))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, uncurry_curry, uncurry_curry]
    have hc : diagramEdgeCylinder cm.fstProj = ε.h ≫ fst C C := by
      dsimp only [cm, cartesianMultiplicationOfOpUnit]
      exact diagramEdgeCylinder_ofCylinder _ _ _
    rw [hc, Category.assoc]
  have hSnd_map : (εK.map ((ihom K).map (snd C C))).edge = p₂.edge := by
    apply SSet.yonedaEquiv.symm.injective
    apply uncurry_injective
    rw [SSet.Edge.map_edge]
    have h1 : SSet.yonedaEquiv.symm (((ihom K).map (snd C C)).app (op ⦋1⦌) εK.edge) =
        SSet.yonedaEquiv.symm εK.edge ≫ (ihom K).map (snd C C) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [h1, uncurry_natural_right]
    change uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry _))) ≫ snd C C =
      uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry _)))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, uncurry_curry, uncurry_curry]
    have hc : diagramEdgeCylinder cm.sndProj = ε.h ≫ snd C C := by
      dsimp only [cm, cartesianMultiplicationOfOpUnit]
      exact diagramEdgeCylinder_ofCylinder _ _ _
    rw [hc, Category.assoc]
  suffices hbij : ∀ W : FC.HomotopyCategory,
      Function.Bijective (fun f : W ⟶ HomotopyCategory.mk vP ↦
        (f ≫ homMk p₁, f ≫ homMk p₂)) by
    refine BinaryFan.isLimitMk
      (fun s ↦ ((hbij s.pt).2 (s.fst, s.snd)).choose)
      (fun s ↦ congrArg Prod.fst (((hbij s.pt).2 (s.fst, s.snd)).choose_spec))
      (fun s ↦ congrArg Prod.snd (((hbij s.pt).2 (s.fst, s.snd)).choose_spec))
      (fun s m h₁ h₂ ↦ (hbij s.pt).1
        ((Prod.ext h₁ h₂).trans (((hbij s.pt).2 (s.fst, s.snd)).choose_spec).symm))
  intro W
  induction W using HomotopyCategory.rec with
  | mk w =>
    have hMidBij : Function.Bijective
        (fun f : HomotopyCategory.mk w ⟶ HomotopyCategory.mk vP ↦
          (mapHomotopyCategory ((ihom K).map Δ)).map f ≫
            eqToHom (congrArg HomotopyCategory.mk hPairMul_eq) ≫ homMk εK) :=
      ihom_counit_transpose_bijective ηop hηop K Z₁ Y₂ w hP_eq hPairMul_eq
    -- Compose with the product-hom bijection on `F2 ≅ FC ⊗ FC`
    let prodI := ihomProdIso K C
    let uProd : (FC ⊗ FC) _⦋0⦌ := (w, w)
    let vProd : (FC ⊗ FC) _⦋0⦌ := (vZ₁, vY₂)
    have hProdU : prodI.hom.app (op ⦋0⦌) (((ihom K).map Δ).app (op ⦋0⦌) w) = uProd := by
      apply Prod.ext
      · change ((ihom K).map Δ ≫ (ihom K).map (fst C C)).app (op ⦋0⦌) w = w
        rw [← Functor.map_comp, lift_fst, CategoryTheory.Functor.map_id]; rfl
      · change ((ihom K).map Δ ≫ (ihom K).map (snd C C)).app (op ⦋0⦌) w = w
        rw [← Functor.map_comp, lift_snd, CategoryTheory.Functor.map_id]; rfl
    have hProdV : prodI.hom.app (op ⦋0⦌) vPair = vProd := by
      apply Prod.ext
      · apply SSet.yonedaEquiv.symm.injective; apply uncurry_injective
        change uncurry (SSet.yonedaEquiv.symm (((ihom K).map (fst C C)).app (op ⦋0⦌) vPair)) = _
        have h1 : SSet.yonedaEquiv.symm (((ihom K).map (fst C C)).app (op ⦋0⦌) vPair) =
            SSet.yonedaEquiv.symm vPair ≫ (ihom K).map (fst C C) := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rw [h1, uncurry_natural_right, uncurry_diagramVertex, uncurry_diagramVertex,
          Category.assoc, lift_fst]
      · apply SSet.yonedaEquiv.symm.injective; apply uncurry_injective
        change uncurry (SSet.yonedaEquiv.symm (((ihom K).map (snd C C)).app (op ⦋0⦌) vPair)) = _
        have h1 : SSet.yonedaEquiv.symm (((ihom K).map (snd C C)).app (op ⦋0⦌) vPair) =
            SSet.yonedaEquiv.symm vPair ≫ (ihom K).map (snd C C) := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rw [h1, uncurry_natural_right, uncurry_diagramVertex, uncurry_diagramVertex,
          Category.assoc, lift_snd]
    have hProdU_obj : (mapHomotopyCategory prodI.hom).obj
          (HomotopyCategory.mk (((ihom K).map Δ).app (op ⦋0⦌) w)) =
        HomotopyCategory.mk uProd :=
      (mapHomotopyCategory_obj_mk prodI.hom _).trans (congrArg HomotopyCategory.mk hProdU)
    have hProdV_obj : (mapHomotopyCategory prodI.hom).obj (HomotopyCategory.mk vPair) =
        HomotopyCategory.mk vProd :=
      (mapHomotopyCategory_obj_mk prodI.hom _).trans (congrArg HomotopyCategory.mk hProdV)
    let pairMap : (HomotopyCategory.mk (((ihom K).map Δ).app (op ⦋0⦌) w) ⟶
          HomotopyCategory.mk vPair) →
        (HomotopyCategory.mk uProd ⟶ HomotopyCategory.mk vProd) :=
      fun g ↦
        eqToHom hProdU_obj.symm ≫
          (mapHomotopyCategory prodI.hom).map g ≫
          eqToHom hProdV_obj
    have hPairBij : Function.Bijective pairMap :=
      (conj_eqToHom_bijective hProdU_obj hProdV_obj).comp
        (mapHomotopyCategory_map_bijective prodI _ _)
    have hCompBij : Function.Bijective
        (fun f : HomotopyCategory.mk w ⟶ HomotopyCategory.mk vP ↦
          ((mapHomotopyCategory (fst FC FC)).map (pairMap ((mapHomotopyCategory ((ihom K).map Δ)).map f ≫
              eqToHom (congrArg HomotopyCategory.mk hPairMul_eq) ≫ homMk εK)),
           (mapHomotopyCategory (snd FC FC)).map (pairMap ((mapHomotopyCategory ((ihom K).map Δ)).map f ≫
              eqToHom (congrArg HomotopyCategory.mk hPairMul_eq) ≫ homMk εK)))) :=
      ((prodHom_bijective uProd vProd).comp hPairBij).comp hMidBij
    suffices hfun :
        (fun f : HomotopyCategory.mk w ⟶ HomotopyCategory.mk vP ↦ (f ≫ homMk p₁, f ≫ homMk p₂)) =
        (fun f : HomotopyCategory.mk w ⟶ HomotopyCategory.mk vP ↦
          ((mapHomotopyCategory (fst FC FC)).map (pairMap ((mapHomotopyCategory ((ihom K).map Δ)).map f ≫
              eqToHom (congrArg HomotopyCategory.mk hPairMul_eq) ≫ homMk εK)),
           (mapHomotopyCategory (snd FC FC)).map (pairMap ((mapHomotopyCategory ((ihom K).map Δ)).map f ≫
              eqToHom (congrArg HomotopyCategory.mk hPairMul_eq) ≫ homMk εK)))) by
      rwa [hfun]
    funext f
    have hcomp1 : (ihom K).map Δ ≫ prodI.hom ≫ fst FC FC = 𝟙 FC := by
      rw [show prodI.hom ≫ fst FC FC = (ihom K).map (fst C C) from lift_fst _ _,
        ← Functor.map_comp, lift_fst, CategoryTheory.Functor.map_id]
    have hcomp2 : (ihom K).map Δ ≫ prodI.hom ≫ snd FC FC = 𝟙 FC := by
      rw [show prodI.hom ≫ snd FC FC = (ihom K).map (snd C C) from lift_snd _ _,
        ← Functor.map_comp, lift_snd, CategoryTheory.Functor.map_id]
    have hF1 : (mapHomotopyCategory (fst FC FC)).map (pairMap ((mapHomotopyCategory ((ihom K).map Δ)).map f ≫
          eqToHom (congrArg HomotopyCategory.mk hPairMul_eq) ≫ homMk εK)) =
        f ≫ homMk p₁ := by
      have h := proj_pairMap_eq ((ihom K).map Δ) prodI.hom (fst FC FC) hcomp1 εK p₁ hPairMul_eq
        (by
          change (prodI.hom ≫ fst FC FC).app (op ⦋1⦌) εK.edge = p₁.edge
          rw [show prodI.hom ≫ fst FC FC = (ihom K).map (fst C C) from lift_fst _ _]
          exact hFst_map)
        uProd vProd hProdV rfl rfl hProdU_obj hProdV_obj f
      dsimp only [pairMap]
      simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h
    have hF2 : (mapHomotopyCategory (snd FC FC)).map (pairMap ((mapHomotopyCategory ((ihom K).map Δ)).map f ≫
          eqToHom (congrArg HomotopyCategory.mk hPairMul_eq) ≫ homMk εK)) =
        f ≫ homMk p₂ := by
      have h := proj_pairMap_eq ((ihom K).map Δ) prodI.hom (snd FC FC) hcomp2 εK p₂ hPairMul_eq
        (by
          change (prodI.hom ≫ snd FC FC).app (op ⦋1⦌) εK.edge = p₂.edge
          rw [show prodI.hom ≫ snd FC FC = (ihom K).map (snd C C) from lift_snd _ _]
          exact hSnd_map)
        uProd vProd hProdV rfl rfl hProdU_obj hProdV_obj f
      dsimp only [pairMap]
      simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h
    exact Prod.ext hF1.symm hF2.symm

/-- Given any right adjoint `mul : C ⊗ C ⟶ C` to the diagonal `lift (𝟙 C) (𝟙 C)`,
there exists a `CartesianMultiplication mul` whose whiskered projections form a
binary product in the diagram homotopy category for every `ModelDiagram`, yielding
a compatible `ProductComparison d r mul`. -/
theorem exists_cartesianProductComparison_of_diagonalAdjunction
    {A : Type u} [PartialOrder A] {M : Type v} [Category.{w} M]
    {C : SSet.{max u v w b}} [C.Quasicategory] {mul : C ⊗ C ⟶ C}
    (h : IsQuasicategoryLeftAdjoint (lift (𝟙 C) (𝟙 C)) mul)
    (d : ModelDiagram A M) (r : ModelNerve.{v,w,max u b} M ⟶ C) :
    ∃ (cm : CartesianMultiplication mul) (p : ProductComparison.{u,v,w,b} d r mul),
      p.firstProjection = CartesianMultiplication.diagramFirstProjection.{u,v,w,b} cm d r ∧
      p.secondProjection = CartesianMultiplication.diagramSecondProjection.{u,v,w,b} cm d r := by
  let : (C ⊗ C).Quasicategory := quasicategory_tensor
  let : C.op.Quasicategory := quasicategory_op
  let : (C ⊗ C).op.Quasicategory := quasicategory_op
  obtain ⟨ηop, hηop⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 h.op
  let cm := cartesianMultiplicationOfOpUnit ηop hηop
  have hlim := isLimit_whiskeredProjections_of_opUnit ηop hηop
    (nerve (Index (Raised.{u,max v w b} A)))
    (nerveMap (first (A := Raised.{u,max v w b} A)) ≫ ModelDiagram.realizedZ.{u,v,w,b} d r)
    (nerveMap (second (A := Raised.{u,max v w b} A)) ≫ ModelDiagram.realizedY.{u,v,w,b} d r)
  obtain ⟨p, h1, h2⟩ := cm.exists_productComparison_of_diagramIsLimit d r hlim
  exact ⟨cm, p, h1, h2⟩

/-- Full realized original mate limit transfer from a diagonal adjunction `Δ ⊣ mul`:
discharges `CartesianProductInterchange mul`, `ProductComparison d r mul`,
pointwise invertibility `hp`, `CartesianAt`, and `diagonalTest` bijectivity
simultaneously. -/
theorem isLimitDiagram_realizedZ_of_diagonalAdjunction
    {A : Type u} [PartialOrder A] [OrderTop A]
    {M : Type v} [Category.{w} M] [ModelCategory M]
    {C : SSet.{max u v w b}} [C.Quasicategory]
    {d : ModelDiagram A M} {r : ModelNerve.{v,w,max u b} M ⟶ C}
    {mul : C ⊗ C ⟶ C}
    (h : IsQuasicategoryLeftAdjoint (lift (𝟙 C) (𝟙 C)) mul)
    [hR : (realizationFunctor.{v,w,max u b} r).IsLocalization (weakEquivalences M)]
    (hprod : ∀ i : Index A, PresentsHomotopyProduct (d.fst.app i) (d.snd.app i))
    (hw : ∀ a : A, LocalizedWeakExponential
      (d.fst.app (diagonal a)) (d.snd.app (diagonal a)) (d.eval.app (diagonal a)))
    (hExp : ∀ a : C _⦋0⦌, ∃ g : C ⟶ C, IsQuasicategoryLeftAdjoint (lift (𝟙 C) (SSet.const a) ≫ mul) g)
    (hy : IsColimitDiagram (topChart.{u,max v w b} ≫ ModelDiagram.realizedY.{u,v,w,b} d r)) :
    IsLimitDiagram (topChartOp.{u,max v w b} ≫ ModelDiagram.realizedZ.{u,v,w,b} d r) := by
  obtain ⟨c⟩ := exists_cartesianProductInterchange_of_diagonalAdjunction h
  obtain ⟨P⟩ := exists_productAdjointFamily mul hExp
  obtain ⟨cm, p, h1, h2⟩ := exists_cartesianProductComparison_of_diagonalAdjunction.{u,v,w,b} h d r
  have hfst : ∀ j, homMk (DiagramEdge.component p.firstProjection j) =
      homMk (DiagramEdge.component (CartesianMultiplication.diagramFirstProjection.{u,v,w,b} cm d r) j) := by
    intro j; rw [h1]
  have hsnd : ∀ j, homMk (DiagramEdge.component p.secondProjection j) =
      homMk (DiagramEdge.component (CartesianMultiplication.diagramSecondProjection.{u,v,w,b} cm d r) j) := by
    intro j; rw [h2]
  let hp := fun j ↦ CartesianMultiplication.isIso_comparison.{u,v,w,b} cm p j (hfst j) (hsnd j) (hprod _)
  exact p.isLimitDiagram_realizedZ_of_interchange hp P c
    (cm.diagonalEquivalences p hfst hsnd hprod P hw) hy

end DiagramProductComparison

end

end HigherToposTheory.WeakExponentialLimit