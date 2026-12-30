module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.GeneralSymmetricUnit
import all HigherToposTheory.Chapter4.WeakExponentialLimit.GeneralSymmetricUnit
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.PairedUnits
import LeanFormalizations.Quasicategories.FinalObjects
import LeanFormalizations.Quasicategories.SectionSpaceRestriction
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions

/-!
# Comparing the two opposed paired families

The chosen original paired family gives two opposite families on `C.op`.
The opposite of its right family is a family of left adjoints. The opposite
of its multiplication is a family of right adjoints. Both lift through the
paired adjunctions of `C.op` with strict equality on the entire original
parameter.

A coherent comparison on either endpoint of the paired span is transported
to the whole paired family, and hence to the other endpoint and to the
unit families. The comparison is a property of the original family and does
not depend on the chosen lift.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed MorphismProperty
open Opposite SSet
open HigherToposTheory.AdjointFunctorCategories LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

set_option backward.isDefEq.respectTransparency false

section PairedHomotopy

variable {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

private theorem rlp_ihom_map (A : SSet.{u}) {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : (monomorphisms SSet.{u}).rlp f) :
    (monomorphisms SSet.{u}).rlp ((ihom A).map f) := by
  intro P Q i hi
  let : Mono i := hi
  apply ((ihom.adjunction A).hasLiftingProperty_iff i f).1
  exact hf _ ((tensorLeft A).map_mono i)

private theorem uncurry_diagramPoint {V W : SSet.{u}} (f : V ⟶ W) :
    uncurry (functionSpaceDiagramPoint f) = fst V Δ[0] ≫ f := by
  have h : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  simpa only [h, Category.id_comp] using uncurry_functionSpaceDiagramPoint f Δ[0]

private theorem coherentEndpoint_eq (V : SSet.{u}) (x : coherentIso.{u} _⦋0⦌) :
    coherentEndpoint V x =
      lift (𝟙 V) (stdSimplex.isTerminalObj₀.from V) ≫ (V ◁ (SSet.const x : Δ[0] ⟶ coherentIso)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [coherentEndpoint]
  · simp [coherentEndpoint, SSet.comp_const]

private theorem coherentEndpoint_uncurry {V W : SSet.{u}} (x : coherentIso.{u} _⦋0⦌)
    (l : coherentIso.{u} ⟶ (ihom V).obj W) (f : V ⟶ W)
    (h : (SSet.const x : Δ[0] ⟶ coherentIso) ≫ l = functionSpaceDiagramPoint f) :
    coherentEndpoint V x ≫ uncurry l = f := by
  rw [coherentEndpoint_eq, Category.assoc, ← uncurry_natural_left, h, uncurry_diagramPoint,
    ← Category.assoc, lift_fst, Category.id_comp]

private theorem diagramPoint_ext {V W : SSet.{u}} {g h : (Δ[0] : SSet.{u}) ⟶ (ihom V).obj W}
    (e : uncurry g = uncurry h) : g = h := by
  simpa only [curry_uncurry] using congrArg curry e

private theorem forwardEdge_δ_one :
    stdSimplex.δ (1 : Fin 2) ≫ (SSet.yonedaEquiv.symm coherentIso.hom.edge :
      (Δ[1] : SSet.{u}) ⟶ coherentIso.{u}) = SSet.const coherentIso.x₀ := by
  rw [coherentIso.hom.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]

private theorem forwardEdge_δ_zero :
    stdSimplex.δ (0 : Fin 2) ≫ (SSet.yonedaEquiv.symm coherentIso.hom.edge :
      (Δ[1] : SSet.{u}) ⟶ coherentIso.{u}) = SSet.const coherentIso.x₁ := by
  rw [coherentIso.hom.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]

/-- A coherent equivalence between the left endpoints of two paired maps
lifts to a coherent equivalence of the entire paired maps. The lift keeps
both prescribed paired maps at its two ends. -/
theorem exists_pairedHomotopy_of_leftHomotopy (q q' : K ⟶ Paired C D)
    (H : K ⊗ coherentIso.{u} ⟶ (FunLeft C D : SSet))
    (h₀ : coherentEndpoint K coherentIso.x₀ ≫ H = q ≫ leftEndpoint C D)
    (h₁ : coherentEndpoint K coherentIso.x₁ ≫ H = q' ≫ leftEndpoint C D) :
    ∃ G : K ⊗ coherentIso.{u} ⟶ Paired C D,
      G ≫ leftEndpoint C D = H ∧ coherentEndpoint K coherentIso.x₀ ≫ G = q ∧
        coherentEndpoint K coherentIso.x₁ ≫ G = q' := by
  let i : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} := SSet.yonedaEquiv.symm coherentIso.hom.edge
  have : Mono i := anodyneExtensions_le_monomorphisms _ anodyneExtensions_coherentIso_forwardEdge
  let j := (boundary 1).ι ≫ i
  let v₀ := functionSpaceDiagramPoint q
  let v₁ := functionSpaceDiagramPoint q'
  let b := boundaryOneOfVertices (SSet.yonedaEquiv v₀) (SSet.yonedaEquiv v₁)
  have hb (k : Fin 2) : SSet.boundary.ι k ≫ b = if k = 0 then v₁ else v₀ :=
    boundaryOneOfVertices_face v₀ v₁ k
  have hEnd (x : coherentIso.{u} _⦋0⦌) (r : K ⟶ Paired C D)
      (hr : coherentEndpoint K x ≫ H = r ≫ leftEndpoint C D) :
      functionSpaceDiagramPoint r ≫ (ihom K).map (leftEndpoint C D) =
        (SSet.const x : Δ[0] ⟶ coherentIso) ≫ curry H := by
    apply diagramPoint_ext
    rw [uncurry_natural_right, uncurry_diagramPoint, uncurry_natural_left, uncurry_curry,
      Category.assoc, ← hr, ← Category.assoc]
    congr 1
  let sq : CommSq b j ((ihom K).map (leftEndpoint C D)) (curry H) := ⟨by
    apply boundary.hom_ext
    intro k
    fin_cases k
    · change SSet.boundary.ι (0 : Fin 2) ≫ b ≫ _ =
        SSet.boundary.ι (0 : Fin 2) ≫ (boundary 1).ι ≫ i ≫ curry H
      rw [← Category.assoc, hb, ← Category.assoc, boundary.ι_ι, ← Category.assoc,
        forwardEdge_δ_zero]
      exact hEnd _ q' h₁
    · change SSet.boundary.ι (1 : Fin 2) ≫ b ≫ _ =
        SSet.boundary.ι (1 : Fin 2) ≫ (boundary 1).ι ≫ i ≫ curry H
      rw [← Category.assoc, hb, ← Category.assoc, boundary.ι_ι, ← Category.assoc,
        forwardEdge_δ_one]
      exact hEnd _ q h₀⟩
  have hLift := rlp_ihom_map K (TwistedAttachment.endpointFibrations (C := C) (D := D)).1
  obtain ⟨l⟩ := ((hLift j (monomorphisms.infer_property _)).sq_hasLift sq).exists_lift
  have hl (k : Fin 2) : SSet.boundary.ι k ≫ (boundary 1).ι ≫ i ≫ l.l = if k = 0 then v₁ else v₀ := by
    rw [← hb k]
    simpa only [j, Category.assoc] using congrArg (SSet.boundary.ι k ≫ ·) l.fac_left
  refine ⟨uncurry l.l, ?_, ?_, ?_⟩
  · rw [← uncurry_natural_right, l.fac_right, uncurry_curry]
  · apply coherentEndpoint_uncurry
    have h := hl 1
    rw [← Category.assoc, ← Category.assoc, boundary.ι_ι, forwardEdge_δ_one] at h
    exact h
  · apply coherentEndpoint_uncurry
    have h := hl 0
    rw [← Category.assoc, ← Category.assoc, boundary.ι_ι, forwardEdge_δ_zero] at h
    exact h

/-- The right endpoint of a coherently equivalent pair of paired maps. -/
theorem exists_rightHomotopy_of_leftHomotopy (q q' : K ⟶ Paired C D)
    (H : K ⊗ coherentIso.{u} ⟶ (FunLeft C D : SSet))
    (h₀ : coherentEndpoint K coherentIso.x₀ ≫ H = q ≫ leftEndpoint C D)
    (h₁ : coherentEndpoint K coherentIso.x₁ ≫ H = q' ≫ leftEndpoint C D) :
    ∃ H' : K ⊗ coherentIso.{u} ⟶ (FunRight D C : SSet).op,
      coherentEndpoint K coherentIso.x₀ ≫ H' = q ≫ rightEndpoint C D ∧
        coherentEndpoint K coherentIso.x₁ ≫ H' = q' ≫ rightEndpoint C D := by
  obtain ⟨G, -, hG₀, hG₁⟩ := exists_pairedHomotopy_of_leftHomotopy q q' H h₀ h₁
  exact ⟨G ≫ rightEndpoint C D, by rw [← Category.assoc, hG₀], by rw [← Category.assoc, hG₁]⟩

/-- Symmetrically, a coherent equivalence of right endpoints lifts to the
entire paired maps. -/
theorem exists_pairedHomotopy_of_rightHomotopy (q q' : K ⟶ Paired C D)
    (H : K ⊗ coherentIso.{u} ⟶ (FunRight D C : SSet).op)
    (h₀ : coherentEndpoint K coherentIso.x₀ ≫ H = q ≫ rightEndpoint C D)
    (h₁ : coherentEndpoint K coherentIso.x₁ ≫ H = q' ≫ rightEndpoint C D) :
    ∃ G : K ⊗ coherentIso.{u} ⟶ Paired C D,
      G ≫ rightEndpoint C D = H ∧ coherentEndpoint K coherentIso.x₀ ≫ G = q ∧
        coherentEndpoint K coherentIso.x₁ ≫ G = q' := by
  let i : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} := SSet.yonedaEquiv.symm coherentIso.hom.edge
  have : Mono i := anodyneExtensions_le_monomorphisms _ anodyneExtensions_coherentIso_forwardEdge
  let j := (boundary 1).ι ≫ i
  let v₀ := functionSpaceDiagramPoint q
  let v₁ := functionSpaceDiagramPoint q'
  let b := boundaryOneOfVertices (SSet.yonedaEquiv v₀) (SSet.yonedaEquiv v₁)
  have hb (k : Fin 2) : SSet.boundary.ι k ≫ b = if k = 0 then v₁ else v₀ :=
    boundaryOneOfVertices_face v₀ v₁ k
  have hEnd (x : coherentIso.{u} _⦋0⦌) (r : K ⟶ Paired C D)
      (hr : coherentEndpoint K x ≫ H = r ≫ rightEndpoint C D) :
      functionSpaceDiagramPoint r ≫ (ihom K).map (rightEndpoint C D) =
        (SSet.const x : Δ[0] ⟶ coherentIso) ≫ curry H := by
    apply diagramPoint_ext
    rw [uncurry_natural_right, uncurry_diagramPoint, uncurry_natural_left, uncurry_curry,
      Category.assoc, ← hr, ← Category.assoc]
    congr 1
  let sq : CommSq b j ((ihom K).map (rightEndpoint C D)) (curry H) := ⟨by
    apply boundary.hom_ext
    intro k
    fin_cases k
    · change SSet.boundary.ι (0 : Fin 2) ≫ b ≫ _ =
        SSet.boundary.ι (0 : Fin 2) ≫ (boundary 1).ι ≫ i ≫ curry H
      rw [← Category.assoc, hb, ← Category.assoc, boundary.ι_ι, ← Category.assoc,
        forwardEdge_δ_zero]
      exact hEnd _ q' h₁
    · change SSet.boundary.ι (1 : Fin 2) ≫ b ≫ _ =
        SSet.boundary.ι (1 : Fin 2) ≫ (boundary 1).ι ≫ i ≫ curry H
      rw [← Category.assoc, hb, ← Category.assoc, boundary.ι_ι, ← Category.assoc,
        forwardEdge_δ_one]
      exact hEnd _ q h₀⟩
  have hLift := rlp_ihom_map K (TwistedAttachment.endpointFibrations (C := C) (D := D)).2
  obtain ⟨l⟩ := ((hLift j (monomorphisms.infer_property _)).sq_hasLift sq).exists_lift
  have hl (k : Fin 2) : SSet.boundary.ι k ≫ (boundary 1).ι ≫ i ≫ l.l = if k = 0 then v₁ else v₀ := by
    rw [← hb k]
    simpa only [j, Category.assoc] using congrArg (SSet.boundary.ι k ≫ ·) l.fac_left
  refine ⟨uncurry l.l, ?_, ?_, ?_⟩
  · rw [← uncurry_natural_right, l.fac_right, uncurry_curry]
  · apply coherentEndpoint_uncurry
    have h := hl 1
    rw [← Category.assoc, ← Category.assoc, boundary.ι_ι, forwardEdge_δ_one] at h
    exact h
  · apply coherentEndpoint_uncurry
    have h := hl 0
    rw [← Category.assoc, ← Category.assoc, boundary.ι_ι, forwardEdge_δ_zero] at h
    exact h

end PairedHomotopy

section OpposedProduct

variable {C : SSet.{u}} [C.Quasicategory]

local instance : C.op.Quasicategory := quasicategory_op

/-- The opposite of the original multiplication, with both factors in the
opposite quasicategory. -/
def opposedProduct (mul : C ⊗ C ⟶ C) : C.op ⊗ C.op ⟶ C.op :=
  inv (CartesianMonoidalCategory.prodComparison opFunctor C C) ≫ opFunctor.map mul

omit [C.Quasicategory] in
/-- At each actual parameter the opposed product is the opposite of
multiplication by that parameter. -/
theorem opposedProduct_at (mul : C ⊗ C ⟶ C) (a : (Δ[0] : SSet.{u}) ⟶ C) :
    atPoint C.op ((stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map a) ≫ opposedProduct mul =
      opFunctor.map (atPoint C a ≫ mul) := by
  unfold opposedProduct
  rw [Functor.map_comp, ← Category.assoc]
  congr 1
  let p := CartesianMonoidalCategory.prodComparison opFunctor C C
  apply (cancel_mono p).1
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hF : p ≫ fst (opFunctor.obj C) (opFunctor.obj C) = opFunctor.map (fst C C) :=
    CartesianMonoidalCategory.prodComparison_fst _ _ _
  have hS : p ≫ snd (opFunctor.obj C) (opFunctor.obj C) = opFunctor.map (snd C C) :=
    CartesianMonoidalCategory.prodComparison_snd _ _ _
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, hF, ← Functor.map_comp, atPoint_fst]
    exact (opFunctor.map_id C).symm
  · rw [Category.assoc, hS, ← Functor.map_comp]
    simp only [atPoint, lift_snd, Functor.map_comp, ← Category.assoc]
    congr 1

omit [C.Quasicategory] in
private theorem opPoint_const (v : C.op _⦋0⦌) :
    (SSet.const v : (Δ[0] : SSet.{u}) ⟶ C.op) =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (SSet.const (opObjEquiv v)) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
  have h (f : ⦋0⦌ ⟶ ⦋0⦌) : C.map f.op (opObjEquiv v) = opObjEquiv v := by
    rw [Subsingleton.elim f (𝟙 _), op_id, C.map_id]
    rfl
  exact (congrArg opObjEquiv.symm (h _)).symm

variable {mul : C ⊗ C ⟶ C}

/-- The opposed product as a family of right adjoints on `C.op`. At each
parameter its left adjoint is the opposite of the original right adjoint. -/
def ProductAdjointFamily.opposedProductLift (P : ProductAdjointFamily mul) : C.op ⟶ (FunRight C.op C.op : SSet) :=
  Subcomplex.lift (curry (opposedProduct mul))
    (range_le_fullSubcategory_of_vertices _ _ fun v ↦ by
      change ∃ f : C.op ⟶ C.op, IsQuasicategoryLeftAdjoint f
        (functorSimplicialSetVertexEquiv C.op C.op ((curry (opposedProduct mul)).app (op ⦋0⦌) v))
      rw [curry_vertex_at, opPoint_const v, opposedProduct_at]
      exact ⟨_, P.opposedRightFamilyAt_adjunction (SSet.const (opObjEquiv v))⟩)

/-- The opposed product as a right endpoint over the original parameter. -/
def ProductAdjointFamily.opposedProductRight (P : ProductAdjointFamily mul) : C ⟶ (FunRight C.op C.op : SSet).op :=
  opFunctorCompOpFunctorIso.inv.app C ≫ opFunctor.map P.opposedProductLift

omit [C.Quasicategory] in
private theorem op_inv_hom (X : SSet.{u}) :
    opFunctor.map (opFunctorCompOpFunctorIso.inv.app X) ≫
      opFunctorCompOpFunctorIso.hom.app (opFunctor.obj X) = 𝟙 _ := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro x
  rfl

/-- The right family of the opposed product endpoint is the literal opposed
product on the entire parameter. -/
theorem ProductAdjointFamily.rightFamily_opposedProductRight (P : ProductAdjointFamily mul) :
    rightFamily P.opposedProductRight = opposedProduct mul := by
  unfold rightFamily ProductAdjointFamily.opposedProductRight
  rw [Functor.map_comp, Category.assoc]
  have hn := opFunctorCompOpFunctorIso.hom.naturality P.opposedProductLift
  change (opFunctor.map (opFunctor.map P.opposedProductLift)) ≫ _ = _ at hn
  rw [reassoc_of% hn, reassoc_of% (op_inv_hom C)]
  change uncurry (Subcomplex.lift (curry (opposedProduct mul)) _ ≫ (FunRight C.op C.op).ι) = _
  rw [Subcomplex.lift_ι, uncurry_curry]

/-- Lift the opposed product through the right endpoint of the paired
adjunctions of `C.op`, with equality on the entire original parameter. -/
theorem ProductAdjointFamily.exists_oppositePairedRight (P : ProductAdjointFamily mul) :
    ∃ q : C ⟶ Paired C.op C.op, q ≫ rightEndpoint C.op C.op = P.opposedProductRight := by
  let i := initial.to C
  let s : CommSq (initial.to (Paired C.op C.op)) i (rightEndpoint C.op C.op)
      P.opposedProductRight := ⟨initial.hom_ext _ _⟩
  have := (TwistedAttachment.endpointFibrations (C := C.op) (D := C.op)).2 i
    (inferInstance : Mono i)
  exact ⟨s.lift, s.fac_right⟩

private theorem leftEndpoint_eq_of_leftFamily {K : SSet.{u}} {q q' : K ⟶ Paired C.op C.op}
    (h : leftFamily (q ≫ leftEndpoint C.op C.op) = leftFamily (q' ≫ leftEndpoint C.op C.op)) :
    q ≫ leftEndpoint C.op C.op = q' ≫ leftEndpoint C.op C.op := by
  have h' := congrArg curry h
  simp only [leftFamily, curry_uncurry] at h'
  exact (cancel_mono _).1 h'

/-- The remaining comparison between the two opposed paired families: a
coherent equivalence of paired families on the original parameter, from a
lift of the opposed original right family to a lift of the opposed original
product. -/
def ProductAdjointFamily.OpposedComparison (P : ProductAdjointFamily mul) : Prop :=
  ∃ G : C ⊗ coherentIso.{u} ⟶ Paired C.op C.op,
    leftFamily ((coherentEndpoint C coherentIso.x₀ ≫ G) ≫ leftEndpoint C.op C.op) =
        opposedRightFamily (P.paired ≫ rightEndpoint C C) ∧
      (coherentEndpoint C coherentIso.x₁ ≫ G) ≫ rightEndpoint C.op C.op = P.opposedProductRight

/-- For any lift of the opposed right family, the comparison is exactly a
coherent equivalence from its right endpoint to the literal opposed product. -/
theorem ProductAdjointFamily.opposedComparison_iff_right (P : ProductAdjointFamily mul) (q : C ⟶ Paired C.op C.op)
    (hq : leftFamily (q ≫ leftEndpoint C.op C.op) =
      opposedRightFamily (P.paired ≫ rightEndpoint C C)) :
    P.OpposedComparison ↔ ∃ H : C ⊗ coherentIso.{u} ⟶ (FunRight C.op C.op : SSet).op,
      coherentEndpoint C coherentIso.x₀ ≫ H = q ≫ rightEndpoint C.op C.op ∧
        coherentEndpoint C coherentIso.x₁ ≫ H = P.opposedProductRight := by
  constructor
  · rintro ⟨G, hl, hr⟩
    have h₀ : coherentEndpoint C coherentIso.x₀ ≫ G ≫ leftEndpoint C.op C.op =
        q ≫ leftEndpoint C.op C.op := by
      rw [← Category.assoc]
      exact leftEndpoint_eq_of_leftFamily (hl.trans hq.symm)
    obtain ⟨G', -, hG₀, hG₁⟩ := exists_pairedHomotopy_of_leftHomotopy q
      (coherentEndpoint C coherentIso.x₁ ≫ G) (G ≫ leftEndpoint C.op C.op) h₀
      (Category.assoc _ _ _).symm
    refine ⟨G' ≫ rightEndpoint C.op C.op, ?_, ?_⟩
    · rw [← Category.assoc, hG₀]
    · rw [← Category.assoc, hG₁, hr]
  · rintro ⟨H, h₀, h₁⟩
    obtain ⟨q₂, hq₂⟩ := P.exists_oppositePairedRight
    obtain ⟨G, -, hG₀, hG₁⟩ :=
      exists_pairedHomotopy_of_rightHomotopy q q₂ H h₀ (h₁.trans hq₂.symm)
    exact ⟨G, by rw [hG₀, hq], by rw [hG₁, hq₂]⟩

/-- Equivalently, for any lift of the opposed product, the comparison is a
coherent equivalence of left endpoints from the opposed right family. -/
theorem ProductAdjointFamily.opposedComparison_iff_left (P : ProductAdjointFamily mul) (q q₂ : C ⟶ Paired C.op C.op)
    (hq : leftFamily (q ≫ leftEndpoint C.op C.op) =
      opposedRightFamily (P.paired ≫ rightEndpoint C C))
    (hq₂ : q₂ ≫ rightEndpoint C.op C.op = P.opposedProductRight) :
    P.OpposedComparison ↔ ∃ H : C ⊗ coherentIso.{u} ⟶ (FunLeft C.op C.op : SSet),
      coherentEndpoint C coherentIso.x₀ ≫ H = q ≫ leftEndpoint C.op C.op ∧
        coherentEndpoint C coherentIso.x₁ ≫ H = q₂ ≫ leftEndpoint C.op C.op := by
  constructor
  · rintro ⟨G, hl, hr⟩
    obtain ⟨G', -, hG₀, hG₁⟩ := exists_pairedHomotopy_of_rightHomotopy
      (coherentEndpoint C coherentIso.x₀ ≫ G) q₂ (G ≫ rightEndpoint C.op C.op)
      (Category.assoc _ _ _).symm (by rw [← Category.assoc, hr, hq₂])
    refine ⟨G' ≫ leftEndpoint C.op C.op, ?_, ?_⟩
    · rw [← Category.assoc, hG₀]
      exact leftEndpoint_eq_of_leftFamily (hl.trans hq.symm)
    · rw [← Category.assoc, hG₁]
  · rintro ⟨H, h₀, h₁⟩
    obtain ⟨G, -, hG₀, hG₁⟩ := exists_pairedHomotopy_of_leftHomotopy q q₂ H h₀ h₁
    exact ⟨G, by rw [hG₀, hq], by rw [hG₁, hq₂]⟩

/-- Under the comparison, the chosen lifts on the two sides are joined by
a single paired family on `C ⊗ coherentIso`. Its unit family restricts to
the unit families of both prescribed lifts. -/
theorem ProductAdjointFamily.OpposedComparison.exists_pairedHomotopy
    {P : ProductAdjointFamily mul} (h : P.OpposedComparison) (q q₂ : C ⟶ Paired C.op C.op)
    (hq : leftFamily (q ≫ leftEndpoint C.op C.op) =
      opposedRightFamily (P.paired ≫ rightEndpoint C C))
    (hq₂ : q₂ ≫ rightEndpoint C.op C.op = P.opposedProductRight) :
    ∃ G : C ⊗ coherentIso.{u} ⟶ Paired C.op C.op,
      coherentEndpoint C coherentIso.x₀ ≫ G = q ∧ coherentEndpoint C coherentIso.x₁ ≫ G = q₂ ∧
        (familyOfPairedMap G).restrict (coherentEndpoint C coherentIso.x₀) = familyOfPairedMap q ∧
        (familyOfPairedMap G).restrict (coherentEndpoint C coherentIso.x₁) = familyOfPairedMap q₂ ∧
        (familyOfPairedMap G).IsPointwiseUnit := by
  obtain ⟨H, h₀, h₁⟩ := (P.opposedComparison_iff_left q q₂ hq hq₂).1 h
  obtain ⟨G, -, hG₀, hG₁⟩ := exists_pairedHomotopy_of_leftHomotopy q q₂ H h₀ h₁
  refine ⟨G, hG₀, hG₁, ?_, ?_, familyOfPairedMap_isPointwiseUnit G⟩
  · rw [familyOfPairedMap_restrict, hG₀]
  · rw [familyOfPairedMap_restrict, hG₁]

end OpposedProduct

end

end HigherToposTheory.WeakExponentialLimit
