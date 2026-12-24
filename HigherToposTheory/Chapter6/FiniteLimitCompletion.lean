module

public import HigherToposTheory.Chapter6.ToposCotensors
public import HigherToposTheory.Chapter6.PresheafRightAdjoints
public import HigherToposTheory.Chapter6.TopologicalLocalizations.DiscreteSheafTest
public import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
public import HigherToposTheory.Chapter5.RightExactColimits
public import Mathlib.CategoryTheory.Monoidal.Closed.Functor
import LeanFormalizations.Quasicategories.RightExactColimits
import LeanFormalizations.Quasicategories.FunctionSpaceVertices
import LeanFormalizations.Quasicategories.OppositeCoconeFibers
import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.RightExactInitialVertices
import LeanFormalizations.Quasicategories.RightExactUndercategories
import all HigherToposTheory.Chapter6.GeometricMorphismCategories
import all HigherToposTheory.Chapter6.AlgebraicMorphismCategories
import all HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import all HigherToposTheory.Chapter6.PresheafLeftExactness

/-!
# Finite limit completions from HTT Lemma 6.3.4.2

[HTT Lemma 6.3.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=627)
(April 9, 2017, printed p. 609) produces, for a small ∞-category `C` with a
small family of `κ`-small cocones, a small `κ`-cocomplete ∞-category `D` under
`C` whose `κ`-small-colimit-preserving functors are the functors on `C`
sending the given cocones to colimit cocones. The proof of HTT Proposition
6.3.4.9 uses the dual statement for `κ = ω`: finite limits and left exact
functors.

This module derives that dual statement from `SmallColimitCompletionStatement`
(the statement of HTT 6.3.4.2 used as an explicit hypothesis) by passing to
opposites. Given the cocones in `C`, the completion `D` of `C` admits finite
colimits, so `Dᵒᵖ` admits finite limits; for every quasicategory `E` with finite
limits, restriction along `Fᵒᵖ` from the left exact functors `Dᵒᵖ ⟶ E` to
`Fun(Cᵒᵖ, E)` is fully faithful, with essential image the functors `f` whose
opposite `fᵒᵖ` sends every given cocone to a colimit cocone in `Eᵒᵖ`.

- `exists_finiteLimitCompletion`: the dual of HTT 6.3.4.2 for `κ = ω`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.AdjointFunctorCategories
open LeanFormalizations.Quasicategories (PreservesKappaSmallColimits HasKappaSmallColimits
  IsColimitCocone joinExtensionsPostcomp)
open scoped Simplicial

universe u w

namespace HigherToposTheory

namespace FiniteLimitCompletion

noncomputable section

private instance (priority := low) : SSet.opFunctor.{u}.IsEquivalence :=
  SSet.opEquivalence.isEquivalence_functor
private instance (priority := low) : PreservesLimits SSet.opFunctor.{u} :=
  SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits

private instance (priority := low) : MonoidalClosedFunctor SSet.opFunctor.{u} :=
  cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts SSet.opFunctor.{u}
    SSet.opEquivalence.{u}.toAdjunction

/-- The double opposite of a simplicial set is the simplicial set itself. -/
abbrev opOpIso (X : SSet.{u}) : X.op.op ≅ X := SSet.opFunctorCompOpFunctorIso.app X

theorem opOpIso_inv_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    f ≫ (opOpIso Y).inv = (opOpIso X).inv ≫ SSet.opFunctor.map (SSet.opFunctor.map f) :=
  SSet.opFunctorCompOpFunctorIso.inv.naturality f

theorem opOpIso_hom_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    SSet.opFunctor.map (SSet.opFunctor.map f) ≫ (opOpIso Y).hom = (opOpIso X).hom ≫ f :=
  SSet.opFunctorCompOpFunctorIso.hom.naturality f

private theorem uncurry_functionSpaceVertex {A B : SSet.{u}} (f : A ⟶ B) :
    uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A B f)) =
      CartesianMonoidalCategory.fst A (Δ[0] : SSet.{u}) ≫ f := by
  have h : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  simpa only [h, Category.id_comp] using
    LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint f Δ[0]

/-! ### Opposites of function spaces -/

/-- Opposition commutes with function spaces: `Fun(B, D)ᵒᵖ ≅ Fun(Bᵒᵖ, Dᵒᵖ)`. -/
def functionSpaceOpIso (B D : SSet.{u}) :
    ((ihom B).obj D).op ≅ (ihom B.op).obj D.op :=
  asIso ((expComparison SSet.opFunctor B).app D)

set_option backward.isDefEq.respectTransparency false in
private theorem functionSpaceOpIso_uncurry {B D T : SSet.{u}} (f : T ⟶ (ihom B).obj D) :
    uncurry (SSet.opFunctor.map f ≫ (functionSpaceOpIso B D).hom) =
      inv (CartesianMonoidalCategory.prodComparison SSet.opFunctor B T) ≫ SSet.opFunctor.map (uncurry f) := by
  rw [uncurry_natural_left]
  change B.op ◁ SSet.opFunctor.map f ≫ uncurry ((expComparison SSet.opFunctor B).app D) = _
  rw [uncurry_expComparison,
    ← CartesianMonoidalCategory.prodComparison_inv_natural_whiskerLeft_assoc,
    ← Functor.map_comp, ← uncurry_eq]

set_option backward.isDefEq.respectTransparency false in
open LeanFormalizations.Quasicategories in
/-- `functionSpaceOpIso` sends the vertex of `f` to the vertex of `fᵒᵖ`. -/
theorem functionSpaceOpIso_vertex {B D : SSet.{u}} (f : B ⟶ D) :
    (functionSpaceOpIso B D).hom.app (op ⦋0⦌)
      (opObjEquiv.symm (functionSpaceVertexEquiv B D f)) =
        functionSpaceVertexEquiv B.op D.op (SSet.opFunctor.map f) := by
  let v := functionSpaceVertexEquiv B D f
  let q : (Δ[0] : SSet.{u}) ⟶ (ihom B).obj D := SSet.yonedaEquiv.symm v
  let E := functionSpaceOpIso B D
  let j := stdSimplex.opIso.{u} ⦋0⦌
  apply SSet.yonedaEquiv.symm.injective
  have hv : SSet.yonedaEquiv.symm (opObjEquiv.symm v) = j.inv ≫ SSet.opFunctor.map q := by
    rw [SSet.yonedaEquiv_symm_zero]
    change _ = j.inv ≫ SSet.opFunctor.map (SSet.yonedaEquiv.symm v)
    rw [SSet.yonedaEquiv_symm_zero, opFunctor_map_const_vertex, Iso.inv_hom_id_assoc]
  have ha : SSet.yonedaEquiv.symm (E.hom.app (op ⦋0⦌) (opObjEquiv.symm v)) =
      SSet.yonedaEquiv.symm (opObjEquiv.symm v) ≫ E.hom := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  change SSet.yonedaEquiv.symm (E.hom.app (op ⦋0⦌) (opObjEquiv.symm v)) = _
  rw [ha, hv, Category.assoc]
  apply uncurry_injective
  rw [uncurry_natural_left, functionSpaceOpIso_uncurry, uncurry_functionSpaceVertex]
  change B.op ◁ j.inv ≫ inv (CartesianMonoidalCategory.prodComparison SSet.opFunctor B Δ[0]) ≫
    SSet.opFunctor.map (uncurry q) = _
  have hq : uncurry q = CartesianMonoidalCategory.fst B Δ[0] ≫ f := uncurry_functionSpaceVertex f
  have hf : inv (CartesianMonoidalCategory.prodComparison SSet.opFunctor B Δ[0]) ≫
      SSet.opFunctor.map (CartesianMonoidalCategory.fst B Δ[0]) =
      CartesianMonoidalCategory.fst B.op (Δ[0] : SSet.{u}).op := by
    rw [IsIso.inv_comp_eq]
    exact (CartesianMonoidalCategory.prodComparison_fst SSet.opFunctor B Δ[0]).symm
  rw [hq, Functor.map_comp,
    ← Category.assoc (inv (CartesianMonoidalCategory.prodComparison SSet.opFunctor B Δ[0])),
    hf, CartesianMonoidalCategory.whiskerLeft_fst_assoc, uncurry_functionSpaceVertex]

set_option backward.isDefEq.respectTransparency false in
/-- `functionSpaceOpIso` is natural in the source. -/
theorem functionSpaceOpIso_pre {A B D : SSet.{u}} (i : A ⟶ B) :
    SSet.opFunctor.map ((pre i).app D) ≫ (functionSpaceOpIso A D).hom =
      (functionSpaceOpIso B D).hom ≫ (pre (SSet.opFunctor.map i)).app D.op := by
  exact (congrArg (fun t ↦ t.app D) (expComparison_whiskerLeft SSet.opFunctor i)).symm

/-- Precomposition with an isomorphism, as an isomorphism of function spaces. -/
def preIso {A B : SSet.{u}} (i : A ≅ B) (D : SSet.{u}) : (ihom B).obj D ≅ (ihom A).obj D where
  hom := (pre i.hom).app D
  inv := (pre i.inv).app D
  hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, i.inv_hom_id, pre_id]; rfl
  inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, i.hom_inv_id, pre_id]; rfl

/-- `Fun(Xᵒᵖ, E)ᵒᵖ ≅ Fun(X, Eᵒᵖ)`. -/
def opFunctionSpaceIso (X E : SSet.{u}) : ((ihom X.op).obj E).op ≅ (ihom X).obj E.op :=
  functionSpaceOpIso X.op E ≪≫ preIso (opOpIso X).symm E.op

theorem opFunctionSpaceIso_vertex {X E : SSet.{u}} (g : X.op ⟶ E) :
    (opFunctionSpaceIso X E).hom.app (op ⦋0⦌) (opObjEquiv.symm (functionSpaceVertexEquiv X.op E g)) =
      functionSpaceVertexEquiv X E.op
        ((opOpIso X).inv ≫ SSet.opFunctor.map g) := by
  change ((pre (opOpIso X).inv).app E.op).app (op ⦋0⦌)
    ((functionSpaceOpIso X.op E).hom.app (op ⦋0⦌)
      (opObjEquiv.symm (functionSpaceVertexEquiv X.op E g))) = _
  rw [functionSpaceOpIso_vertex, functionSpaceVertexEquiv_pre]

theorem opFunctionSpaceIso_pre {A B : SSet.{u}} (φ : A ⟶ B) (E : SSet.{u}) :
    SSet.opFunctor.map ((pre (SSet.opFunctor.map φ)).app E) ≫ (opFunctionSpaceIso A E).hom =
      (opFunctionSpaceIso B E).hom ≫ (pre φ).app E.op := by
  change SSet.opFunctor.map ((pre (SSet.opFunctor.map φ)).app E) ≫ (functionSpaceOpIso A.op E).hom ≫
      (pre (opOpIso A).inv).app E.op =
    ((functionSpaceOpIso B.op E).hom ≫
      (pre (opOpIso B).inv).app E.op) ≫ (pre φ).app E.op
  rw [← Category.assoc, functionSpaceOpIso_pre, Category.assoc, Category.assoc,
    ← NatTrans.comp_app, ← NatTrans.comp_app, ← pre_map, ← pre_map]
  congr 3

/-! ### Isomorphisms in homotopy categories -/

private theorem nonempty_iso_mk_map_iff {X Y : SSet.{u}} (i : X ≅ Y) (a b : X _⦋0⦌) :
    Nonempty (HomotopyCategory.mk (i.hom.app (op ⦋0⦌) a) ≅
        HomotopyCategory.mk (i.hom.app (op ⦋0⦌) b)) ↔
      Nonempty (HomotopyCategory.mk a ≅ HomotopyCategory.mk b) := by
  constructor
  · rintro ⟨e⟩
    have ha : i.inv.app (op ⦋0⦌) (i.hom.app (op ⦋0⦌) a) = a := by
      change (i.hom ≫ i.inv).app (op ⦋0⦌) a = a
      rw [i.hom_inv_id]; rfl
    have hb : i.inv.app (op ⦋0⦌) (i.hom.app (op ⦋0⦌) b) = b := by
      change (i.hom ≫ i.inv).app (op ⦋0⦌) b = b
      rw [i.hom_inv_id]; rfl
    exact ⟨eqToIso (congrArg HomotopyCategory.mk ha.symm) ≪≫
      (mapHomotopyCategory i.inv).mapIso e ≪≫ eqToIso (congrArg HomotopyCategory.mk hb)⟩
  · rintro ⟨e⟩
    exact ⟨(mapHomotopyCategory i.hom).mapIso e⟩

private theorem nonempty_iso_mk_op_iff {X : SSet.{u}} (a b : X _⦋0⦌) :
    Nonempty (HomotopyCategory.mk (X := X.op) (opObjEquiv.symm a) ≅
        HomotopyCategory.mk (opObjEquiv.symm b)) ↔
      Nonempty (HomotopyCategory.mk b ≅ HomotopyCategory.mk a) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨((opHomotopyToOp X).mapIso e).unop⟩
  · rintro ⟨e⟩
    exact ⟨(opToOpHomotopy X).mapIso e.op⟩

/-! ### Transport of full faithfulness and essential images along opposition -/

private theorem isFullyFaithful_of_iso {X Y : SSet.{u}} (i : X ≅ Y) :
    SimplicialMap.IsFullyFaithful i.hom :=
  OrdinaryNerveAdjunction.isFullyFaithful_of_isIso i.hom

set_option backward.isDefEq.respectTransparency false in
/-- Restriction between full subcategories of `Fun(Bᵒᵖ, E)` and `Fun(Aᵒᵖ, E)` is
fully faithful, with the expected essential image, as soon as the opposite
restriction between corresponding full subcategories of `Fun(B, Eᵒᵖ)` and
`Fun(A, Eᵒᵖ)` is. -/
theorem restriction_op_transport {A B E : SSet.{u}} [E.Quasicategory] (φ : A ⟶ B)
    (PQ : ObjectProperty ((ihom B.op).obj E).HomotopyCategory)
    (P₀ : ObjectProperty ((ihom B).obj E.op).HomotopyCategory)
    (hmem : ∀ g : B.op ⟶ E, PQ (HomotopyCategory.mk (functionSpaceVertexEquiv B.op E g)) ↔
      P₀ (HomotopyCategory.mk (functionSpaceVertexEquiv B E.op
        ((opOpIso B).inv ≫ SSet.opFunctor.map g))))
    (hFF₀ : SimplicialMap.IsFullyFaithful
      ((fullSubcategory _ P₀).ι ≫ (pre φ).app E.op)) :
    SimplicialMap.IsFullyFaithful ((fullSubcategory _ PQ).ι ≫ (pre (SSet.opFunctor.map φ)).app E) ∧
      ∀ f : A.op ⟶ E,
        (mapHomotopyCategory ((fullSubcategory _ PQ).ι ≫ (pre (SSet.opFunctor.map φ)).app E)).essImage
            (HomotopyCategory.mk (functionSpaceVertexEquiv A.op E f)) ↔
          (mapHomotopyCategory ((fullSubcategory _ P₀).ι ≫ (pre φ).app E.op)).essImage
            (HomotopyCategory.mk (functionSpaceVertexEquiv A E.op
              ((opOpIso A).inv ≫ SSet.opFunctor.map f))) := by
  let : E.op.Quasicategory := quasicategory_op
  let Fun₁ := (ihom A.op).obj E
  let Fun₂ := (ihom B.op).obj E
  let G₁ := (ihom A).obj E.op
  let G₂ := (ihom B).obj E.op
  let : Fun₁.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : Fun₂.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : G₁.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : G₂.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : Fun₁.op.Quasicategory := quasicategory_op
  let : Fun₂.op.Quasicategory := quasicategory_op
  let : Fun₁.op.op.Quasicategory := quasicategory_op
  let Q := fullSubcategory Fun₂ PQ
  let P := fullSubcategory G₂ P₀
  let : (Q : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (Q : SSet.{u}).op.Quasicategory := quasicategory_op
  let : (Q : SSet.{u}).op.op.Quasicategory := quasicategory_op
  let res := Q.ι ≫ (pre (SSet.opFunctor.map φ)).app E
  let res₀ := P.ι ≫ (pre φ).app E.op
  let ΨA := opFunctionSpaceIso A E
  let ΨB := opFunctionSpaceIso B E
  have hvert : ∀ x : (Q : SSet.{u}).op _⦋0⦌,
      P₀ (HomotopyCategory.mk ((SSet.opFunctor.map Q.ι ≫ ΨB.hom).app (op ⦋0⦌) x)) := by
    intro x
    let v : Fun₂ _⦋0⦌ := (opObjEquiv x).val
    have hv : PQ (HomotopyCategory.mk v) :=
      (mem_fullSubcategory_obj_zero _ _).1 (opObjEquiv x).property
    let g := (functionSpaceVertexEquiv B.op E).symm v
    have hg : functionSpaceVertexEquiv B.op E g = v := Equiv.apply_symm_apply _ _
    have hx : (SSet.opFunctor.map Q.ι ≫ ΨB.hom).app (op ⦋0⦌) x =
        functionSpaceVertexEquiv B E.op ((opOpIso B).inv ≫ SSet.opFunctor.map g) := by
      rw [← opFunctionSpaceIso_vertex, hg]
      rfl
    rw [hx]
    exact (hmem g).1 (hg ▸ hv)
  let θ : (Q : SSet.{u}).op ⟶ (P : SSet.{u}) :=
    Subcomplex.lift (SSet.opFunctor.map Q.ι ≫ ΨB.hom) (range_le_fullSubcategory_of_vertices _ _ hvert)
  have hθ : θ ≫ P.ι = SSet.opFunctor.map Q.ι ≫ ΨB.hom := Subcomplex.lift_ι _ _
  have hsq : θ ≫ res₀ = SSet.opFunctor.map res ≫ ΨA.hom := by
    change θ ≫ P.ι ≫ (pre φ).app E.op = SSet.opFunctor.map (Q.ι ≫ (pre (SSet.opFunctor.map φ)).app E) ≫ ΨA.hom
    rw [← Category.assoc, hθ, Functor.map_comp, Category.assoc, Category.assoc,
      opFunctionSpaceIso_pre]
  have hθFF : SimplicialMap.IsFullyFaithful θ := by
    apply isFullyFaithful_of_comp_right θ P.ι _ (isFullyFaithful_fullSubcategory_ι _)
    rw [hθ]
    exact isFullyFaithful_comp_of _ _
      (SimplicialMap.isFullyFaithful_op (isFullyFaithful_fullSubcategory_ι _))
      (isFullyFaithful_of_iso ΨB)
  have hopFF : SimplicialMap.IsFullyFaithful (SSet.opFunctor.map res) := by
    apply isFullyFaithful_of_comp_right (SSet.opFunctor.map res) ΨA.hom _ (isFullyFaithful_of_iso ΨA)
    rw [← hsq]
    exact isFullyFaithful_comp_of _ _ hθFF hFF₀
  have hFF : SimplicialMap.IsFullyFaithful res := by
    have h₁ : SimplicialMap.IsFullyFaithful (SSet.opFunctor.map (SSet.opFunctor.map res)) :=
      SimplicialMap.isFullyFaithful_op hopFF
    have hnat : SSet.opFunctor.map (SSet.opFunctor.map res) ≫ (opOpIso Fun₁).hom =
        (opOpIso (Q : SSet.{u})).hom ≫ res :=
      opOpIso_hom_naturality res
    have h₂ : SimplicialMap.IsFullyFaithful
        ((opOpIso (Q : SSet.{u})).hom ≫ res) := by
      rw [← hnat]
      exact isFullyFaithful_comp_of _ _ h₁
        (isFullyFaithful_of_iso (opOpIso Fun₁))
    have hres : res = (opOpIso (Q : SSet.{u})).inv ≫
        ((opOpIso (Q : SSet.{u})).hom ≫ res) := by
      rw [Iso.inv_hom_id_assoc]
    rw [hres]
    exact isFullyFaithful_comp_of _ _
      (isFullyFaithful_of_iso (opOpIso (Q : SSet.{u})).symm) h₂
  refine ⟨hFF, fun f ↦ ?_⟩
  -- the vertex identity `ΨA (res x)ᵒᵖ = res₀ (θ xᵒᵖ)`
  have hpt : ∀ x : (Q : SSet.{u}) _⦋0⦌,
      ΨA.hom.app (op ⦋0⦌) (opObjEquiv.symm (res.app (op ⦋0⦌) x)) =
        res₀.app (op ⦋0⦌) (θ.app (op ⦋0⦌) (opObjEquiv.symm x)) := by
    intro x
    change (SSet.opFunctor.map res ≫ ΨA.hom).app (op ⦋0⦌) (opObjEquiv.symm x) = _
    rw [← hsq]
    rfl
  have hf : ΨA.hom.app (op ⦋0⦌) (opObjEquiv.symm (functionSpaceVertexEquiv A.op E f)) =
      functionSpaceVertexEquiv A E.op ((opOpIso A).inv ≫ SSet.opFunctor.map f) :=
    opFunctionSpaceIso_vertex f
  constructor
  · rintro ⟨x, ⟨e⟩⟩
    induction x using HomotopyCategory.rec with
    | mk x =>
      refine ⟨HomotopyCategory.mk (θ.app (op ⦋0⦌) (opObjEquiv.symm x)), ?_⟩
      have e₁ : Nonempty (HomotopyCategory.mk (res.app (op ⦋0⦌) x) ≅
          HomotopyCategory.mk (functionSpaceVertexEquiv A.op E f)) := ⟨e⟩
      rw [← nonempty_iso_mk_op_iff, ← nonempty_iso_mk_map_iff ΨA, hf] at e₁
      obtain ⟨e₂⟩ := e₁
      refine ⟨?_⟩
      change HomotopyCategory.mk (res₀.app (op ⦋0⦌) (θ.app (op ⦋0⦌) (opObjEquiv.symm x))) ≅ _
      rw [← hpt]
      exact e₂.symm
  · rintro ⟨y, ⟨e⟩⟩
    induction y using HomotopyCategory.rec with
    | mk y =>
      let v : Fun₂.op _⦋0⦌ := ΨB.inv.app (op ⦋0⦌) y.val
      let g := (functionSpaceVertexEquiv B.op E).symm (opObjEquiv v)
      have hg : functionSpaceVertexEquiv B.op E g = opObjEquiv v := Equiv.apply_symm_apply _ _
      have hΨv : ΨB.hom.app (op ⦋0⦌) v = y.val := by
        change (ΨB.inv ≫ ΨB.hom).app (op ⦋0⦌) y.val = y.val
        rw [ΨB.inv_hom_id]; rfl
      have hgy : functionSpaceVertexEquiv B E.op
          ((opOpIso B).inv ≫ SSet.opFunctor.map g) = y.val := by
        rw [← opFunctionSpaceIso_vertex, hg]
        exact hΨv
      have hmemg : PQ (HomotopyCategory.mk (functionSpaceVertexEquiv B.op E g)) := by
        apply (hmem g).2
        rw [hgy]
        exact (mem_fullSubcategory_obj_zero _ _).1 y.property
      let x : (Q : SSet.{u}) _⦋0⦌ :=
        ⟨functionSpaceVertexEquiv B.op E g, (mem_fullSubcategory_obj_zero _ _).2 hmemg⟩
      have hθx : θ.app (op ⦋0⦌) (opObjEquiv.symm x) = y := by
        apply Subtype.ext
        change (SSet.opFunctor.map Q.ι ≫ ΨB.hom).app (op ⦋0⦌) (opObjEquiv.symm x) = y.val
        change ΨB.hom.app (op ⦋0⦌) (opObjEquiv.symm (functionSpaceVertexEquiv B.op E g)) = y.val
        rw [hg]
        exact hΨv
      refine ⟨HomotopyCategory.mk x, ?_⟩
      have e₁ : Nonempty (HomotopyCategory.mk
          (ΨA.hom.app (op ⦋0⦌) (opObjEquiv.symm (res.app (op ⦋0⦌) x))) ≅
          HomotopyCategory.mk (ΨA.hom.app (op ⦋0⦌)
            (opObjEquiv.symm (functionSpaceVertexEquiv A.op E f)))) := by
        rw [hpt, hθx, hf]
        exact ⟨e⟩
      rw [nonempty_iso_mk_map_iff ΨA, nonempty_iso_mk_op_iff] at e₁
      obtain ⟨e₂⟩ := e₁
      exact ⟨e₂.symm⟩

/-! ### Finite colimits and right exactness -/

private theorem isKappaClosed_aleph0_of_admitsFiniteColimits {X : SSet.{w}} [X.Quasicategory]
    (hX : AdmitsFiniteColimits X) : IsKappaClosed X Cardinal.aleph0.{u} := by
  refine ⟨inferInstance, Cardinal.isRegular_aleph0, ?_⟩
  intro K hK p
  let : K.Finite := (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).1 hK
  exact (admitsFiniteColimits_iff_exists_isInfinityColimit X).1 hX K p

private theorem admitsFiniteColimits_of_isKappaClosed {X : SSet.{w}}
    (hX : IsKappaClosed X Cardinal.aleph0.{u}) : AdmitsFiniteColimits X := by
  apply (admitsFiniteColimits_iff_exists_isInfinityColimit X).2
  intro K _ p
  exact hX.exists_colimit ((LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).2
    inferInstance) p

set_option backward.isDefEq.respectTransparency false in
/-- Universe lifting preserves finite colimits. -/
theorem admitsFiniteColimits_ulift {D : SSet.{u}} [D.Quasicategory]
    (hD : AdmitsFiniteColimits D) :
    AdmitsFiniteColimits ((SSet.uliftFunctor.{w, u}).obj D) := by
  let U := SSet.uliftFunctor.{w, u}
  let : (U.obj D).Quasicategory := (LeanFormalizations.Quasicategories.quasicategory_ulift_iff D).2 inferInstance
  intro K hK p
  let : FunctorToTypes.Small.{u} K := fun m ↦ by
    have : Finite (K.obj m) := inferInstance
    let : Fintype (K.obj m) := Fintype.ofFinite (K.obj m)
    exact Small.mk' ((Fintype.equivFin (K.obj m)).trans Equiv.ulift.{u}.symm)
  let J : SSet.{u} := FunctorToTypes.shrink.{u} K
  let e := IndAmbient.shrinkLiftIso.{u, w} K
  have hJfin : J.Finite := by
    have hUJ : (U.obj J).Finite := by
      rw [← LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff.{max u w, u}]
      exact ((LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff.{max u w, u} K).2
        hK).of_mono e.hom
    rw [← LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff.{max u w, u}] at hUJ
    rw [← LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff.{u, u}]
    exact (LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff.{u, w, u} J
      Cardinal.aleph0.{u}).1 hUJ
  let : J.Finite := hJfin
  let p₀ : J ⟶ D := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u, w}.preimage (e.hom ≫ p)
  have hp₀ : U.map p₀ = e.hom ≫ p := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u, w}.map_preimage _
  obtain ⟨q₀, hq₀_base, hq₀_colim⟩ := hD J p₀
  let q : simplicialRightCone K ⟶ U.obj D :=
    simplicialRightConeFunctor.map e.inv ≫ IndAmbient.liftCone.{u, w} q₀
  have hq_base : simplicialRightConeDiagram.app K ≫ q = p := by
    dsimp only [q]
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality e.inv, Category.assoc,
      IndAmbient.liftCone_diagram]
    change e.inv ≫ U.map (simplicialJoinInl J Δ[0] ≫ q₀) = p
    rw [hq₀_base, hp₀, Iso.inv_hom_id_assoc]
  have hq_colim : IsColimitDiagram q := by
    have h1 : IsColimitDiagram (IndAmbient.liftCone.{u, w} q₀) :=
      (IndAmbient.isColimitDiagram_liftCone_iff.{u, w} q₀).2 hq₀_colim
    exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.inv)
      (IndAmbient.liftCone.{u, w} q₀)).1 h1
  exact ⟨q, hq_base, hq_colim⟩

/-- For a source with `κ`-small colimits, the shared `κ`-small colimit preservation
predicate is `κ`-right exactness. -/
theorem isKappaRightExact_iff_preservesKappaSmallColimits {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    (hC : HasKappaSmallColimits C κ) (f : C ⟶ D) :
    IsKappaRightExact f κ ↔ PreservesKappaSmallColimits f κ := by
  rw [isKappaRightExact_iff_shared]
  constructor
  · intro hf K hK p c hc
    exact (hf.joinExtensionsPostcomp hK p).isInitial_image hc
  · intro hf
    exact LeanFormalizations.Quasicategories.isKappaRightExact_of_preservesKappaSmallColimits
      hκ hC hf

/-- Left exactness of `g : Xᵒᵖ ⟶ E`, for `X` with finite colimits, is preservation of finite
colimits by the opposite functor `X ≅ Xᵒᵖᵒᵖ ⟶ Eᵒᵖ`. -/
theorem isLeftExact_iff_preservesKappaSmallColimits_op {X E : SSet.{max u w}}
    [X.Quasicategory] [E.Quasicategory] (hX : AdmitsFiniteColimits X) (g : X.op ⟶ E) :
    IsLeftExact g ↔ PreservesKappaSmallColimits
      ((opOpIso X).inv ≫ SSet.opFunctor.map g) Cardinal.aleph0.{u} := by
  let : X.op.Quasicategory := quasicategory_op
  let : X.op.op.Quasicategory := quasicategory_op
  let : E.op.Quasicategory := quasicategory_op
  let i := opOpIso X
  have hκ : (Cardinal.aleph0.{max u w}).IsRegular := Cardinal.isRegular_aleph0
  have hC : HasKappaSmallColimits X Cardinal.aleph0.{u} :=
    ((isKappaClosed_iff_shared X _).1 (isKappaClosed_aleph0_of_admitsFiniteColimits hX)).2.2
  rw [← isKappaRightExact_iff_preservesKappaSmallColimits Cardinal.isRegular_aleph0 hC,
    ← isKappaRightExact_lift_iff.{max u w, u, max u w}, Cardinal.lift_aleph0,
    IsLeftExact, isKappaLeftExact_iff_op]
  constructor
  · intro h
    exact (isKappaRightExact_of_isIso hκ i.inv).comp h
  · intro h
    have he : SSet.opFunctor.map g = i.hom ≫ (i.inv ≫ SSet.opFunctor.map g) := by rw [Iso.hom_inv_id_assoc]
    rw [he]
    exact (isKappaRightExact_of_isIso hκ i.hom).comp h

/-! ### The dual of HTT Lemma 6.3.4.2 for finite limits -/

set_option linter.checkUnivs false in
/-- **HTT Lemma 6.3.4.2, dual form for `κ = ω`** (from the explicit hypothesis
`SmallColimitCompletionStatement`). For a small quasicategory `C` and a small family of
finite cocones `cone a` in `C`, there is a small `D` with finite colimits and
`F : C ⟶ D` sending every given cocone to a colimit cocone, such that for every
quasicategory `E` with finite limits (in the universe `max u w`), restriction along
`Fᵒᵖ` from the left exact functors `Dᵒᵖ ⟶ E` to `Fun(Cᵒᵖ, E)` is fully faithful,
with essential image the functors `f` whose opposite `fᵒᵖ : C ≅ Cᵒᵖᵒᵖ ⟶ Eᵒᵖ`
sends every given cocone to a colimit cocone. -/
theorem exists_finiteLimitCompletion (h : SmallColimitCompletionStatement.{u, w})
    (C : SSet.{u}) [C.Quasicategory] (ι : Type u) (shape : ι → SSet.{u})
    [∀ a, (shape a).Finite] (cone : ∀ a, simplicialRightCone (shape a) ⟶ C) :
    ∃ (D : SSet.{u}) (_ : D.Quasicategory) (F : C ⟶ D), AdmitsFiniteColimits D ∧
      (∀ a, IsColimitDiagram (cone a ≫ F)) ∧
      ∀ (E : SSet.{max u w}) [E.Quasicategory], AdmitsFiniteColimits E.op →
        SimplicialMap.IsFullyFaithful ((leftExactFunctors (IndAmbient.lift.{u, w}.obj D).op E).ι ≫
          (pre (SSet.opFunctor.map (IndAmbient.lift.{u, w}.map F))).app E) ∧
        ∀ f : (IndAmbient.lift.{u, w}.obj C).op ⟶ E,
          (mapHomotopyCategory ((leftExactFunctors (IndAmbient.lift.{u, w}.obj D).op E).ι ≫
              (pre (SSet.opFunctor.map (IndAmbient.lift.{u, w}.map F))).app E)).essImage
              (HomotopyCategory.mk (functionSpaceVertexEquiv _ E f)) ↔
            ∀ a, IsColimitDiagram (IndAmbient.liftCone.{u, w} (cone a) ≫
              (opOpIso (IndAmbient.lift.{u, w}.obj C)).inv ≫
                SSet.opFunctor.map f) := by
  obtain ⟨D, F, hD, hcone, huniv⟩ := h C Cardinal.aleph0.{u} Cardinal.isRegular_aleph0 ι shape
    (fun a ↦ (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff (shape a)).2
      inferInstance) cone
  let : D.Quasicategory := hD.quasicategory
  have hDfin : AdmitsFiniteColimits D := admitsFiniteColimits_of_isKappaClosed hD
  refine ⟨D, inferInstance, F, hDfin, hcone, ?_⟩
  intro E _ hE
  let : E.op.Quasicategory := quasicategory_op
  let V := IndAmbient.lift.{u, w}
  let : (V.obj D).Quasicategory := (LeanFormalizations.Quasicategories.quasicategory_ulift_iff D).2 inferInstance
  have hVD : AdmitsFiniteColimits (V.obj D) := admitsFiniteColimits_ulift hDfin
  have hE' : IsKappaClosed E.op Cardinal.aleph0.{u} :=
    isKappaClosed_aleph0_of_admitsFiniteColimits hE
  have H := huniv E.op hE'
  dsimp only at H
  obtain ⟨hFF₀, hES₀⟩ := H
  have hmem : ∀ g : (V.obj D).op ⟶ E,
      IsLeftExact ((functionSpaceVertexEquiv _ E).symm (HomotopyCategory.objEquiv
        (HomotopyCategory.mk (functionSpaceVertexEquiv _ E g)))) ↔
      PreservesKappaSmallColimits ((functionSpaceVertexEquiv (V.obj D) E.op).symm
        (HomotopyCategory.objEquiv (HomotopyCategory.mk (functionSpaceVertexEquiv (V.obj D) E.op
          ((opOpIso (V.obj D)).inv ≫ SSet.opFunctor.map g))))) Cardinal.aleph0.{u} := by
    intro g
    simp only [HomotopyCategory.objEquiv]
    exact isLeftExact_iff_preservesKappaSmallColimits_op hVD g
  obtain ⟨hFF, hES⟩ := restriction_op_transport (V.map F)
    (fun v ↦ IsLeftExact ((functionSpaceVertexEquiv _ E).symm (HomotopyCategory.objEquiv v)))
    _ hmem hFF₀
  exact ⟨hFF, fun f ↦ (hES f).trans (hES₀ _)⟩

/-! ### Left exactness of lifted functors tested on small cocones -/

/-- The empty simplicial set used as the shape of initial-object cocones. -/
abbrev emptyShape : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})

private def isInitial_of_isEmpty {K : SSet.{u}} (h : ∀ n, IsEmpty (K.obj n)) :
    Limits.IsInitial K :=
  Limits.IsInitial.ofUniqueHom
    (fun _ ↦
      { app := fun n ↦ TypeCat.ofHom fun x ↦ (h n).elim x
        naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (h _).elim x })
    (fun _ _ ↦ SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (h n).elim x)

/-- Natural isomorphism `(U X)ᵒᵖ ≅ U (Xᵒᵖ)` for the universe lift `U`. -/
def uliftOpIso (X : SSet.{u}) :
    ((SSet.uliftFunctor.{w, u}).obj X).op ≅ (SSet.uliftFunctor.{w, u}).obj X.op :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ULift.up (SSet.opObjEquiv.symm (SSet.opObjEquiv x).down)
      invFun := fun x ↦ SSet.opObjEquiv.symm (ULift.up (SSet.opObjEquiv x.down))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (fun _ ↦ rfl)

private def isInitial_emptyShape : Limits.IsInitial (emptyShape.{u}) :=
  isInitial_of_isEmpty fun _ ↦ ⟨fun x ↦ x.property⟩

private def isInitial_lift_emptyShape :
    Limits.IsInitial (IndAmbient.lift.{u, w}.obj emptyShape.{u}) :=
  isInitial_of_isEmpty fun _ ↦ ⟨fun x ↦ x.down.property⟩

/-- Small colimit cocones of initial and pushout shape in `B`. -/
abbrev InitialPushoutCocone (B : SSet.{u}) : Type u :=
  {q : simplicialRightCone emptyShape.{u} ⟶ B // IsColimitDiagram q} ⊕
    {q : simplicialRightCone (Λ[2, 0] : SSet.{u}) ⟶ B // IsColimitDiagram q}

/-- The shape of a cocone of initial or pushout shape. -/
def InitialPushoutCocone.shape {B : SSet.{u}} (a : InitialPushoutCocone B) : SSet.{u} :=
  Sum.elim (fun _ ↦ emptyShape.{u}) (fun _ ↦ (Λ[2, 0] : SSet.{u})) a

/-- The underlying cocone. -/
def InitialPushoutCocone.cone {B : SSet.{u}} (a : InitialPushoutCocone B) :
    simplicialRightCone a.shape ⟶ B :=
  match a with
  | Sum.inl q => q.1
  | Sum.inr q => q.1

instance InitialPushoutCocone.finite {B : SSet.{u}} (a : InitialPushoutCocone B) :
    a.shape.Finite := by
  cases a with
  | inl _ => change emptyShape.Finite; infer_instance
  | inr _ => change (Λ[2, 0] : SSet.{u}).Finite; infer_instance

theorem InitialPushoutCocone.isColimitDiagram {B : SSet.{u}} (a : InitialPushoutCocone B) :
    IsColimitDiagram a.cone := by
  cases a with
  | inl q => exact q.2
  | inr q => exact q.2

set_option backward.isDefEq.respectTransparency false in
/-- A map out of a universe lift preserving the lifts of the colimit cocones of a fixed
small shape `K` preserves the colimit cocones of any shape isomorphic to the lift of `K`. -/
theorem isColimitDiagram_comp_of_liftCone {B : SSet.{u}} {Z : SSet.{max u w}}
    [(IndAmbient.lift.{u, w}.obj B).Quasicategory] [Z.Quasicategory]
    (f : IndAmbient.lift.{u, w}.obj B ⟶ Z) {K : SSet.{u}} {K' : SSet.{max u w}}
    (ε : IndAmbient.lift.{u, w}.obj K ≅ K')
    (hf : ∀ q : simplicialRightCone K ⟶ B, IsColimitDiagram q →
      IsColimitDiagram (IndAmbient.liftCone.{u, w} q ≫ f))
    (pBar : simplicialJoin K' (Δ[0] : SSet.{max u w}) ⟶ IndAmbient.lift.{u, w}.obj B)
    (hp : IsColimitDiagram pBar) : IsColimitDiagram (pBar ≫ f) := by
  let V := IndAmbient.lift.{u, w}
  let pBar' := simplicialRightConeFunctor.map ε.hom ≫ pBar
  have hp' : IsColimitDiagram pBar' :=
    (isColimitDiagram_restrict_iff (isCofinal_of_isIso ε.hom) pBar).1 hp
  let j := LeanFormalizations.Quasicategories.uliftJoinStdIso.{u, w} K ⦋0⦌
  let q₀ : simplicialRightCone K ⟶ B :=
    LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u, w}.preimage (j.hom ≫ pBar')
  have hq₀ : IndAmbient.liftCone.{u, w} q₀ = pBar' := by
    change j.inv ≫ V.map q₀ = pBar'
    rw [LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u, w}.map_preimage,
      Iso.inv_hom_id_assoc]
  have hq₀c : IsColimitDiagram q₀ := by
    apply (IndAmbient.isColimitDiagram_liftCone_iff.{u, w} q₀).1
    rw [hq₀]
    exact hp'
  have h := hf q₀ hq₀c
  rw [hq₀, Category.assoc] at h
  exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso ε.hom) (pBar ≫ f)).2 h

set_option backward.isDefEq.respectTransparency false in
/-- For `B` small with finite colimits, a map `f : B ⟶ Z` out of the universe lift of `B`
preserves finite colimits as soon as it preserves the lifts of the small colimit cocones of
initial and pushout shape. -/
theorem preservesFiniteColimits_lift_iff {B : SSet.{u}} [B.Quasicategory]
    (hB : AdmitsFiniteColimits B) {Z : SSet.{max u w}} [Z.Quasicategory]
    (f : IndAmbient.lift.{u, w}.obj B ⟶ Z) :
    PreservesFiniteColimits f ↔
      ∀ a : InitialPushoutCocone B, IsColimitDiagram (IndAmbient.liftCone.{u, w} a.cone ≫ f) := by
  let V := IndAmbient.lift.{u, w}
  let : (V.obj B).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff B).2 inferInstance
  have hVB : AdmitsFiniteColimits (V.obj B) := admitsFiniteColimits_ulift hB
  constructor
  · intro hf a
    have hfin : (V.obj a.shape).Finite := by
      rw [← LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff.{max u w, u},
        LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff,
        LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff]
      infer_instance
    exact hf (V.obj a.shape) _
      ((IndAmbient.isColimitDiagram_liftCone_iff.{u, w} a.cone).2 a.isColimitDiagram)
  · intro h
    refine (preservesFiniteColimits_iff_preservesInitialObjects_and_preservesPushouts hVB f).2
      ⟨?_, fun pBar hpBar ↦ isColimitDiagram_comp_of_liftCone f
        (LeanFormalizations.Quasicategories.uliftHornIso.{u, w} 2 0)
        (fun q hq ↦ h (.inr ⟨q, hq⟩)) pBar hpBar⟩
    intro x hx
    let E := V.obj emptyShape.{u}
    have hE : Limits.IsInitial E := isInitial_lift_emptyShape
    let p : E ⟶ V.obj B := hE.to _
    have : IsIso (simplicialUndercategoryProjection p) :=
      isIso_simplicialUndercategoryProjection_of_isInitial hE p
    let c : (simplicialUndercategory p) _⦋0⦌ :=
      (inv (simplicialUndercategoryProjection p)).app (op ⦋0⦌) x
    have hproj : (simplicialUndercategoryProjection p).app (op ⦋0⦌) c = x := by
      have hinv : inv (simplicialUndercategoryProjection p) ≫
          simplicialUndercategoryProjection p = 𝟙 _ := IsIso.inv_hom_id _
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hinv (op ⦋0⦌)) x
    let pBar : simplicialJoin E (Δ[0] : SSet.{max u w}) ⟶ V.obj B :=
      (simplicialUndercategoryVertexEquiv p c).val
    have hpBar : IsColimitDiagram pBar :=
      (isInfinityColimit_iff_isColimitDiagram p c).1
        ((isInfinityColimit_iff_isInitial_of_isInitial hE p c).2 (hproj.symm ▸ hx))
    have hpost : IsColimitDiagram (pBar ≫ f) :=
      isColimitDiagram_comp_of_liftCone f (Iso.refl _) (fun q hq ↦ h (.inl ⟨q, hq⟩)) pBar hpBar
    have hvertex : SSet.yonedaEquiv
        (simplicialJoinInr E (Δ[0] : SSet.{max u w}) ≫ pBar) = x := by
      have h1 := simplicialUndercategoryProjection_homEquiv p
        ((simplicialUndercategoryHomEquiv p Δ[0]).symm (simplicialUndercategoryVertexEquiv p c))
      rw [Equiv.apply_symm_apply] at h1
      have h2 : SSet.yonedaEquiv.symm c =
          (simplicialUndercategoryHomEquiv p Δ[0]).symm (simplicialUndercategoryVertexEquiv p c) := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        exact (Equiv.symm_apply_apply (simplicialUndercategoryVertexEquiv p) c).symm.trans
          (simplicialUndercategoryVertexEquiv_symm_apply p _)
      have h3 : SSet.yonedaEquiv.symm ((simplicialUndercategoryProjection p).app (op ⦋0⦌) c) =
          simplicialJoinInr E (Δ[0] : SSet.{max u w}) ≫ pBar := by
        rw [← h1, ← h2]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact ((Equiv.symm_apply_eq SSet.yonedaEquiv).1 h3).symm.trans hproj
    have hinit' := (isColimitDiagram_iff_isInitial_of_isInitial hE (pBar ≫ f)).1 hpost
    have hEq : SSet.yonedaEquiv (simplicialJoinInr E (Δ[0] : SSet.{max u w}) ≫ (pBar ≫ f)) =
        f.app (op ⦋0⦌) x := by
      rw [← Category.assoc, SSet.yonedaEquiv_comp, hvertex]
    rwa [hEq] at hinit'

set_option backward.isDefEq.respectTransparency false in
/-- **Left exactness of a lifted functor, tested on small cocones.** For a small
quasicategory `D` with finite limits, a map `g : D ⟶ Y` out of the universe lift of `D`
is left exact if and only if its opposite sends the lift of every small colimit cocone
of initial or pushout shape in `Dᵒᵖ` to a colimit cocone. -/
theorem isLeftExact_lift_iff {D : SSet.{u}} [D.Quasicategory] (hD : AdmitsFiniteColimits D.op)
    {Y : SSet.{max u w}} [Y.Quasicategory] (g : IndAmbient.lift.{u, w}.obj D ⟶ Y) :
    IsLeftExact g ↔ ∀ a : InitialPushoutCocone D.op,
      IsColimitDiagram (IndAmbient.liftCone.{u, w} a.cone ≫
        (uliftOpIso.{u, w} D).inv ≫ SSet.opFunctor.map g) := by
  let V := IndAmbient.lift.{u, w}
  let : D.op.Quasicategory := quasicategory_op
  let : (V.obj D).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff D).2 inferInstance
  let : (V.obj D.op).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff D.op).2 inferInstance
  let : (V.obj D).op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  let i := uliftOpIso.{u, w} D
  have hκ : (Cardinal.aleph0.{max u w}).IsRegular := Cardinal.isRegular_aleph0
  have hclosed : IsKappaClosed (V.obj D.op) Cardinal.aleph0.{max u w} :=
    isKappaClosed_aleph0_of_admitsFiniteColimits (admitsFiniteColimits_ulift hD)
  rw [IsLeftExact, isKappaLeftExact_iff_op, ← preservesFiniteColimits_lift_iff hD]
  have hiff : IsRightExact (SSet.opFunctor.map g) ↔ IsRightExact (i.inv ≫ SSet.opFunctor.map g) := by
    constructor
    · intro h
      exact (isKappaRightExact_of_isIso hκ i.inv).comp h
    · intro h
      have he : SSet.opFunctor.map g = i.hom ≫ (i.inv ≫ SSet.opFunctor.map g) := by
        rw [Iso.hom_inv_id_assoc]
      rw [he]
      exact (isKappaRightExact_of_isIso hκ i.hom).comp h
  change IsRightExact (SSet.opFunctor.map g) ↔ _
  rw [hiff, isRightExact_iff_preservesFiniteColimits hclosed]
  exact ⟨fun h K _ c hc ↦ h ‹_› hc, fun h K hK c hc ↦ let := hK; h K c hc⟩

/-! ### Transport of restriction along isomorphisms of sources -/

set_option backward.isDefEq.respectTransparency false in
/-- Full faithfulness and essential images of restriction functors between full
subcategories of function spaces are invariant under isomorphisms of the sources. -/
theorem restriction_iso_transport {A B A' B' E : SSet.{u}} [E.Quasicategory]
    (φ : A ⟶ B) (φ' : A' ⟶ B') (α : A' ≅ A) (β : B' ≅ B)
    (hcomm : φ' ≫ β.hom = α.hom ≫ φ)
    (PQ : ObjectProperty ((ihom B).obj E).HomotopyCategory)
    (PQ' : ObjectProperty ((ihom B').obj E).HomotopyCategory)
    (hmem : ∀ g : B ⟶ E, PQ (HomotopyCategory.mk (functionSpaceVertexEquiv B E g)) ↔
      PQ' (HomotopyCategory.mk (functionSpaceVertexEquiv B' E (β.hom ≫ g))))
    (hFF : SimplicialMap.IsFullyFaithful ((fullSubcategory _ PQ).ι ≫ (pre φ).app E)) :
    SimplicialMap.IsFullyFaithful ((fullSubcategory _ PQ').ι ≫ (pre φ').app E) ∧
      ∀ f : A' ⟶ E,
        (mapHomotopyCategory ((fullSubcategory _ PQ').ι ≫ (pre φ').app E)).essImage
            (HomotopyCategory.mk (functionSpaceVertexEquiv A' E f)) ↔
          (mapHomotopyCategory ((fullSubcategory _ PQ).ι ≫ (pre φ).app E)).essImage
            (HomotopyCategory.mk (functionSpaceVertexEquiv A E (α.inv ≫ f))) := by
  let FA := (ihom A).obj E
  let FB := (ihom B).obj E
  let FA' := (ihom A').obj E
  let FB' := (ihom B').obj E
  let : FA.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : FB.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : FA'.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : FB'.Quasicategory := functorSimplicialSet_quasicategory _ _
  let Q := fullSubcategory FB PQ
  let Q' := fullSubcategory FB' PQ'
  let : (Q : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (Q' : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let res := Q.ι ≫ (pre φ).app E
  let res' := Q'.ι ≫ (pre φ').app E
  let ΦB := preIso β E
  let ΦA := preIso α E
  have hvert : ∀ x : (Q : SSet.{u}) _⦋0⦌,
      PQ' (HomotopyCategory.mk ((Q.ι ≫ ΦB.hom).app (op ⦋0⦌) x)) := by
    intro x
    let g := (functionSpaceVertexEquiv B E).symm x.val
    have hg : functionSpaceVertexEquiv B E g = x.val := Equiv.apply_symm_apply _ _
    have hx : (Q.ι ≫ ΦB.hom).app (op ⦋0⦌) x = functionSpaceVertexEquiv B' E (β.hom ≫ g) := by
      rw [← functionSpaceVertexEquiv_pre, hg]
      rfl
    rw [hx]
    exact (hmem g).1 (hg ▸ (mem_fullSubcategory_obj_zero _ _).1 x.property)
  let θ : (Q : SSet.{u}) ⟶ (Q' : SSet.{u}) :=
    Subcomplex.lift (Q.ι ≫ ΦB.hom) (range_le_fullSubcategory_of_vertices _ _ hvert)
  have hθ : θ ≫ Q'.ι = Q.ι ≫ ΦB.hom := Subcomplex.lift_ι _ _
  have hvert' : ∀ x : (Q' : SSet.{u}) _⦋0⦌,
      PQ (HomotopyCategory.mk ((Q'.ι ≫ ΦB.inv).app (op ⦋0⦌) x)) := by
    intro x
    let g := (functionSpaceVertexEquiv B' E).symm x.val
    have hg : functionSpaceVertexEquiv B' E g = x.val := Equiv.apply_symm_apply _ _
    have hx : (Q'.ι ≫ ΦB.inv).app (op ⦋0⦌) x = functionSpaceVertexEquiv B E (β.inv ≫ g) := by
      rw [← functionSpaceVertexEquiv_pre, hg]
      rfl
    rw [hx]
    apply (hmem _).2
    rw [Iso.hom_inv_id_assoc, hg]
    exact (mem_fullSubcategory_obj_zero _ _).1 x.property
  let θ' : (Q' : SSet.{u}) ⟶ (Q : SSet.{u}) :=
    Subcomplex.lift (Q'.ι ≫ ΦB.inv) (range_le_fullSubcategory_of_vertices _ _ hvert')
  have hθ' : θ' ≫ Q.ι = Q'.ι ≫ ΦB.inv := Subcomplex.lift_ι _ _
  let Θ : (Q : SSet.{u}) ≅ (Q' : SSet.{u}) :=
    { hom := θ
      inv := θ'
      hom_inv_id := by
        apply (cancel_mono Q.ι).1
        rw [Category.assoc, hθ', ← Category.assoc, hθ, Category.assoc, ΦB.hom_inv_id,
          Category.comp_id, Category.id_comp]
      inv_hom_id := by
        apply (cancel_mono Q'.ι).1
        rw [Category.assoc, hθ, ← Category.assoc, hθ', Category.assoc, ΦB.inv_hom_id,
          Category.comp_id, Category.id_comp] }
  have hsq : θ ≫ res' = res ≫ ΦA.hom := by
    change θ ≫ Q'.ι ≫ (pre φ').app E = (Q.ι ≫ (pre φ).app E) ≫ (pre α.hom).app E
    rw [← Category.assoc, hθ, Category.assoc, Category.assoc]
    change Q.ι ≫ (pre β.hom).app E ≫ (pre φ').app E = Q.ι ≫ (pre φ).app E ≫ (pre α.hom).app E
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← pre_map, ← pre_map, hcomm]
  have hres' : res' = Θ.inv ≫ res ≫ ΦA.hom := by
    rw [← hsq, Iso.inv_hom_id_assoc]
  refine ⟨?_, fun f ↦ ?_⟩
  · change SimplicialMap.IsFullyFaithful res'
    rw [hres']
    exact isFullyFaithful_comp_of _ _ (isFullyFaithful_of_iso Θ.symm)
      (isFullyFaithful_comp_of _ _ hFF (isFullyFaithful_of_iso ΦA))
  have hf : ΦA.inv.app (op ⦋0⦌) (functionSpaceVertexEquiv A' E f) =
      functionSpaceVertexEquiv A E (α.inv ≫ f) := functionSpaceVertexEquiv_pre _ _
  have hpt : ∀ x : (Q : SSet.{u}) _⦋0⦌,
      res'.app (op ⦋0⦌) (θ.app (op ⦋0⦌) x) = ΦA.hom.app (op ⦋0⦌) (res.app (op ⦋0⦌) x) := by
    intro x
    change (θ ≫ res').app (op ⦋0⦌) x = (res ≫ ΦA.hom).app (op ⦋0⦌) x
    rw [hsq]
  have hΦ : ∀ y : FA _⦋0⦌, ΦA.inv.app (op ⦋0⦌) (ΦA.hom.app (op ⦋0⦌) y) = y := by
    intro y
    change (ΦA.hom ≫ ΦA.inv).app (op ⦋0⦌) y = y
    rw [ΦA.hom_inv_id]; rfl
  have hΦ' : ∀ y : FA' _⦋0⦌, ΦA.hom.app (op ⦋0⦌) (ΦA.inv.app (op ⦋0⦌) y) = y := by
    intro y
    change (ΦA.inv ≫ ΦA.hom).app (op ⦋0⦌) y = y
    rw [ΦA.inv_hom_id]; rfl
  constructor
  · rintro ⟨x, ⟨e⟩⟩
    induction x using HomotopyCategory.rec with
    | mk x =>
      have hx : θ.app (op ⦋0⦌) (θ'.app (op ⦋0⦌) x) = x := by
        change (Θ.inv ≫ Θ.hom).app (op ⦋0⦌) x = x
        rw [Θ.inv_hom_id]; rfl
      refine ⟨HomotopyCategory.mk (θ'.app (op ⦋0⦌) x), (nonempty_iso_mk_map_iff ΦA _ _).1 ?_⟩
      show Nonempty (HomotopyCategory.mk (ΦA.hom.app (op ⦋0⦌) (res.app (op ⦋0⦌)
          (θ'.app (op ⦋0⦌) x))) ≅
        HomotopyCategory.mk (ΦA.hom.app (op ⦋0⦌) (functionSpaceVertexEquiv A E (α.inv ≫ f))))
      rw [← hpt, hx, ← hf, hΦ']
      exact ⟨e⟩
  · rintro ⟨y, ⟨e⟩⟩
    induction y using HomotopyCategory.rec with
    | mk y =>
      refine ⟨HomotopyCategory.mk (θ.app (op ⦋0⦌) y), ?_⟩
      change Nonempty (HomotopyCategory.mk (res'.app (op ⦋0⦌) (θ.app (op ⦋0⦌) y)) ≅
        HomotopyCategory.mk (functionSpaceVertexEquiv A' E f))
      rw [hpt, ← hΦ' (functionSpaceVertexEquiv A' E f), hf]
      exact (nonempty_iso_mk_map_iff ΦA _ _).2 ⟨e⟩

private theorem quasicategory_tensor (A B : SSet.{u}) [A.Quasicategory] [B.Quasicategory] :
    (A ⊗ B).Quasicategory :=
  quasicategory_of_innerFibration (CartesianMonoidalCategory.snd A B)

private theorem admitsFiniteColimits_of_iso {X X' : SSet.{u}} [X.Quasicategory]
    [X'.Quasicategory] (i : X ≅ X') (hX : AdmitsFiniteColimits X) : AdmitsFiniteColimits X' := by
  intro K _ p
  obtain ⟨pBar, hpBar, hc⟩ := hX K (p ≫ i.inv)
  refine ⟨pBar ≫ i.hom, by rw [← Category.assoc, hpBar, Category.assoc, i.inv_hom_id,
    Category.comp_id], ?_⟩
  exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso i.hom) _).2 hc

private theorem isLeftExact_iso_comp_iff {X X' Y : SSet.{u}} [X.Quasicategory]
    [X'.Quasicategory] [Y.Quasicategory] (i : X' ≅ X) (g : X ⟶ Y) :
    IsLeftExact (i.hom ≫ g) ↔ IsLeftExact g := by
  let : X.op.Quasicategory := quasicategory_op
  let : X'.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  have hκ : (Cardinal.aleph0.{u}).IsRegular := Cardinal.isRegular_aleph0
  rw [IsLeftExact, IsLeftExact, isKappaLeftExact_iff_op, isKappaLeftExact_iff_op,
    Functor.map_comp]
  constructor
  · intro h
    have he : SSet.opFunctor.map g =
        SSet.opFunctor.map i.inv ≫ (SSet.opFunctor.map i.hom ≫ SSet.opFunctor.map g) := by
      rw [← Category.assoc, ← Functor.map_comp, i.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
    rw [he]
    exact (isKappaRightExact_of_isIso hκ _).comp h
  · intro h
    exact (isKappaRightExact_of_isIso hκ _).comp h

/-- The section `d ↦ (k, d)` of the projection `K × D ⟶ D` at a vertex `k`. -/
def section_ {K D : SSet.{u}} (k : K _⦋0⦌) : D ⟶ K ⊗ D :=
  CartesianMonoidalCategory.lift (SSet.const k) (𝟙 D)

private theorem isLeftExact_id (X : SSet.{u}) [X.Quasicategory] : IsLeftExact (𝟙 X) := by
  let : X.op.Quasicategory := quasicategory_op
  rw [IsLeftExact, isKappaLeftExact_iff_op, CategoryTheory.Functor.map_id]
  exact isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 _

/-! ### Levelwise left exact functors on `K × D` -/

set_option linter.checkUnivs false in
set_option backward.isDefEq.respectTransparency false in
/-- **Levelwise left exact completion** (the instance of HTT Lemma 6.3.4.2 used in the
proof of HTT Proposition 6.3.4.9, from the explicit hypothesis
`SmallColimitCompletionStatement`). For small quasicategories `K` and `D`, with `D`
admitting finite limits, there are a small quasicategory `D'` with finite limits and
`e₀ : K × D ⟶ D'`, left exact in the second variable, such that for every quasicategory
`Y` with finite limits (in the universe `max u w`) restriction along `e₀` from the left
exact functors `D' ⟶ Y` to `Fun(K × D, Y)` is fully faithful with essential image the
functors that are left exact in the second variable. -/
theorem exists_levelwiseLexCompletion (h : SmallColimitCompletionStatement.{u, w})
    (K D : SSet.{u}) [K.Quasicategory] [D.Quasicategory] (hD : AdmitsFiniteColimits D.op) :
    ∃ (D' : SSet.{u}) (_ : D'.Quasicategory) (e₀ : K ⊗ D ⟶ D'), AdmitsFiniteColimits D'.op ∧
      (∀ k : K _⦋0⦌, IsLeftExact (section_ k ≫ e₀)) ∧
      ∀ (Y : SSet.{max u w}) [Y.Quasicategory], AdmitsFiniteColimits Y.op →
        SimplicialMap.IsFullyFaithful ((leftExactFunctors (IndAmbient.lift.{u, w}.obj D') Y).ι ≫
          (pre (IndAmbient.lift.{u, w}.map e₀)).app Y) ∧
        ∀ f : IndAmbient.lift.{u, w}.obj (K ⊗ D) ⟶ Y,
          (mapHomotopyCategory ((leftExactFunctors (IndAmbient.lift.{u, w}.obj D') Y).ι ≫
              (pre (IndAmbient.lift.{u, w}.map e₀)).app Y)).essImage
              (HomotopyCategory.mk (functionSpaceVertexEquiv _ Y f)) ↔
            ∀ k : K _⦋0⦌, IsLeftExact (IndAmbient.lift.{u, w}.map (section_ k) ≫ f) := by
  let : (K ⊗ D).Quasicategory := quasicategory_tensor K D
  let : (K ⊗ D).op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let ι := K _⦋0⦌ × InitialPushoutCocone D.op
  let shape : ι → SSet.{u} := fun a ↦ a.2.shape
  let cone : ∀ a : ι, simplicialRightCone (shape a) ⟶ (K ⊗ D).op :=
    fun a ↦ a.2.cone ≫ SSet.opFunctor.map (section_ a.1)
  have : ∀ a, (shape a).Finite := fun a ↦ InitialPushoutCocone.finite a.2
  obtain ⟨D₀, _, F, hD₀, -, huniv⟩ := exists_finiteLimitCompletion h (K ⊗ D).op ι shape cone
  let : D₀.op.Quasicategory := quasicategory_op
  let : D₀.op.op.Quasicategory := quasicategory_op
  let e₀ : K ⊗ D ⟶ D₀.op := (opOpIso (K ⊗ D)).inv ≫ SSet.opFunctor.map F
  have hD₀' : AdmitsFiniteColimits D₀.op.op := admitsFiniteColimits_of_iso (opOpIso D₀).symm hD₀
  let V := IndAmbient.lift.{u, w}
  have key : ∀ (Y : SSet.{max u w}) [Y.Quasicategory], AdmitsFiniteColimits Y.op →
      SimplicialMap.IsFullyFaithful ((leftExactFunctors (V.obj D₀.op) Y).ι ≫
        (pre (V.map e₀)).app Y) ∧
      ∀ f : V.obj (K ⊗ D) ⟶ Y,
        (mapHomotopyCategory ((leftExactFunctors (V.obj D₀.op) Y).ι ≫
            (pre (V.map e₀)).app Y)).essImage
            (HomotopyCategory.mk (functionSpaceVertexEquiv _ Y f)) ↔
          ∀ k : K _⦋0⦌, IsLeftExact (V.map (section_ k) ≫ f) := by
    intro Y _ hY
    obtain ⟨hFF₀, hES₀⟩ := huniv Y hY
    let : (V.obj D₀).Quasicategory :=
      (LeanFormalizations.Quasicategories.quasicategory_ulift_iff D₀).2 inferInstance
    let : (V.obj D₀).op.Quasicategory := quasicategory_op
    let : (V.obj D₀.op).Quasicategory :=
      (LeanFormalizations.Quasicategories.quasicategory_ulift_iff D₀.op).2 inferInstance
    let A₀ := (K ⊗ D).op
    let α : V.obj (K ⊗ D) ≅ (V.obj A₀).op :=
      V.mapIso (opOpIso (K ⊗ D)).symm ≪≫ (uliftOpIso.{u, w} A₀).symm
    let β : V.obj D₀.op ≅ (V.obj D₀).op := (uliftOpIso.{u, w} D₀).symm
    have hcomm : V.map e₀ ≫ β.hom = α.hom ≫ SSet.opFunctor.map (V.map F) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    have hmem : ∀ g : (V.obj D₀).op ⟶ Y,
        IsLeftExact ((functionSpaceVertexEquiv _ Y).symm (HomotopyCategory.objEquiv
          (HomotopyCategory.mk (functionSpaceVertexEquiv _ Y g)))) ↔
        IsLeftExact ((functionSpaceVertexEquiv _ Y).symm (HomotopyCategory.objEquiv
          (HomotopyCategory.mk (functionSpaceVertexEquiv _ Y (β.hom ≫ g))))) := by
      intro g
      simp only [HomotopyCategory.objEquiv]
      exact (isLeftExact_iso_comp_iff β g).symm
    obtain ⟨hFF, hES⟩ := restriction_iso_transport (SSet.opFunctor.map (V.map F)) (V.map e₀)
      α β hcomm
      (fun v ↦ IsLeftExact ((functionSpaceVertexEquiv _ Y).symm (HomotopyCategory.objEquiv v)))
      (fun v ↦ IsLeftExact ((functionSpaceVertexEquiv _ Y).symm (HomotopyCategory.objEquiv v)))
      hmem hFF₀
    refine ⟨hFF, fun f ↦ (hES f).trans ((hES₀ _).trans ?_)⟩
    rw [Prod.forall]
    refine forall_congr' fun k ↦ ?_
    rw [isLeftExact_lift_iff hD]
    refine forall_congr' fun q ↦ ?_
    have hkey : V.map (SSet.opFunctor.map (section_ k)) ≫ (opOpIso (V.obj A₀)).inv ≫
        SSet.opFunctor.map (α.inv ≫ f) =
        (uliftOpIso.{u, w} D).inv ≫ SSet.opFunctor.map (V.map (section_ k) ≫ f) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    have hlift : IndAmbient.liftCone.{u, w} (cone (k, q)) =
        IndAmbient.liftCone.{u, w} q.cone ≫ V.map (SSet.opFunctor.map (section_ k)) := by
      change (LeanFormalizations.Quasicategories.uliftJoinStdIso.{u, w} _ ⦋0⦌).inv ≫
          V.map (q.cone ≫ SSet.opFunctor.map (section_ k)) =
        ((LeanFormalizations.Quasicategories.uliftJoinStdIso.{u, w} _ ⦋0⦌).inv ≫ V.map q.cone) ≫
          V.map (SSet.opFunctor.map (section_ k))
      rw [CategoryTheory.Functor.map_comp, Category.assoc]
    rw [hlift, Category.assoc, hkey]
  refine ⟨D₀.op, inferInstance, e₀, hD₀', ?_, key⟩
  -- each `e₀ (k, -)` is left exact: test the identity of `V D₀ᵒᵖ`
  intro k
  let Y := V.obj D₀.op
  let : Y.Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff D₀.op).2 inferInstance
  have hY : AdmitsFiniteColimits Y.op := admitsFiniteColimits_op_ulift hD₀'
  obtain ⟨-, hES⟩ := key Y hY
  have hmemId : functionSpaceVertexEquiv Y Y (𝟙 Y) ∈
      (leftExactFunctors Y Y).obj (op ⦋0⦌) := by
    have hP : IsLeftExact ((functionSpaceVertexEquiv Y Y).symm (HomotopyCategory.objEquiv
        (HomotopyCategory.mk (functionSpaceVertexEquiv Y Y (𝟙 Y))))) := by
      change IsLeftExact ((functionSpaceVertexEquiv Y Y).symm (functionSpaceVertexEquiv Y Y (𝟙 Y)))
      rw [Equiv.symm_apply_apply]
      exact isLeftExact_id Y
    exact (mem_fullSubcategory_obj_zero (fun v ↦ IsLeftExact
      ((functionSpaceVertexEquiv Y Y).symm (HomotopyCategory.objEquiv v))) _).2 hP
  have hres : ((leftExactFunctors Y Y).ι ≫ (pre (V.map e₀)).app Y).app (op ⦋0⦌)
      ⟨_, hmemId⟩ = functionSpaceVertexEquiv _ Y (V.map e₀) := by
    change ((pre (V.map e₀)).app Y).app (op ⦋0⦌) (functionSpaceVertexEquiv Y Y (𝟙 Y)) = _
    rw [functionSpaceVertexEquiv_pre, Category.comp_id]
  have hess := (hES (V.map e₀)).1 ⟨HomotopyCategory.mk ⟨_, hmemId⟩,
    ⟨eqToIso (congrArg HomotopyCategory.mk hres)⟩⟩ k
  rw [← CategoryTheory.Functor.map_comp] at hess
  exact (isLeftExact_ulift_iff _).1 hess

end

end FiniteLimitCompletion

end HigherToposTheory
