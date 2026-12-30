module

public import HigherToposTheory.Chapter4.PointwiseKanExtensionExistence
import HigherToposTheory.Chapter1.FullSubcategory
import LeanFormalizations.Quasicategories.JoinExtensions
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks

/-!
# Comma simplicial sets of full subcategories

[HTT Notation 4.3.2.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=289)
(April 9, 2017, printed p. 271) defines the comma simplicial set by the
pullback of the overcategory projection. It identifies the comma simplicial
set at a vertex with the full subcategory of arrows whose sources belong to
the designated subcategory.
-/

public section

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.PointwiseKanExtension

noncomputable section

variable {K C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)

private theorem fullSubcategory_preimage_eq {X : SSet.{u}} (f : X ⟶ C) :
    (fullSubcategory C P).preimage f =
      fullSubcategory X (P.inverseImage (SSet.mapHomotopyCategory f)) := by
  ext d x
  change f.app d x ∈ (fullSubcategory C P).obj d ↔ _
  simp only [mem_fullSubcategory_obj, ObjectProperty.prop_inverseImage_iff,
    SSet.mapHomotopyCategory_obj_mk, NatTrans.naturality_apply]

/-- The full subcategory of the overcategory on cone vertices whose sources lie in `P`. -/
abbrev overcategoryFullSubcategory (p : K ⟶ C) : (simplicialOvercategory p).Subcomplex :=
  fullSubcategory (simplicialOvercategory p)
    (P.inverseImage (SSet.mapHomotopyCategory (simplicialOvercategoryProjection p)))

/-- The source of a cone in the selected full subcategory, valued in the original full
subcategory. -/
def overcategoryFullSubcategorySource (p : K ⟶ C) :
    (overcategoryFullSubcategory P p : SSet.{u}) ⟶ (fullSubcategory C P : SSet.{u}) :=
  SSet.Subcomplex.homOfLE (fullSubcategory_preimage_eq P (simplicialOvercategoryProjection p)).symm.le ≫
    (fullSubcategory C P).fromPreimage (simplicialOvercategoryProjection p)

@[reassoc (attr := simp)]
theorem overcategoryFullSubcategorySource_ι (p : K ⟶ C) :
    overcategoryFullSubcategorySource P p ≫ (fullSubcategory C P).ι =
      (overcategoryFullSubcategory P p).ι ≫ simplicialOvercategoryProjection p := by
  simp [overcategoryFullSubcategorySource]

/-- **HTT Notation 4.3.2.1.** The actual comma pullback `C₀/p` is the full subcategory
of `C/p` on cone vertices whose sources lie in `C₀`. -/
def overcategoryFullSubcategoryIso (p : K ⟶ C) :
    (overcategoryFullSubcategory P p : SSet.{u}) ≅ relativeLink (fullSubcategory C P).ι p :=
  SSet.Subcomplex.eqToIso (fullSubcategory_preimage_eq P (simplicialOvercategoryProjection p)).symm ≪≫
    (fullSubcategory C P).preimageIsoPullback (simplicialOvercategoryProjection p)

@[reassoc (attr := simp)]
theorem overcategoryFullSubcategoryIso_hom_fst (p : K ⟶ C) :
    (overcategoryFullSubcategoryIso P p).hom ≫ pullback.fst _ _ =
      (overcategoryFullSubcategory P p).ι := by
  simp [overcategoryFullSubcategoryIso, SSet.Subcomplex.eqToIso]

@[reassoc (attr := simp)]
theorem overcategoryFullSubcategoryIso_hom_source (p : K ⟶ C) :
    (overcategoryFullSubcategoryIso P p).hom ≫ linkProjection (fullSubcategory C P).ι p =
      overcategoryFullSubcategorySource P p := by
  simp [overcategoryFullSubcategoryIso, overcategoryFullSubcategorySource, SSet.Subcomplex.eqToIso]

/-- The comparison identifies the actual joined evaluation with the evaluation of the
included full subcategory. -/
theorem overcategoryFullSubcategoryIso_evaluation (p : K ⟶ C) :
    simplicialJoinBifunctor.map ((overcategoryFullSubcategoryIso P p).hom ×ₘ 𝟙 K) ≫
        linkEvaluation (fullSubcategory C P).ι p =
      (simplicialOvercategoryHomEquiv p _ (overcategoryFullSubcategory P p).ι).val := by
  rw [linkEvaluation_on_probe, overcategoryFullSubcategoryIso_hom_fst]

/-- The directed edge represented by a vertex of the overcategory of a point. -/
@[expose]
def overcategoryPointEdge (x : C _⦋0⦌)
    (a : (simplicialOvercategory (SSet.yonedaEquiv.symm x)) _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ C :=
  (simplicialJoinStdIso 0 0).inv ≫ (simplicialOvercategoryVertexEquiv (SSet.yonedaEquiv.symm x) a).val

@[reassoc]
theorem overcategoryPointEdge_source (x : C _⦋0⦌)
    (a : (simplicialOvercategory (SSet.yonedaEquiv.symm x)) _⦋0⦌) :
    SSet.stdSimplex.δ (1 : Fin 2) ≫ overcategoryPointEdge x a =
      SSet.yonedaEquiv.symm ((simplicialOvercategoryProjection (SSet.yonedaEquiv.symm x)).app
        (op ⦋0⦌) a) := by
  have h : SSet.stdSimplex.δ (1 : Fin 2) =
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom := by
    rw [simplicialJoinStdIso_inl, ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
    exact LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl.symm
  rw [overcategoryPointEdge, h, Category.assoc, Iso.hom_inv_id_assoc,
    simplicialOvercategoryVertexEquiv_apply_val,
    ← simplicialOvercategoryProjection_homEquiv]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem joinPoints_target :
    simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      SSet.stdSimplex.δ (0 : Fin 2) := by
  rw [simplicialJoinStdIso_inr, ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
  exact LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr

@[reassoc]
theorem overcategoryPointEdge_target (x : C _⦋0⦌)
    (a : (simplicialOvercategory (SSet.yonedaEquiv.symm x)) _⦋0⦌) :
    SSet.stdSimplex.δ (0 : Fin 2) ≫ overcategoryPointEdge x a = SSet.yonedaEquiv.symm x := by
  rw [overcategoryPointEdge, ← joinPoints_target, Category.assoc, Iso.hom_inv_id_assoc]
  exact (simplicialOvercategoryVertexEquiv (SSet.yonedaEquiv.symm x) a).property

/-- Vertices of the overcategory of a point are the edges with that target. -/
def overcategoryPointEdgeEquiv (x : C _⦋0⦌) :
    (simplicialOvercategory (SSet.yonedaEquiv.symm x)) _⦋0⦌ ≃
      {e : (Δ[1] : SSet.{u}) ⟶ C // SSet.stdSimplex.δ (0 : Fin 2) ≫ e = SSet.yonedaEquiv.symm x} where
  toFun a := ⟨overcategoryPointEdge x a, overcategoryPointEdge_target x a⟩
  invFun e := (simplicialOvercategoryVertexEquiv (SSet.yonedaEquiv.symm x)).symm
    ⟨(simplicialJoinStdIso 0 0).hom ≫ e.val, by
      rw [← Category.assoc, joinPoints_target, e.property]⟩
  left_inv a := by
    apply (simplicialOvercategoryVertexEquiv (SSet.yonedaEquiv.symm x)).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    change (simplicialJoinStdIso 0 0).hom ≫ overcategoryPointEdge x a = _
    rw [overcategoryPointEdge, Iso.hom_inv_id_assoc]
  right_inv e := by
    apply Subtype.ext
    change (simplicialJoinStdIso 0 0).inv ≫
      ((simplicialOvercategoryVertexEquiv (SSet.yonedaEquiv.symm x))
        ((simplicialOvercategoryVertexEquiv (SSet.yonedaEquiv.symm x)).symm _)).val = e.val
    rw [Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]

@[simp]
theorem overcategoryPointEdgeEquiv_apply_val (x : C _⦋0⦌)
    (a : (simplicialOvercategory (SSet.yonedaEquiv.symm x)) _⦋0⦌) :
    (overcategoryPointEdgeEquiv x a).val = overcategoryPointEdge x a := by
  unfold overcategoryPointEdgeEquiv
  rfl

/-- At a vertex, the full subcategory condition tests the actual source of the edge into
the chosen target. -/
theorem mem_overcategoryFullSubcategory_obj_zero_iff_source (x : C _⦋0⦌)
    (a : (simplicialOvercategory (SSet.yonedaEquiv.symm x)) _⦋0⦌) :
    a ∈ (overcategoryFullSubcategory P (SSet.yonedaEquiv.symm x)).obj (op ⦋0⦌) ↔
      P (SSet.HomotopyCategory.mk (SSet.yonedaEquiv
        (SSet.stdSimplex.δ (1 : Fin 2) ≫ overcategoryPointEdge x a))) := by
  rw [mem_fullSubcategory_obj_zero, overcategoryPointEdge_source, Equiv.apply_symm_apply]
  rfl

end

end HigherToposTheory.PointwiseKanExtension
