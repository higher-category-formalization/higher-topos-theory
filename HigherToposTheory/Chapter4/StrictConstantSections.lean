module

public import HigherToposTheory.Chapter4.StrictCanonicalSections
public import HigherToposTheory.Chapter5.ConstantDiagramUndercategories

import all HigherToposTheory.Chapter3.RelativeNerve
import all HigherToposTheory.Chapter4.StrictCanonicalSections
import all HigherToposTheory.Chapter5.ConstantDiagramUndercategories

/-!
# Sections of a constant strict diagram

For a constant diagram the relative nerve is a product over the indexing
nerve. Its sections are the actual simplicial mapping space. The canonical
section induced by the identity family becomes the constant-map diagonal.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite SSet MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory hiding lift
open LeanFormalizations.Quasicategories HigherToposTheory.FunctorAccessibility
open scoped Simplicial

namespace HigherToposTheory.RelativeNerve

set_option backward.isDefEq.respectTransparency false

universe u
variable {C : Type u} [SmallCategory C] (A : SSet.{u})

/-- In the constant diagram every prefix is the restriction of the final value. -/
private theorem constantPrefix {n : ℕ} (s : Simplex ((Functor.const C).obj A) n)
    (j : Fin (n + 1)) :
    s.value j = stdSimplex.map (prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
      s.value (Fin.last n) := by
  have h := s.compatible (Fin.le_last j)
  rw [Functor.const_obj_map] at h
  change _ = s.value j ≫ 𝟙 A at h
  exact (h.trans (Category.comp_id (s.value j))).symm

/-- The second projection of the relative nerve of a constant diagram. -/
def constantValue : relativeNerve ((Functor.const C).obj A) ⟶ A where
  app _ := ↾fun s => SSet.yonedaEquiv (s.value (Fin.last _))
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro s
    let j := f.unop.toOrderHom (Fin.last e.unop.len)
    change SSet.yonedaEquiv (stdSimplex.map (prefixRestriction f.unop (Fin.last e.unop.len)) ≫
      s.value j) = A.map f (SSet.yonedaEquiv (s.value (Fin.last d.unop.len)))
    rw [constantPrefix A s j, ← Category.assoc, ← Functor.map_comp]
    have h : prefixRestriction f.unop (Fin.last e.unop.len) ≫
        prefixInclusion (Nat.le_of_lt_succ j.isLt) = f.unop := by
      ext i : 3
      rfl
    rw [h]
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    have hnat := SSet.yonedaEquiv_symm_naturality_left f.unop
      (SSet.yonedaEquiv (s.value (Fin.last d.unop.len)))
    rw [Equiv.symm_apply_apply] at hnat
    exact hnat

private theorem constantValue_simplex (d : SimplexCategoryᵒᵖ) (σ : ComposableArrows C d.unop.len)
    (x : A.obj d) :
    (constantValue A).app d (constFamilySimplex (𝟙 ((Functor.const C).obj A)) σ x) = x := by
  obtain ⟨⟨n⟩⟩ := d
  change SSet.yonedaEquiv (stdSimplex.map (prefixInclusion (le_refl n)) ≫
    SSet.yonedaEquiv.symm x ≫ 𝟙 A) = x
  have h : prefixInclusion (le_refl n) = 𝟙 ⦋n⦌ := by
    ext i : 3
    rfl
  rw [h, SSet.stdSimplex.{u}.map_id, Category.id_comp, Category.comp_id, Equiv.apply_symm_apply]

private theorem constantSimplex_ext {d : SimplexCategoryᵒᵖ}
    {s t : (relativeNerve ((Functor.const C).obj A)).obj d}
    (hb : s.base = t.base) (hv : (constantValue A).app d s = (constantValue A).app d t) : s = t := by
  refine Simplex.ext_value hb (fun j => heq_of_eq ?_)
  rw [constantPrefix A s j, constantPrefix A t j]
  change SSet.yonedaEquiv (s.value (Fin.last d.unop.len)) =
    SSet.yonedaEquiv (t.value (Fin.last d.unop.len)) at hv
  exact congrArg (_ ≫ ·) (SSet.yonedaEquiv.injective hv)

/-- Pair a base chain with an arbitrary simplex of the constant value. -/
def constantPair : nerve C ⊗ A ⟶ relativeNerve ((Functor.const C).obj A) where
  app _ := ↾fun x => constFamilySimplex (𝟙 _) x.1 x.2
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply constantSimplex_ext A
    · rfl
    · let s := constFamilySimplex (𝟙 ((Functor.const C).obj A)) x.1 x.2
      change (constantValue A).app e (constFamilySimplex (𝟙 _) ((nerve C).map f x.1) (A.map f x.2)) =
        (constantValue A).app e ((relativeNerve _).map f s)
      rw [constantValue_simplex]
      have h := congrArg (fun g => g s) ((constantValue (C := C) A).naturality f)
      change (constantValue A).app e ((relativeNerve _).map f s) =
        A.map f ((constantValue A).app d s) at h
      rw [h, constantValue_simplex]

theorem constantPair_projection :
    constantPair A ≫ relativeNerveProjection ((Functor.const C).obj A) = fst (nerve C) A := rfl

theorem constantPair_value :
    constantPair (C := C) A ≫ constantValue A = snd (nerve C) A := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  exact constantValue_simplex A d x.1 x.2

abbrev constantSections :=
  sectionSpace (relativeNerveProjection ((Functor.const C).obj A)) (𝟙 (nerve C))

/-- Evaluate a section at its constant value, keeping the full parameter. -/
def constantSectionMap : constantSections (C := C) A ⟶ (ihom (nerve C)).obj A :=
  pullback.fst _ _ ≫ (ihom (nerve C)).map (constantValue A)

private theorem constantSectionMap_uncurry {T : SSet.{u}} (f : T ⟶ constantSections (C := C) A) :
    uncurry (f ≫ constantSectionMap (C := C) A) =
      (sectionSpaceHomEquiv (relativeNerveProjection ((Functor.const C).obj A)) (𝟙 (nerve C)) T f).val ≫ constantValue A := by
  rw [constantSectionMap, ← Category.assoc, uncurry_natural_right]
  rfl

/-- A family of maps into the value defines a section over the identity. -/
def constantSectionInverse : (ihom (nerve C)).obj A ⟶ constantSections (C := C) A :=
  (sectionSpaceHomEquiv (relativeNerveProjection ((Functor.const C).obj A)) (𝟙 (nerve C)) _).symm
    ⟨CartesianMonoidalCategory.lift (fst _ _) (uncurry (𝟙 _)) ≫ constantPair A, by
      rw [Category.assoc, constantPair_projection, CartesianMonoidalCategory.lift_fst, Category.comp_id]⟩

/-- The mapping-space description is an isomorphism of simplicial sets. -/
def constantSectionIso : constantSections (C := C) A ≅ (ihom (nerve C)).obj A where
  hom := constantSectionMap A
  inv := constantSectionInverse A
  hom_inv_id := by
    apply (sectionSpaceHomEquiv (relativeNerveProjection ((Functor.const C).obj A)) (𝟙 (nerve C)) _).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter, constantSectionInverse, Equiv.apply_symm_apply,
      ← Category.assoc]
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    apply constantSimplex_ext A
    · exact (congrArg (fun f => f.app d x) (sectionSpaceHomEquiv (relativeNerveProjection ((Functor.const C).obj A)) (𝟙 (nerve C)) _ (𝟙 _)).property).symm
    · have h := constantSectionMap_uncurry A (𝟙 (constantSections (C := C) A))
      rw [Category.id_comp] at h
      change (constantValue A).app d (constFamilySimplex (𝟙 _) x.1 ((uncurry (𝟙 ((ihom (nerve C)).obj A))).app d
        (x.1, (constantSectionMap (C := C) A).app d x.2))) = _
      rw [constantValue_simplex]
      change ((nerve C ◁ constantSectionMap A) ≫ uncurry (𝟙 ((ihom (nerve C)).obj A))).app d x = _
      rw [← uncurry_natural_left, Category.comp_id, h]
      rfl
  inv_hom_id := by
    apply uncurry_injective
    rw [constantSectionMap_uncurry, constantSectionInverse, Equiv.apply_symm_apply,
      Category.assoc, constantPair_value, CartesianMonoidalCategory.lift_snd]

/-- The identity family induces precisely the constant-diagram map. -/
theorem constantSectionIso_diagonal :
    constFamilySection (Over.mk (𝟙 (nerve C))) (𝟙 ((Functor.const C).obj A)) ≫
      (constantSectionIso A).hom = constantDiagramMap (nerve C) A := by
  apply uncurry_injective
  rw [constantSectionIso, constantSectionMap_uncurry, constantDiagramMap, uncurry_curry]
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  let t := 𝟙 ((Functor.const C).obj A)
  change (constantValue A).app d
    ((sectionSpaceHomEquiv (relativeNerveProjection ((Functor.const C).obj A)) (𝟙 (nerve C)) A
      (constFamilySection (Over.mk (𝟙 (nerve C))) t)).val.app d x) = x.2
  exact (congrArg (fun z => (constantValue A).app d z)
    (constFamilySection_family_app (Over.mk (𝟙 (nerve C))) t d x.1 x.2)).trans
    (constantValue_simplex A d x.1 x.2)

/-- For a simplicial indexing shape with exactly one simplex in every
degree, evaluation at its vertex is inverse to the constant-diagram map. -/
theorem constantDiagramMap_isIso_of_subsingleton {B : SSet.{u}}
    (b : B _⦋0⦌) (h : ∀ d, Subsingleton (B.obj d)) :
    IsIso (constantDiagramMap B A) := by
  refine ⟨⟨evalAtVertex b A, constantDiagramMap_eval b, ?_⟩⟩
  apply uncurry_injective
  rw [constantDiagramMap, uncurry_natural_left, uncurry_curry, whiskerLeft_snd,
    ← Category.id_comp (evalAtVertex b A), comp_evalAtVertex]
  have he : snd B ((ihom B).obj A) ≫
      CartesianMonoidalCategory.lift (SSet.const b) (𝟙 ((ihom B).obj A)) = 𝟙 _ := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (@Subsingleton.elim _ (h d) _ _) rfl
  rw [← Category.assoc, he, Category.id_comp]

end HigherToposTheory.RelativeNerve
