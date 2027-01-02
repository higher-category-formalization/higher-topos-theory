module

public import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
public import Mathlib.AlgebraicTopology.Quasicategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Full subcategories of quasicategories

[HTT §1.2.11, p. 44](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=62)
defines the full subcategory on a collection of objects of the homotopy
category by a pullback along the nerve of the corresponding ordinary full
subcategory. The comparison with the subcomplex on those vertices is
degreewise and applies to any simplicial set.

The restriction proof in `fullSubcategory` generalizes the [shared finalVertices argument](https://github.com/higher-category-formalization/lean-formalizations/blob/ef41125e018cd5ba13a5779955f73d09c939f747/LeanFormalizations/Quasicategories/FinalVertices.lean#L14-L35)
adapted from [unaoya's fullSubcomplexOnVertices in SerrePositivity](https://github.com/unaoya/SerrePositivity/blob/d5ba1dd6c7b8fe902324105c69cf61dc4124e6ac/SerrePositivity/InfinityCategories/Kerodon/TheHomotopyTheoryOfInfinityCategories/TruncatedObjectsAndHigherHomotopyCategories/TerminalVertices.lean#L24-L33)
at `d5ba1dd6c7b8fe902324105c69cf61dc4124e6ac`. This modified fragment
uses an object predicate on the homotopy category and reverses the map
rewrites. It is under Apache-2.0 as reproduced in
`LICENSES/lean-formalizations-Apache-2.0.txt`.

The regression checks that the shared final-vertex subcomplex is the
special case of the final-vertex predicate.
-/

public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- The full subcomplex on the vertices selected by an object predicate on the
homotopy category. -/
@[expose]
def fullSubcategory (C : SSet.{u}) (P : ObjectProperty C.HomotopyCategory) : C.Subcomplex where
  obj d := { x | ∀ v : ⦋0⦌ ⟶ d.unop, P (SSet.HomotopyCategory.mk (C.map v.op x)) }
  map f := by
    intro x hx v
    rw [← Functor.map_comp_apply, ← Quiver.Hom.op_unop f, ← op_comp]
    exact hx (v ≫ f.unop)

theorem mem_fullSubcategory_obj {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
    {d : SimplexCategoryᵒᵖ} (x : C.obj d) :
    x ∈ (fullSubcategory C P).obj d ↔
      ∀ v : ⦋0⦌ ⟶ d.unop, P (SSet.HomotopyCategory.mk (C.map v.op x)) :=
  Iff.rfl

/-- A vertex belongs to the full subcategory precisely when its homotopy-category
object satisfies the predicate. -/
@[simp]
theorem mem_fullSubcategory_obj_zero {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
    (x : C _⦋0⦌) :
    x ∈ (fullSubcategory C P).obj (op ⦋0⦌) ↔ P (SSet.HomotopyCategory.mk x) := by
  rw [mem_fullSubcategory_obj]
  constructor
  · intro hx
    simpa using hx (𝟙 ⦋0⦌)
  · intro hx v
    have hv : v = 𝟙 ⦋0⦌ :=
      SimplexCategory.Hom.ext_zero_left _ _ (Subsingleton.elim (α := Fin 1) _ _)
    simpa [hv] using hx

/-- A 1-simplex belongs to a full subcategory precisely when both of its endpoints
satisfy the object predicate. -/
theorem mem_fullSubcategory_obj_one {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
    (e : C _⦋1⦌) :
    e ∈ (fullSubcategory C P).obj (op ⦋1⦌) ↔
      P (SSet.HomotopyCategory.mk (C.map (SimplexCategory.δ (1 : Fin 2)).op e)) ∧
      P (SSet.HomotopyCategory.mk (C.map (SimplexCategory.δ (0 : Fin 2)).op e)) := by
  rw [mem_fullSubcategory_obj]
  constructor
  · intro h
    exact ⟨h (SimplexCategory.δ 1), h (SimplexCategory.δ 0)⟩
  · rintro ⟨h₀, h₁⟩ v
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, v = SimplexCategory.const ⦋0⦌ ⦋1⦌ i :=
      SimplexCategory.exists_eq_const_of_zero v
    have hcases : i = 0 ∨ i = 1 := by omega
    rcases hcases with h | h
    · have hv : v = SimplexCategory.δ (1 : Fin 2) :=
        hi.trans ((congrArg (SimplexCategory.const ⦋0⦌ ⦋1⦌) h).trans
          SimplexCategory.δ_one_eq_const.symm)
      exact Eq.mpr (congrArg
        (fun w : ⦋0⦌ ⟶ ⦋1⦌ ↦ P (SSet.HomotopyCategory.mk (C.map w.op e))) hv) h₀
    · have hv : v = SimplexCategory.δ (0 : Fin 2) :=
        hi.trans ((congrArg (SimplexCategory.const ⦋0⦌ ⦋1⦌) h).trans
          SimplexCategory.δ_zero_eq_const.symm)
      exact Eq.mpr (congrArg
        (fun w : ⦋0⦌ ⟶ ⦋1⦌ ↦ P (SSet.HomotopyCategory.mk (C.map w.op e))) hv) h₁

/-- A map lands in a full subcomplex if its vertex map lands in that subcomplex. -/
theorem range_le_fullSubcategory_of_vertices {K C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) (f : K ⟶ C)
    (h : ∀ x : K _⦋0⦌, P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) x))) :
    SSet.Subcomplex.range f ≤ fullSubcategory C P := by
  rintro d _ ⟨x, rfl⟩ v
  rw [← NatTrans.naturality_apply]
  exact h (K.map v.op x)

/-- A map out of a join lands in a Book full subcategory when its restrictions
to both factors do. -/
theorem simplicialJoin_range_le_fullSubcategory {K Y C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) (g : simplicialJoin K Y ⟶ C)
    (hK : SSet.Subcomplex.range (simplicialJoinInl K Y ≫ g) ≤ fullSubcategory C P)
    (hY : SSet.Subcomplex.range (simplicialJoinInr K Y ≫ g) ≤ fullSubcategory C P) :
    SSet.Subcomplex.range g ≤ fullSubcategory C P := by
  apply range_le_fullSubcategory_of_vertices P g
  intro v
  apply (mem_fullSubcategory_obj_zero P _).1
  rcases simplicialJoin_vertex_mem_range K Y v with ⟨k, rfl⟩ | ⟨y, rfl⟩
  · exact hK _ ⟨k, rfl⟩
  · exact hY _ ⟨y, rfl⟩

/-- The nerve of the inclusion of the ordinary full subcategory of the
homotopy category. -/
@[expose]
def fullSubcategoryNerveInclusion (C : SSet.{u}) (P : ObjectProperty C.HomotopyCategory) :
    nerve P.FullSubcategory ⟶ nerve C.HomotopyCategory :=
  nerveMap P.ι

/-- The simplicial pullback defining the full subcategory in HTT §1.2.11. -/
@[expose]
noncomputable def fullSubcategoryPullback (C : SSet.{u})
    (P : ObjectProperty C.HomotopyCategory) : SSet.{u} :=
  pullback (nerveAdjunction.unit.app C) (fullSubcategoryNerveInclusion C P)

/-- At degree zero the actual adjunction unit sends each vertex to its object in the
homotopy category. Naturality reduces the calculation to the representing point. -/
theorem nerveAdjunction_unit_vertex {C : SSet.{u}} (x : C _⦋0⦌) :
    nerveEquiv ((nerveAdjunction.unit.app C).app (op ⦋0⦌) x) =
      SSet.HomotopyCategory.mk x := by
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm x
  let v : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  have hv : p.app (op ⦋0⦌) v = x := SSet.yonedaEquiv.apply_symm_apply x
  have hp := congrArg
    (fun f : (Δ[0] : SSet.{u}) ⟶ nerve C.HomotopyCategory ↦ nerveEquiv (f.app (op ⦋0⦌) v))
    (nerveAdjunction.unit.naturality p)
  calc
    _ = nerveEquiv ((nerveAdjunction.unit.app C).app (op ⦋0⦌) (p.app (op ⦋0⦌) v)) :=
      congrArg (fun t ↦ nerveEquiv ((nerveAdjunction.unit.app C).app (op ⦋0⦌) t)) hv.symm
    _ = (SSet.mapHomotopyCategory p).obj (nerveEquiv
        ((nerveAdjunction.unit.app (Δ[0] : SSet.{u})).app (op ⦋0⦌) v)) := hp
    _ = (SSet.mapHomotopyCategory p).obj (SSet.HomotopyCategory.mk v) :=
      congrArg (SSet.mapHomotopyCategory p).obj (Subsingleton.elim _ _)
    _ = SSet.HomotopyCategory.mk x := congrArg SSet.HomotopyCategory.mk hv

private theorem nerveAdjunction_unit_obj_vertex {C : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    (x : C.obj d) (v : ⦋0⦌ ⟶ d.unop) :
    ((nerveAdjunction.unit.app C).app d x).obj (v.toOrderHom 0) =
      SSet.HomotopyCategory.mk (C.map v.op x) := by
  have h := congrArg nerveEquiv ((nerveAdjunction.unit.app C).naturality_apply v.op x)
  exact h.symm.trans (nerveAdjunction_unit_vertex _)

variable (C : SSet.{u}) (P : ObjectProperty C.HomotopyCategory)

private theorem fullSubcategoryNerveInclusion_app_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((fullSubcategoryNerveInclusion C P).app d) := by
  intro x y h
  change x ⋙ P.ι = y ⋙ P.ι at h
  refine CategoryTheory.Functor.ext (fun i ↦
    ObjectProperty.FullSubcategory.ext (CategoryTheory.Functor.congr_obj h i)) ?_
  intro i j f
  apply P.ι.map_injective
  have w := CategoryTheory.Functor.congr_hom h f
  change P.ι.map (x.map f) = eqToHom (CategoryTheory.Functor.congr_obj h i) ≫
    P.ι.map (y.map f) ≫ eqToHom (CategoryTheory.Functor.congr_obj h j).symm at w
  simpa only [Functor.map_comp, eqToHom_map] using w

private instance : Mono (fullSubcategoryNerveInclusion C P) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  exact (mono_iff_injective _).2 (fullSubcategoryNerveInclusion_app_injective C P d)

/-- Each simplex of the full subcategory has a canonical lift of its unit image
to the nerve of the ordinary full subcategory. -/
private noncomputable def fullSubcategoryNerveLift :
    (fullSubcategory C P : SSet.{u}) ⟶ nerve P.FullSubcategory where
  app d := TypeCat.ofHom fun x ↦ P.lift ((nerveAdjunction.unit.app C).app d x.1) fun i ↦ by
    let v := SimplexCategory.const ⦋0⦌ d.unop i
    exact (nerveAdjunction_unit_obj_vertex x.1 v).symm ▸ x.2 v
  naturality {d e} f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply fullSubcategoryNerveInclusion_app_injective C P e
    exact (nerveAdjunction.unit.app C).naturality_apply f x.1

private theorem fullSubcategoryNerveLift_comm :
    (fullSubcategory C P).ι ≫ nerveAdjunction.unit.app C =
      fullSubcategoryNerveLift C P ≫ fullSubcategoryNerveInclusion C P := by
  rfl

/-- The canonical inclusion of the full subcomplex is the pullback projection. -/
private theorem fullSubcategory_isPullback :
    IsPullback (fullSubcategory C P).ι (fullSubcategoryNerveLift C P)
      (nerveAdjunction.unit.app C) (fullSubcategoryNerveInclusion C P) := by
  let lift : ∀ s : PullbackCone (nerveAdjunction.unit.app C) (fullSubcategoryNerveInclusion C P),
      s.pt ⟶ (fullSubcategory C P : SSet.{u}) := fun s ↦ SSet.Subcomplex.lift s.fst (by
    rintro d _ ⟨x, rfl⟩ v
    rw [← nerveAdjunction_unit_obj_vertex]
    have h := congrArg (fun f : s.pt ⟶ nerve C.HomotopyCategory ↦ f.app d x) s.condition
    change (nerveAdjunction.unit.app C).app d (s.fst.app d x) =
      (fullSubcategoryNerveInclusion C P).app d (s.snd.app d x) at h
    rw [h]
    exact ((s.snd.app d x).obj (v.toOrderHom 0)).property)
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (fullSubcategoryNerveLift_comm C P)
    lift (fun _ ↦ rfl) ?_ ?_)
  · intro s
    let η : C ⟶ nerve C.HomotopyCategory := nerveAdjunction.unit.app C
    have hs : s.fst ≫ η = s.snd ≫ fullSubcategoryNerveInclusion C P := s.condition
    apply (cancel_mono (fullSubcategoryNerveInclusion C P)).mp
    calc
      (lift s ≫ fullSubcategoryNerveLift C P) ≫ fullSubcategoryNerveInclusion C P =
          lift s ≫ (fullSubcategoryNerveLift C P ≫ fullSubcategoryNerveInclusion C P) :=
        Category.assoc _ _ _
      _ = lift s ≫ ((fullSubcategory C P).ι ≫ η) := rfl
      _ = (lift s ≫ (fullSubcategory C P).ι) ≫ η :=
        (Category.assoc _ _ _).symm
      _ = s.snd ≫ fullSubcategoryNerveInclusion C P := hs
  · intro s m hm _
    exact (cancel_mono (fullSubcategory C P).ι).mp hm

/-- The vertex-defined full subcomplex is canonically isomorphic to the
pullback of the nerve inclusion along the homotopy-category adjunction unit. -/
noncomputable def fullSubcategoryPullbackIso :
    (fullSubcategory C P : SSet.{u}) ≅ fullSubcategoryPullback C P :=
  (fullSubcategory_isPullback C P).isoPullback

/-- The comparison is over the original simplicial set via the canonical
inclusion of the full subcomplex. -/
@[reassoc (attr := simp)]
theorem fullSubcategoryPullbackIso_hom_fst :
    (fullSubcategoryPullbackIso C P).hom ≫
        pullback.fst (nerveAdjunction.unit.app C) (fullSubcategoryNerveInclusion C P) =
      (fullSubcategory C P).ι :=
  (fullSubcategory_isPullback C P).isoPullback_hom_fst

/-- The full subcategory of an ∞-category in HTT §1.2.11 is the subcomplex
spanned by the selected objects of its homotopy category. -/
@[expose]
noncomputable def quasicategoryFullSubcategoryPullbackIso [C.Quasicategory] :
    (fullSubcategory C P : SSet.{u}) ≅ fullSubcategoryPullback C P :=
  fullSubcategoryPullbackIso C P

end HigherToposTheory
