module

import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import HigherToposTheory.Chapter6.NegOneTopos

/-!
# Examples for HTT Remark 6.4.1.4 (`(-1)`-topoi)

We give discriminating positive and negative witnesses for `IsNegOneTopos` (HTT Remark 6.4.1.4):

1. **Positive non-trivial witness**: the nerve of the indiscrete groupoid on two objects
   (`IndiscreteBool`, which has two distinct vertices `false ≠ true` and hence is not isomorphic
   to `Δ[0]`) is a `(-1)`-topos, and every morphism between it and `Δ[0]` is a categorical
   equivalence.
2. **Positive witness from `IsNTopos` / `IsInfinityTopos`**: `τ≤-2 𝒮` (the full subcategory of
   `(-2)`-truncated spaces) is a `(-1)`-topos, categorically equivalent to `nerve IndiscreteBool`.
3. **Negative witness 1**: the empty simplicial set `⊥_ SSet` is not a `(-1)`-topos.
4. **Negative witness 2**: the two-point discrete quasicategory `Δ[0] ⨿ Δ[0]` is not a `(-1)`-topos.
5. **Negative witness 3**: the directed interval `Δ[1]` is a weakly contractible quasicategory
   that is not a `(-1)`-topos (its non-invertible arrow prevents a categorical equivalence to
   `Δ[0]`).
-/

open CategoryTheory Limits HigherToposTheory Opposite SSet
open scoped Simplicial

namespace HigherToposTheoryExamples.NegOneTopos

noncomputable section

/-! ### 1. Positive non-trivial witness: the indiscrete groupoid on two objects -/

/-- The indiscrete groupoid on two objects in `Type 1`. -/
structure IndiscreteBool : Type 1 where
  val : ULift.{1} Bool

instance : SmallCategory IndiscreteBool where
  Hom _ _ := PUnit.{2}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

instance : Quiver.IsThin IndiscreteBool :=
  fun _ _ ↦ inferInstanceAs (Subsingleton PUnit.{2})

private def objFalse : IndiscreteBool := ⟨ULift.up false⟩
private def objTrue : IndiscreteBool := ⟨ULift.up true⟩

/-- `nerve IndiscreteBool` has two distinct vertices, so it is not isomorphic to `Δ[0]`. -/
theorem nerve_indiscreteBool_two_distinct_vertices :
    (ComposableArrows.mk₀ objFalse : (nerve IndiscreteBool) _⦋0⦌) ≠
      ComposableArrows.mk₀ objTrue := by
  intro h
  have h' : objFalse = objTrue := congrArg (fun c : ComposableArrows IndiscreteBool 0 ↦ c.obj 0) h
  exact Bool.false_ne_true (congrArg (fun x : IndiscreteBool ↦ x.val.down) h')

/-- Every vertex of `nerve IndiscreteBool` is final. -/
theorem isFinal_nerve_indiscreteBool (x : (nerve IndiscreteBool) _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsFinal (nerve IndiscreteBool) x := by
  intro m f _
  have hmem (i : Fin (m + 2)) :
      stdSimplex.obj₀Equiv.symm i ∈ (SSet.boundary (m + 1)).obj (op ⦋0⦌) := by
    rw [SSet.mem_boundary_iff_notMem_range]
    by_cases hi : i = 0
    · refine ⟨1, ?_⟩
      rintro ⟨a, ha⟩
      change i = 1 at ha
      rw [hi] at ha
      exact Fin.zero_ne_one ha
    · refine ⟨0, ?_⟩
      rintro ⟨a, ha⟩
      exact hi ha
  let objOf : Fin (m + 2) → IndiscreteBool := fun i ↦
    (f.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm i, hmem i⟩).obj 0
  let σ : (nerve IndiscreteBool) _⦋m + 1⦌ :=
    { obj := objOf
      map := fun _ ↦ PUnit.unit }
  refine ⟨SSet.yonedaEquiv.symm σ, ?_⟩
  apply NatTrans.ext
  funext d
  ext ⟨y, hy⟩ j
  have hnat := ConcreteCategory.congr_hom
    (f.naturality (SimplexCategory.const ⦋0⦌ d.unop j).op) ⟨y, hy⟩
  have h0 : (f.app (op ⦋0⦌)
      ((SSet.boundary (m + 1)).toSSet.map (SimplexCategory.const ⦋0⦌ d.unop j).op ⟨y, hy⟩)).obj 0 =
      (f.app d ⟨y, hy⟩).obj j :=
    congrArg (fun c : ComposableArrows IndiscreteBool 0 ↦ c.obj 0) hnat
  have hy' : (SSet.boundary (m + 1)).toSSet.map (SimplexCategory.const ⦋0⦌ d.unop j).op ⟨y, hy⟩ =
      ⟨stdSimplex.obj₀Equiv.symm (y.down.toOrderHom j), hmem (y.down.toOrderHom j)⟩ := by
    apply Subtype.ext
    apply stdSimplex.obj₀Equiv.injective
    rfl
  exact (congrArg (fun v ↦ (f.app (op ⦋0⦌) v).obj 0) hy'.symm).trans h0

/-- `nerve IndiscreteBool` is a non-trivial `(-1)`-topos. -/
theorem isNegOneTopos_nerve_indiscreteBool :
    IsNegOneTopos.{0, 1} (nerve IndiscreteBool) :=
  isNegOneTopos_iff_nonempty_and_forall_isFinal.2
    ⟨⟨ComposableArrows.mk₀ objFalse⟩, isFinal_nerve_indiscreteBool⟩

/-- `nerve IndiscreteBool` is categorically equivalent to `Δ[0]`. -/
theorem categoricalEquivalences_nerve_indiscreteBool_toPoint :
    categoricalEquivalences (stdSimplex.isTerminalObj₀.from (nerve IndiscreteBool)) :=
  isNegOneTopos_nerve_indiscreteBool.categoricalEquivalences_toPoint

/-! ### 2. Positive witness: `τ≤-2 𝒮` is a `(-1)`-topos equivalent to `nerve IndiscreteBool` -/

/-- The `(-2)`-truncated spaces form a `(-1)`-topos, categorically equivalent to
`nerve IndiscreteBool`. -/
theorem exists_categoricalEquivalences_truncatedSpaces_indiscreteBool :
    IsNegOneTopos.{0, 1} (truncatedObjects (-2) spaces.{0}).toSSet ∧
      ∃ e : (truncatedObjects (-2) spaces.{0}).toSSet ⟶ nerve IndiscreteBool,
        categoricalEquivalences e := by
  let : (Δ[0] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 0
  let eSpaces : PresheafAmbient.presheaves.{0, 1} (Δ[0] : SSet.{0}) ≅ spaces.{0} :=
    (uliftFunctorSelfIso.{1} (printedPresheaves _) : _ ≅ printedPresheaves _) ≪≫
      presheaves.pointIso
  let : (truncatedObjects (-2) spaces.{0}).toSSet.Quasicategory := fullSubcategory_quasicategory _
  have hS : IsNegOneTopos.{0, 1} (truncatedObjects (-2) spaces.{0}).toSSet :=
    (isNegOneTopos_truncatedPresheaves.{0, 1} (Δ[0] : SSet.{0})).of_categoricalEquivalences
      (categoricalEquivalences.of_isIso (truncatedObjectsIsoOfIso eSpaces (-2)).hom)
  exact ⟨hS, hS.exists_categoricalEquivalences isNegOneTopos_nerve_indiscreteBool⟩

/-! ### 3. Negative witness 1: the empty simplicial set is not a `(-1)`-topos -/

/-- The empty simplicial set `⊥_ SSet` is not a `(-1)`-topos. -/
theorem not_isNegOneTopos_initial : ¬ IsNegOneTopos.{0, 1} (⊥_ SSet.{1}) := by
  intro h
  obtain ⟨v⟩ := h.nonempty
  have hbot := ((SSet.Subcomplex.isInitialBot (X := (Δ[0] : SSet.{1}))).uniqueUpToIso
    initialIsInitial).inv.app (op ⦋0⦌) v
  exact hbot.property

/-! ### 4. Negative witness 2: the two-point discrete quasicategory is not a `(-1)`-topos -/

/-- The two-point discrete simplicial set `Δ[0] ⨿ Δ[0]` is not a `(-1)`-topos. -/
theorem not_isNegOneTopos_coprod_stdSimplex_zero :
    ¬ IsNegOneTopos.{0, 1} ((Δ[0] : SSet.{1}) ⨿ (Δ[0] : SSet.{1})) := by
  intro h
  let X : SSet.{1} := (Δ[0] : SSet.{1}) ⨿ (Δ[0] : SSet.{1})
  let pt : (Δ[0] : SSet.{1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let v0 : X _⦋0⦌ := (coprod.inl : (Δ[0] : SSet.{1}) ⟶ X).app (op ⦋0⦌) pt
  let v1 : X _⦋0⦌ := (coprod.inr : (Δ[0] : SSet.{1}) ⟶ X).app (op ⦋0⦌) pt
  obtain ⟨e, h₁, h₀⟩ := (h.isFinal v1).exists_hom v0
  let constFalse : (Δ[0] : SSet.{1}) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{1} Bool) :=
    { app := fun _ ↦ TypeCat.ofHom (fun _ ↦ ULift.up false) }
  let constTrue : (Δ[0] : SSet.{1}) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{1} Bool) :=
    { app := fun _ ↦ TypeCat.ofHom (fun _ ↦ ULift.up true) }
  let φ : X ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{1} Bool) :=
    coprod.desc constFalse constTrue
  have h1' : φ.app (op ⦋0⦌) (X.δ 1 e) = φ.app (op ⦋1⦌) e :=
    ConcreteCategory.congr_hom (φ.naturality (SimplexCategory.δ (1 : Fin 2)).op) e
  have h0' : φ.app (op ⦋0⦌) (X.δ 0 e) = φ.app (op ⦋1⦌) e :=
    ConcreteCategory.congr_hom (φ.naturality (SimplexCategory.δ (0 : Fin 2)).op) e
  rw [h₁] at h1'
  rw [h₀] at h0'
  have heq : (φ.app (op ⦋0⦌) v0).down = (φ.app (op ⦋0⦌) v1).down :=
    congrArg ULift.down (h1'.trans h0'.symm)
  have hf : (φ.app (op ⦋0⦌) v0).down = false := by
    have := ConcreteCategory.congr_hom
      (NatTrans.congr_app (coprod.inl_desc constFalse constTrue) (op ⦋0⦌)) pt
    exact congrArg ULift.down this
  have ht : (φ.app (op ⦋0⦌) v1).down = true := by
    have := ConcreteCategory.congr_hom
      (NatTrans.congr_app (coprod.inr_desc constFalse constTrue) (op ⦋0⦌)) pt
    exact congrArg ULift.down this
  exact Bool.false_ne_true (hf.symm.trans (heq.trans ht))

/-! ### 5. Negative witness 3: `Δ[1]` is not a `(-1)`-topos -/

/-- The directed interval `Δ[1]` is not a `(-1)`-topos: although weakly contractible, its unique
map `Δ[1] ⟶ Δ[0]` is not a categorical equivalence. -/
theorem not_isNegOneTopos_stdSimplex_one : ¬ IsNegOneTopos.{0, 1} (Δ[1] : SSet.{1}) := fun h ↦
  SimplicialMap.not_isCategoricalEquivalence_stdSimplex_one_toPoint
    h.isCategoricalEquivalence_toPoint

end

end HigherToposTheoryExamples.NegOneTopos
