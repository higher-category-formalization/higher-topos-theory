module

public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter2.SimplicialSubcategoryNerve
public import HigherToposTheory.Chapter6.SlicePresentability
public import LeanFormalizations.Quasicategories.RightExactColimits
public import HigherToposTheory.Chapter5.TwoVariableHomEdges
public import HigherToposTheory.Chapter5.SubcategoryLimitTransfer
import all HigherToposTheory.Chapter5.TwoVariableHomEdges

/-!
# Compactly generated ∞-categories

[HTT §5.5.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=519) (April 9, 2017, printed
pp. 501–504) introduces κ-compactly generated ∞-categories and the subcategories `Pr^R_κ` and
`Pr^L_κ` of `\widehat{Cat}_∞`.

## Universes

As for `prLOp` (HTT Definition 5.5.3.1), the smallness universe is `u` and the ambient universe
is `max u v`. The subcategories below are subcomplexes of `catInfinity.{max u v}`, whose vertices
are the quasicategories in `SSet.{max u v}`. At `v = u + 1` this is
`largeCatInfinity.{u} = \widehat{Cat}_∞`, the large form used by the source.

## Statements

* Definition 5.5.7.1. `IsKappaCompactlyGeneratedQuasicategory`: presentable and κ-accessible.
  `IsCompactlyGeneratedQuasicategory` is the case `κ = ω`.
* Definition 5.5.7.5. `prRKappa`: κ-compactly generated ∞-categories and κ-continuous functors
  that preserve small limits. `largePrRKappa` is the large specialization.
* Notation 5.5.7.7. `prLKappa`: κ-compactly generated ∞-categories and functors that preserve
  small colimits and κ-compact objects, and `catRexKappa`: ∞-categories with κ-small colimits
  and functors preserving κ-small colimits (`\widehat{Cat}_∞^{Rex(κ)}`). The restriction of
  `Pr^L ≃ (Pr^R)^op` to `Pr^L_κ ≃ (Pr^R_κ)^op` asserted there is not formalized here.

All three are instances of `catInfinitySubcategory P R`: the simplices of `catInfinity` all of
whose vertices satisfy `P` and all of whose edges represent functors satisfying `R`
(`catInfinity.EdgeSatisfies`). Membership of vertices and edges
is characterized by `mem_catInfinitySubcategory_zero_iff` and
`mem_catInfinitySubcategory_one_iff`, and a map into `catInfinity` factors through the
subcategory exactly when its vertices and edges do (`range_le_catInfinitySubcategory_iff`).
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Definition 5.5.7.1 -/

/-- **HTT Definition 5.5.7.1.** A quasicategory `C : SSet.{v}` is `κ`-compactly generated (at
smallness universe `u`) if it is presentable and `κ`-accessible. The regularity of `κ` is part
of `κ`-accessibility. -/
@[expose] def IsKappaCompactlyGeneratedQuasicategory (C : SSet.{v}) (κ : Cardinal.{u}) : Prop :=
  IsPresentableQuasicategory.{u, v} C ∧ IsKappaAccessibleQuasicategory.{v, u, u} C κ

/-- **HTT Definition 5.5.7.1 (`κ = ω`).** A compactly generated quasicategory. -/
abbrev IsCompactlyGeneratedQuasicategory (C : SSet.{v}) : Prop :=
  IsKappaCompactlyGeneratedQuasicategory.{u, v} C Cardinal.aleph0.{u}

/-- Preservation of limit diagrams of `u`-small shape. -/
@[expose] def PreservesSmallLimitDiagrams {B C : SSet.{v}} (f : B ⟶ C) : Prop :=
  ∀ {K : SSet.{v}} [FunctorToTypes.Small.{u} K] (q : simplicialJoin (Δ[0] : SSet.{v}) K ⟶ B),
    IsLimitDiagram q → IsLimitDiagram (q ≫ f)

/-! ### Edges of `Cat∞` as functors -/

namespace catInfinity

/-- An edge `e` of `Cat∞` satisfies `R` if the functor it represents does (HTT Remark 3.0.0.4),
for any presentation of `e` with prescribed endpoints. -/
@[expose] def EdgeSatisfies (R : ∀ C D : SmallQuasicategory.{u}, (C.1 ⟶ D.1) → Prop)
    (e : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u}) : Prop :=
  ∀ (C D : SmallQuasicategory.{u})
    (f : CoherentNerveEdge (show catInfinitySimplicial.{u} from C) D), f.val = e →
      R C D (edgeEquiv C D f)

theorem edgeSatisfies_iff {R : ∀ C D : SmallQuasicategory.{u}, (C.1 ⟶ D.1) → Prop}
    {C D : SmallQuasicategory.{u}} (f : CoherentNerveEdge (show catInfinitySimplicial.{u} from C) D) :
    EdgeSatisfies R f.val ↔ R C D (edgeEquiv C D f) := by
  refine ⟨fun h ↦ h C D f rfl, fun h C' D' f' hf' ↦ ?_⟩
  have hC : C' = C := f'.property.1.symm.trans (hf' ▸ f.property.1)
  have hD : D' = D := f'.property.2.symm.trans (hf' ▸ f.property.2)
  subst hC hD
  rwa [Subtype.ext hf']

/-- The constant edge at a small quasicategory represents its identity functor. -/
theorem edgeEquiv_constantNerveEdge (C : SmallQuasicategory.{u}) :
    edgeEquiv C C (constantNerveEdge (show catInfinitySimplicial.{u} from C)) = 𝟙 C.1 := by
  change homVertexEquiv C C (coherentNerveEdgeEquiv (C := catInfinitySimplicial.{u}) C C
      (constantNerveEdge (C := catInfinitySimplicial.{u}) C)) = 𝟙 C.1
  have h := coherentNerveEdgeEquiv_constantNerveEdge (C := catInfinitySimplicial.{u}) C
  erw [h]
  change (homPointEquiv C C).symm
      ((SSet.unitHomEquiv _).symm (SSet.unitHomEquiv _ (eId SSet.{u + 1} C))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_eq, homPointEquiv_id]

end catInfinity

/-! ### Subcategories of `Cat∞` cut out by conditions on objects and functors -/

private theorem map_map_apply {X : SSet.{u}} {n m k : SimplexCategoryᵒᵖ} (α : n ⟶ m) (β : m ⟶ k)
    (σ : X.obj n) : X.map β (X.map α σ) = X.map (α ≫ β) σ := by
  rw [CategoryTheory.Functor.map_comp]; rfl

private theorem map_id_apply' {X : SSet.{u}} {n : SimplexCategoryᵒᵖ} (σ : X.obj n) :
    X.map (𝟙 n) σ = σ := by
  rw [CategoryTheory.Functor.map_id]; rfl

/-- The subcomplex of `catInfinity.{u}` of simplices whose vertices satisfy `P` and whose edges
represent functors satisfying `R`: the subcategory spanned by these objects and morphisms
(HTT §1.2.11). -/
@[expose] def catInfinitySubcategory (P : SmallQuasicategory.{u} → Prop)
    (R : ∀ C D : SmallQuasicategory.{u}, (C.1 ⟶ D.1) → Prop) :
    (catInfinity.{u}).Subcomplex where
  obj n := { σ |
    (∀ i : ⦋0⦌ ⟶ n.unop, P (catInfinity.vertexEquiv (catInfinity.{u}.map i.op σ))) ∧
    (∀ θ : ⦋1⦌ ⟶ n.unop,
      catInfinity.EdgeSatisfies R (SSet.yonedaEquiv.symm (catInfinity.{u}.map θ.op σ))) }
  map {n m} α σ hσ := by
    refine ⟨fun i ↦ ?_, fun θ ↦ ?_⟩
    · have h := hσ.1 (i ≫ α.unop)
      rwa [op_comp, Quiver.Hom.op_unop, ← map_map_apply] at h
    · have h := hσ.2 (θ ≫ α.unop)
      rwa [op_comp, Quiver.Hom.op_unop, ← map_map_apply] at h

/-- A map into `Cat∞` factors through `catInfinitySubcategory P R` exactly when its vertices
satisfy `P` and its edges represent functors satisfying `R`. -/
theorem range_le_catInfinitySubcategory_iff {P : SmallQuasicategory.{u} → Prop}
    {R : ∀ C D : SmallQuasicategory.{u}, (C.1 ⟶ D.1) → Prop} {T : SSet.{u + 1}}
    (χ : T ⟶ catInfinity.{u}) :
    Subcomplex.range χ ≤ catInfinitySubcategory P R ↔
      (∀ x : T _⦋0⦌, P (catInfinity.vertexEquiv (χ.app _ x))) ∧
        ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ T, catInfinity.EdgeSatisfies R (e ≫ χ) := by
  constructor
  · intro h
    refine ⟨fun x ↦ ?_, fun e ↦ ?_⟩
    · have hx := (h (op ⦋0⦌) ⟨x, rfl⟩).1 (𝟙 _)
      rwa [op_id, map_id_apply'] at hx
    · have he := (h (op ⦋1⦌) ⟨SSet.yonedaEquiv e, rfl⟩).2 (𝟙 _)
      rwa [op_id, map_id_apply', ← SSet.yonedaEquiv_symm_comp,
        Equiv.symm_apply_apply] at he
  · rintro ⟨hP, hR⟩ n _ ⟨τ, rfl⟩
    refine ⟨fun i ↦ ?_, fun θ ↦ ?_⟩
    · have hnat : catInfinity.{u}.map i.op (χ.app n τ) = χ.app _ (T.map i.op τ) :=
        (ConcreteCategory.congr_hom (χ.naturality i.op) τ).symm
      rw [hnat]
      exact hP _
    · have hnat : catInfinity.{u}.map θ.op (χ.app n τ) = χ.app _ (T.map θ.op τ) :=
        (ConcreteCategory.congr_hom (χ.naturality θ.op) τ).symm
      rw [hnat, ← SSet.yonedaEquiv_symm_comp]
      exact hR _

/-- `catInfinitySubcategory P R` is edge-determined: a map into `Cat∞` factors through it as soon
as each of its edges does. Limits in it are therefore computed by
`isLimitDiagram_of_isEdgeDeterminedSubcomplex`. -/
theorem catInfinitySubcategory_isEdgeDetermined (P : SmallQuasicategory.{u} → Prop)
    (R : ∀ C D : SmallQuasicategory.{u}, (C.1 ⟶ D.1) → Prop) :
    IsEdgeDeterminedSubcomplex (catInfinitySubcategory P R) := by
  intro T χ h
  rw [range_le_catInfinitySubcategory_iff]
  refine ⟨fun x ↦ ?_, fun e ↦ ?_⟩
  · have hx := ((range_le_catInfinitySubcategory_iff _).1
      (h (SSet.const x))).1 (SSet.stdSimplex.obj₀Equiv.symm 0)
    rwa [SSet.const_comp, SSet.const_app, SimplexCategory.const_eq_id, op_id,
      map_id_apply'] at hx
  · have he := ((range_le_catInfinitySubcategory_iff _).1 (h e)).2 (𝟙 _)
    rwa [Category.id_comp] at he

/-- The constant edge at a small quasicategory satisfies `R` when its identity functor does. -/
theorem catInfinity.edgeSatisfies_const {R : ∀ C D : SmallQuasicategory.{u}, (C.1 ⟶ D.1) → Prop}
    (C : SmallQuasicategory.{u}) (hR : R C C (𝟙 C.1)) :
    catInfinity.EdgeSatisfies R
      (SSet.const (catInfinity.vertexEquiv.symm C) : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u}) :=
  (catInfinity.edgeSatisfies_iff (constantNerveEdge (C := catInfinitySimplicial.{u}) C)).2
    (by rw [catInfinity.edgeEquiv_constantNerveEdge]; exact hR)

private theorem zero_to_one_cases (i : ⦋0⦌ ⟶ ⦋1⦌) :
    i = SimplexCategory.δ 1 ∨ i = SimplexCategory.δ 0 := by
  rw [SimplexCategory.eq_const_of_zero i]
  generalize i.toOrderHom 0 = a
  fin_cases a
  · left; ext x; fin_cases x; rfl
  · right; ext x; fin_cases x; rfl

private theorem one_to_one_cases (θ : ⦋1⦌ ⟶ ⦋1⦌) :
    θ = 𝟙 _ ∨ ∃ i : ⦋0⦌ ⟶ ⦋1⦌, θ = SimplexCategory.σ 0 ≫ i := by
  have hm : θ.toOrderHom 0 ≤ θ.toOrderHom 1 := θ.toOrderHom.monotone (by decide)
  obtain ⟨a, ha⟩ : ∃ a, θ.toOrderHom 0 = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, θ.toOrderHom 1 = b := ⟨_, rfl⟩
  rw [ha, hb] at hm
  fin_cases a <;> fin_cases b
  · right
    refine ⟨SimplexCategory.const _ _ 0, ?_⟩
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext x; fin_cases x
    exacts [ha, hb]
  · left
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext x; fin_cases x
    exacts [ha, hb]
  · exact absurd hm (by decide)
  · right
    refine ⟨SimplexCategory.const _ _ 1, ?_⟩
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext x; fin_cases x
    exacts [ha, hb]

/-- A vertex of `Cat∞` lies in `catInfinitySubcategory P R` exactly when it satisfies `P`,
provided identity functors of objects satisfying `P` satisfy `R`. -/
theorem mem_catInfinitySubcategory_zero_iff {P : SmallQuasicategory.{u} → Prop}
    {R : ∀ C D : SmallQuasicategory.{u}, (C.1 ⟶ D.1) → Prop} (hid : ∀ C, P C → R C C (𝟙 C.1))
    (x : catInfinity.{u} _⦋0⦌) :
    x ∈ (catInfinitySubcategory P R).obj (op ⦋0⦌) ↔ P (catInfinity.vertexEquiv x) := by
  constructor
  · intro h
    have hx := h.1 (𝟙 _)
    rwa [op_id, map_id_apply'] at hx
  · intro hx
    refine ⟨fun i ↦ ?_, fun θ ↦ ?_⟩
    · rwa [Subsingleton.elim i (𝟙 _), op_id, map_id_apply']
    · have hc : SSet.yonedaEquiv.symm (catInfinity.{u}.map θ.op x) = SSet.const x := by
        rw [← SSet.yonedaEquiv_symm_naturality_left]
        have hpt : (SSet.yonedaEquiv.symm x : (Δ[0] : SSet.{u + 1}) ⟶ catInfinity.{u}) =
            SSet.const x := (Equiv.symm_apply_eq _).2 (SSet.yonedaEquiv_const x).symm
        rw [hpt, SSet.comp_const]
      rw [hc, ← Equiv.symm_apply_apply catInfinity.vertexEquiv x]
      exact catInfinity.edgeSatisfies_const _ (hid _ hx)

/-- An edge of `Cat∞` with prescribed endpoints lies in `catInfinitySubcategory P R` exactly when
its endpoints satisfy `P` and the functor it represents satisfies `R`, provided identity functors
of objects satisfying `P` satisfy `R`. -/
theorem mem_catInfinitySubcategory_one_iff {P : SmallQuasicategory.{u} → Prop}
    {R : ∀ C D : SmallQuasicategory.{u}, (C.1 ⟶ D.1) → Prop} (hid : ∀ C, P C → R C C (𝟙 C.1))
    {C D : SmallQuasicategory.{u}}
    (f : CoherentNerveEdge (show catInfinitySimplicial.{u} from C) D) :
    SSet.yonedaEquiv f.val ∈ (catInfinitySubcategory P R).obj (op ⦋1⦌) ↔
      P C ∧ P D ∧ R C D (catInfinity.edgeEquiv C D f) := by
  have h0 : catInfinity.{u}.map (SimplexCategory.δ (1 : Fin 2)).op (SSet.yonedaEquiv f.val) =
      catInfinity.vertexEquiv.symm C := by
    rw [SSet.yonedaEquiv_naturality]; exact (Equiv.eq_symm_apply _).2 f.property.1
  have h1 : catInfinity.{u}.map (SimplexCategory.δ (0 : Fin 2)).op (SSet.yonedaEquiv f.val) =
      catInfinity.vertexEquiv.symm D := by
    rw [SSet.yonedaEquiv_naturality]; exact (Equiv.eq_symm_apply _).2 f.property.2
  have hconst (i : ⦋0⦌ ⟶ ⦋1⦌) :
      SSet.yonedaEquiv.symm
          (catInfinity.{u}.map (SimplexCategory.σ 0 ≫ i).op (SSet.yonedaEquiv f.val)) =
        SSet.const (catInfinity.{u}.map i.op (SSet.yonedaEquiv f.val)) := by
    rw [SSet.yonedaEquiv_naturality, Equiv.symm_apply_eq, SSet.yonedaEquiv_naturality,
      CategoryTheory.Functor.map_comp, Category.assoc]
    have hpt : SSet.stdSimplex.map i ≫ f.val =
        SSet.const (SSet.yonedaEquiv (SSet.stdSimplex.map i ≫ f.val)) :=
      SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_const])
    rw [hpt, SSet.comp_const, SSet.yonedaEquiv_const]
  have hP (i : ⦋0⦌ ⟶ ⦋1⦌) (hC : P C) (hD : P D) :
      P (catInfinity.vertexEquiv (catInfinity.{u}.map i.op (SSet.yonedaEquiv f.val))) := by
    rcases zero_to_one_cases i with rfl | rfl
    · rwa [h0, Equiv.apply_symm_apply]
    · rwa [h1, Equiv.apply_symm_apply]
  constructor
  · rintro ⟨hV, hE⟩
    have hC := hV (SimplexCategory.δ 1)
    have hD := hV (SimplexCategory.δ 0)
    rw [h0, Equiv.apply_symm_apply] at hC
    rw [h1, Equiv.apply_symm_apply] at hD
    refine ⟨hC, hD, ?_⟩
    have h := hE (𝟙 _)
    rw [op_id, map_id_apply', Equiv.symm_apply_apply] at h
    exact (catInfinity.edgeSatisfies_iff f).1 h
  · rintro ⟨hC, hD, hR⟩
    refine ⟨fun i ↦ hP i hC hD, fun θ ↦ ?_⟩
    rcases one_to_one_cases θ with rfl | ⟨i, rfl⟩
    · rw [op_id, map_id_apply', Equiv.symm_apply_apply]
      exact (catInfinity.edgeSatisfies_iff f).2 hR
    · rw [hconst]
      have hv := hP i hC hD
      rw [← Equiv.symm_apply_apply catInfinity.vertexEquiv
        (catInfinity.{u}.map i.op (SSet.yonedaEquiv f.val))]
      exact catInfinity.edgeSatisfies_const _ (hid _ hv)

/-! ### `catInfinitySubcategory` as the nerve of a simplicial subcategory -/

/-- The predicate on vertices of the hom objects of `catInfinitySimplicial` induced by a
predicate on functors. -/
abbrev catInfinity.vertexPredicate (R : ∀ C D : SmallQuasicategory.{u}, (C.1 ⟶ D.1) → Prop) :
    ∀ C D : catInfinitySimplicial.{u}, (C ⟶[SSet.{u + 1}] D) _⦋0⦌ → Prop :=
  fun C D v ↦ R C D (catInfinity.homVertexEquiv C D v)

/-- `catInfinitySubcategory P R` is the subcategory `nerveSubcategory` of the simplicial nerve
`catInfinity` for the induced predicate on enriched vertices. -/
theorem catInfinitySubcategory_eq_nerveSubcategory (P : SmallQuasicategory.{u} → Prop)
    (R : ∀ C D : SmallQuasicategory.{u}, (C.1 ⟶ D.1) → Prop) :
    catInfinitySubcategory P R =
      nerveSubcategory (C := catInfinitySimplicial.{u}) P (catInfinity.vertexPredicate R) :=
  rfl

theorem catInfinity.homVertexEquiv_idVertex (C : SmallQuasicategory.{u}) :
    catInfinity.homVertexEquiv C C (idVertex (C := catInfinitySimplicial.{u}) C) = 𝟙 C.1 := by
  refine (Equiv.eq_symm_apply _).1 ?_
  exact congrArg (SSet.unitHomEquiv _) (catInfinity.homPointEquiv_id C).symm

theorem catInfinity.homVertexEquiv_compVertex {C D E : SmallQuasicategory.{u}}
    (v : (C ⟶[SSet.{u + 1}] D) _⦋0⦌) (w : (D ⟶[SSet.{u + 1}] E) _⦋0⦌) :
    catInfinity.homVertexEquiv C E (compVertex (C := catInfinitySimplicial.{u}) v w) =
      catInfinity.homVertexEquiv C D v ≫ catInfinity.homVertexEquiv D E w := by
  have h := catInfinity.homVertexEquiv_symm_comp (catInfinity.homVertexEquiv C D v)
    (catInfinity.homVertexEquiv D E w)
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  exact (Equiv.eq_symm_apply _).1 h

/-- A predicate on functors closed under identities and composition gives the data of a
simplicial subcategory of `catInfinitySimplicial`. -/
theorem catInfinity.isSimplicialSubcategoryData {P : SmallQuasicategory.{u} → Prop}
    {R : ∀ C D : SmallQuasicategory.{u}, (C.1 ⟶ D.1) → Prop} (hid : ∀ C, P C → R C C (𝟙 C.1))
    (hcomp : ∀ {C D E : SmallQuasicategory.{u}}, P C → P D → P E → ∀ (f : C.1 ⟶ D.1)
      (g : D.1 ⟶ E.1), R C D f → R D E g → R C E (f ≫ g)) :
    IsSimplicialSubcategoryData (C := catInfinitySimplicial.{u}) P
      (catInfinity.vertexPredicate R) where
  id C hC :=
    (congrArg (R C C) (catInfinity.homVertexEquiv_idVertex C)).mpr (hid C hC)
  comp {C _ E} hC hD hE v w hv hw :=
    (congrArg (R C E) (catInfinity.homVertexEquiv_compVertex v w)).mpr
      (hcomp hC hD hE _ _ hv hw)

/-- **The simplicial subcategory of `Cat∞^Δ` and its nerve.** For predicates `P` on small
quasicategories and `R` on functors, closed under identities and composition, the simplicial
nerve of the simplicial subcategory of `catInfinitySimplicial` on `P` whose mapping spaces are
spanned by the functors satisfying `R` is isomorphic to `catInfinitySubcategory P R`, compatibly
with the inclusions into `catInfinity`. -/
theorem catInfinitySubcategory_nerveIso {P : SmallQuasicategory.{u} → Prop}
    {R : ∀ C D : SmallQuasicategory.{u}, (C.1 ⟶ D.1) → Prop}
    (h : IsSimplicialSubcategoryData (C := catInfinitySimplicial.{u}) P
      (catInfinity.vertexPredicate R)) :
    ∃ e : simplicialNerveFunctor.obj h.simplicialSubcategory ≅
        (catInfinitySubcategory P R : SSet.{u + 1}),
      e.hom ≫ (catInfinitySubcategory P R).ι =
        simplicialNerveFunctor.map h.simplicialSubcategoryInclusion :=
  ⟨h.simplicialSubcategoryNerveIso, h.simplicialSubcategoryNerveIso_hom_ι⟩

/-! ### Definition 5.5.7.5 and Notation 5.5.7.7 -/

/-- **HTT Definition 5.5.7.5.** `Pr^R_κ ⊆ Cat∞`: the subcategory of `catInfinity.{max u v}`
whose objects are the `κ`-compactly generated quasicategories (at smallness universe `u`) and
whose morphisms are the `κ`-continuous functors preserving `u`-small limits. At `v = u + 1` it
is the subcategory of `\widehat{Cat}_∞` of the source (`largePrRKappa`). -/
@[expose] def prRKappa (κ : Cardinal.{u}) : (catInfinity.{max u v}).Subcomplex :=
  catInfinitySubcategory.{max u v}
    (fun C ↦ IsKappaCompactlyGeneratedQuasicategory.{u, max u v} C.1 κ)
    (fun _ _ G ↦ IsSmallKappaContinuous.{max u v, u, u} G κ ∧ PreservesSmallLimitDiagrams.{u} G)

/-- **HTT Definition 5.5.7.5 (large form)** `Pr^R_κ ⊆ \widehat{Cat}_∞`. -/
abbrev largePrRKappa (κ : Cardinal.{u}) : (largeCatInfinity.{u}).Subcomplex :=
  prRKappa.{u, u + 1} κ

/-- `Pr^R_κ` is edge-determined, so limits in it are transferred from `Cat∞` by
`isLimitDiagram_of_isEdgeDeterminedSubcomplex`. -/
theorem prRKappa_isEdgeDetermined (κ : Cardinal.{u}) :
    IsEdgeDeterminedSubcomplex (prRKappa.{u, v} κ) :=
  catInfinitySubcategory_isEdgeDetermined _ _

/-- **HTT Notation 5.5.7.7.** `Pr^L_κ ⊆ Cat∞`: the subcategory of `catInfinity.{max u v}` whose
objects are the `κ`-compactly generated quasicategories and whose morphisms are the functors
preserving `u`-small colimits and `κ`-compact objects. -/
@[expose] def prLKappa (κ : Cardinal.{u}) : (catInfinity.{max u v}).Subcomplex :=
  catInfinitySubcategory.{max u v}
    (fun C ↦ IsKappaCompactlyGeneratedQuasicategory.{u, max u v} C.1 κ)
    (fun _ _ F ↦ PresheafAmbient.PreservesSmallColimits.{u} F ∧
      ∀ x, IsKappaCompactObject.{max u v, u, u} κ x →
        IsKappaCompactObject.{max u v, u, u} κ (F.app (op ⦋0⦌) x))

/-- The objects and functors of `Pr^L_κ` are closed under identities and composition, so they
form a simplicial subcategory of `catInfinitySimplicial.{max u v}`. -/
theorem prLKappa_isSimplicialSubcategoryData (κ : Cardinal.{u}) :
    IsSimplicialSubcategoryData (C := catInfinitySimplicial.{max u v})
      (fun C ↦ IsKappaCompactlyGeneratedQuasicategory.{u, max u v} C.1 κ)
      (catInfinity.vertexPredicate fun _ _ F ↦ PresheafAmbient.PreservesSmallColimits.{u} F ∧
        ∀ x, IsKappaCompactObject.{max u v, u, u} κ x →
          IsKappaCompactObject.{max u v, u, u} κ (F.app (op ⦋0⦌) x)) :=
  catInfinity.isSimplicialSubcategoryData
    (fun _ _ ↦ ⟨fun q hq ↦ (congrArg IsColimitDiagram (Category.comp_id q)).mpr hq,
      fun _ hx ↦ hx⟩)
    (fun _ _ _ _ _ hf hg ↦ ⟨fun q hq ↦
      (congrArg IsColimitDiagram (Category.assoc q _ _)).mp (hg.1 _ (hf.1 _ hq)),
      fun x hx ↦ hg.2 _ (hf.2 x hx)⟩)

/-- **HTT Notation 5.5.7.7, simplicial form.** The simplicial subcategory of
`catInfinitySimplicial` underlying `Pr^L_κ`: κ-compactly generated quasicategories, with mapping
spaces spanned by the functors preserving small colimits and κ-compact objects. -/
abbrev prLKappaSimplicial (κ : Cardinal.{u}) : SmallSimplicialCategory.{max u v + 1} :=
  (prLKappa_isSimplicialSubcategoryData.{u, v} κ).simplicialSubcategory

/-- The simplicial nerve of `prLKappaSimplicial κ` is `Pr^L_κ`, compatibly with the inclusions
into `catInfinity`. -/
@[expose] def prLKappaNerveIso (κ : Cardinal.{u}) :
    simplicialNerveFunctor.obj (prLKappaSimplicial.{u, v} κ) ≅
      (prLKappa.{u, v} κ : SSet.{max u v + 1}) :=
  (prLKappa_isSimplicialSubcategoryData.{u, v} κ).simplicialSubcategoryNerveIso

theorem prLKappaNerveIso_hom_ι (κ : Cardinal.{u}) :
    (prLKappaNerveIso.{u, v} κ).hom ≫ (prLKappa.{u, v} κ).ι =
      simplicialNerveFunctor.map
        (prLKappa_isSimplicialSubcategoryData.{u, v} κ).simplicialSubcategoryInclusion :=
  (prLKappa_isSimplicialSubcategoryData.{u, v} κ).simplicialSubcategoryNerveIso_hom_ι

/-- **HTT Notation 5.5.7.7 (large form)** `Pr^L_κ ⊆ \widehat{Cat}_∞`. -/
abbrev largePrLKappa (κ : Cardinal.{u}) : (largeCatInfinity.{u}).Subcomplex :=
  prLKappa.{u, u + 1} κ

/-- **HTT Notation 5.5.7.7.** `Cat∞^{Rex(κ)}`: the subcategory of `catInfinity.{w}` whose objects
admit `κ`-small colimits and whose morphisms preserve `κ`-small colimits. At `w = u + 1` this
is `\widehat{Cat}_∞^{Rex(κ)}`, and at `w = u` it is the small `Cat∞^{Rex(κ)}`. -/
@[expose] def catRexKappa (κ : Cardinal.{u}) : (catInfinity.{w}).Subcomplex :=
  catInfinitySubcategory.{w}
    (fun C ↦ LeanFormalizations.Quasicategories.HasKappaSmallColimits C.1 κ)
    (fun _ _ F ↦ LeanFormalizations.Quasicategories.PreservesKappaSmallColimits F κ)

end

end HigherToposTheory
