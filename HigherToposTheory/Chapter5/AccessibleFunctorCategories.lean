module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter4.FullSubcategoryFactorization
public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter6.SlicePresentability

import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.KappaContinuity
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms

/-!
# Accessible functor ∞-categories

[HTT Definition 5.4.2.5, Remark 5.4.2.6, and Notation 5.4.2.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=444)
(April 9, 2017, printed pp. 425–426).

For accessible ∞-categories `C` and `D` (relative to smallness universe `u`, inside an ambient
simplicial universe `v`), a functor `F : C ⟶ D` is **accessible**
(`AccessibleFunctors.IsAccessibleFunctor.{u, v} F`) if it is `κ`-continuous for some `u`-small
regular cardinal `κ` (`IsSmallKappaContinuous.{v, u, u} F κ`).
The accessible functor ∞-category `Fun^A(C, D)` (`accessibleFunctors.{u, v} C D`) is the full
subcategory of `Fun(C, D) = functorSimplicialSet C D = (ihom C).obj D` spanned by the accessible
functors.

## Main declarations

* `AccessibleFunctors.IsAccessibleFunctor`: a functor `F : C ⟶ D` is accessible (HTT Definition
  5.4.2.5) if it is `κ`-continuous for some `u`-small regular cardinal `κ`, together with closure
  under monotonicity, identity, composition, natural equivalence (`AreHomotopic`), and categorical
  equivalences.
* `accessibleFunctorProperty` and `accessibleFunctors`: the replete object property and full
  subcategory `Fun^A(C, D) ⊆ Fun(C, D)` of accessible functors (HTT Notation 5.4.2.12).
* `accessibleFunctors_quasicategory`, `isFullyFaithful_accessibleFunctors_ι`,
  `isClosedUnderIsomorphisms_accessibleFunctorProperty`, `mem_accessibleFunctors_of_iso`:
  `Fun^A(C, D)` is a replete full sub-quasicategory of `Fun(C, D)`.
* `accessibleFunctorsVertexEquiv` and `accessibleFunctorsEdgeEquiv`: characterizations of the
  vertices (accessible functors) and edges (natural transformations between accessible functors)
  of `Fun^A(C, D)`.
* `functorSimplicialSetComp` and `accessibleFunctorsComp`: internal composition
  `Fun^A(C, D) ⊗ Fun^A(D, E) ⟶ Fun^A(C, E)`, along with `accessibleFunctorsPre`,
  `accessibleFunctorsPost`, and `accessibleFunctorsIdVertex`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open MorphismProperty Opposite SSet
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

namespace AccessibleFunctors

/-! ### Section 1: Closure and invariance of small `κ`-continuity -/

/-- A `κ`-continuous functor is `τ`-continuous for every regular cardinal `τ ≥ κ`
(HTT Definition 5.4.2.5). -/
theorem isSmallKappaContinuous_of_le {C D : SSet.{v}} {F : C ⟶ D} {κ τ : Cardinal.{u}}
    (hF : IsSmallKappaContinuous.{v, u, w} F κ) (hτ : τ.IsRegular) (h : κ ≤ τ) :
    IsSmallKappaContinuous.{v, u, w} F τ where
  domain := hF.domain.of_le hτ h
  codomain := hF.codomain
  preserves_colimit hK c hc := hF.preserves_colimit (hK.of_le hF.domain.isRegular h) c hc

/-- The identity functor on a quasicategory admitting small `κ`-filtered colimits is
`κ`-continuous. -/
theorem isSmallKappaContinuous_id {C : SSet.{v}} {κ : Cardinal.{u}}
    (hC : HasSmallKappaFilteredColimits.{v, u, w} C κ) :
    IsSmallKappaContinuous.{v, u, w} (𝟙 C) κ where
  domain := hC
  codomain := hC.quasicategory
  preserves_colimit {K} _ _ c hc :=
    (congrArg (IsColimitDiagram (K := K)) (Category.comp_id c)).mpr hc

/-- The composite of two `κ`-continuous functors is `κ`-continuous. -/
theorem isSmallKappaContinuous_comp {C D E : SSet.{v}} {κ : Cardinal.{u}}
    {F : C ⟶ D} {G : D ⟶ E}
    (hF : IsSmallKappaContinuous.{v, u, w} F κ)
    (hG : IsSmallKappaContinuous.{v, u, w} G κ) :
    IsSmallKappaContinuous.{v, u, w} (F ≫ G) κ where
  domain := hF.domain
  codomain := hG.codomain
  preserves_colimit {K} _ hK c hc :=
    (congrArg (IsColimitDiagram (K := K)) (Category.assoc c F G)).mp
      (hG.preserves_colimit hK _ (hF.preserves_colimit hK c hc))

/-- Functors continuous at regular cardinals `κ` and `τ` compose to a functor continuous at the
regular cardinal `max κ τ`. -/
theorem isSmallKappaContinuous_comp_max {C D E : SSet.{v}} {κ τ : Cardinal.{u}}
    {F : C ⟶ D} {G : D ⟶ E}
    (hF : IsSmallKappaContinuous.{v, u, w} F κ)
    (hG : IsSmallKappaContinuous.{v, u, w} G τ) :
    IsSmallKappaContinuous.{v, u, w} (F ≫ G) (max κ τ) := by
  rcases le_total κ τ with h | h
  · rw [max_eq_right h]
    exact isSmallKappaContinuous_comp (isSmallKappaContinuous_of_le hF hG.domain.isRegular h) hG
  · rw [max_eq_left h]
    exact isSmallKappaContinuous_comp hF (isSmallKappaContinuous_of_le hG hF.domain.isRegular h)

/-- Small `κ`-continuity is invariant under natural equivalence (homotopy in `Fun(C, D)`). -/
theorem isSmallKappaContinuous_of_areHomotopic {C D : SSet.{v}} {F G : C ⟶ D}
    {κ : Cardinal.{u}} (hFG : AreHomotopic F G)
    (hF : IsSmallKappaContinuous.{v, u, w} F κ) :
    IsSmallKappaContinuous.{v, u, w} G κ where
  domain := hF.domain
  codomain := hF.codomain
  preserves_colimit hK c hc := by
    let : D.Quasicategory := hF.codomain
    exact (isColimitDiagram_iff_of_areHomotopic (hFG.comp_left c)).1
      (hF.preserves_colimit hK c hc)

/-- A categorical equivalence out of a quasicategory admitting small `κ`-filtered colimits into a
quasicategory is `κ`-continuous. -/
theorem isSmallKappaContinuous_of_categoricalEquivalences {C D : SSet.{v}} [D.Quasicategory]
    {κ : Cardinal.{u}} (hC : HasSmallKappaFilteredColimits.{v, u, w} C κ)
    {F : C ⟶ D} (hF : SSet.categoricalEquivalences F) :
    IsSmallKappaContinuous.{v, u, w} F κ where
  domain := hC
  codomain := inferInstance
  preserves_colimit _ c hc := by
    let : C.Quasicategory := hC.quasicategory
    exact (isColimitDiagram_comp_iff_of_categoricalEquivalences hF c).2 hc

/-! ### Section 2: Accessible functors (HTT Definition 5.4.2.5) -/

/-- An accessible quasicategory is in particular a quasicategory. -/
theorem quasicategory_of_isAccessible {C : SSet.{v}}
    (hC : IsAccessibleQuasicategory.{u, v} C) : C.Quasicategory := by
  obtain ⟨_, _, hκ⟩ := hC
  exact hκ.1.quasicategory

/-- An accessible quasicategory admits `u`-small `κ`-filtered colimits for some `u`-small regular
cardinal `κ`. -/
theorem exists_hasSmallKappaFilteredColimits_of_isAccessible {C : SSet.{v}}
    (hC : IsAccessibleQuasicategory.{u, v} C) :
    ∃ κ : Cardinal.{u}, HasSmallKappaFilteredColimits.{v, u, u} C κ := by
  obtain ⟨_, κ, hκ⟩ := hC
  exact ⟨κ, hκ.1⟩

/-- **HTT Definition 5.4.2.5.** A functor `F : C ⟶ D` (between accessible ∞-categories, or more
generally from an accessible ∞-category as in Remark 5.4.2.6) is **accessible** (relative to
smallness universe `u`) if it is `κ`-continuous for some `u`-small regular cardinal `κ`.
Note that `IsSmallKappaContinuous.{v, u, u} F κ` already encodes `κ.IsRegular`, existence of
`u`-small `κ`-filtered colimits in `C`, and `[D.Quasicategory]`. -/
@[expose] def IsAccessibleFunctor {C D : SSet.{v}} (F : C ⟶ D) : Prop :=
  ∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{v, u, u} F κ

/-- Characterization making the regularity witness `κ.IsRegular` explicit. -/
theorem isAccessibleFunctor_iff {C D : SSet.{v}} (F : C ⟶ D) :
    IsAccessibleFunctor.{u, v} F ↔
      ∃ κ : Cardinal.{u}, κ.IsRegular ∧ IsSmallKappaContinuous.{v, u, u} F κ :=
  ⟨fun ⟨κ, h⟩ ↦ ⟨κ, h.domain.isRegular, h⟩, fun ⟨κ, _, h⟩ ↦ ⟨κ, h⟩⟩

/-- Every accessible functor is `τ`-continuous for all regular cardinals `τ` above its witness
(HTT Definition 5.4.2.5). -/
theorem IsAccessibleFunctor.eventually_continuous {C D : SSet.{v}} {F : C ⟶ D}
    (hF : IsAccessibleFunctor.{u, v} F) :
    ∃ κ : Cardinal.{u}, κ.IsRegular ∧
      ∀ τ : Cardinal.{u}, τ.IsRegular → κ ≤ τ → IsSmallKappaContinuous.{v, u, u} F τ := by
  obtain ⟨κ, h⟩ := hF
  exact ⟨κ, h.domain.isRegular, fun τ hτ hle ↦ isSmallKappaContinuous_of_le h hτ hle⟩

/-- Accessibility of a functor is invariant under natural equivalence (homotopy in `Fun(C, D)`). -/
theorem IsAccessibleFunctor.of_areHomotopic {C D : SSet.{v}} {F G : C ⟶ D}
    (hFG : AreHomotopic F G) (hF : IsAccessibleFunctor.{u, v} F) :
    IsAccessibleFunctor.{u, v} G :=
  hF.imp fun _ hκ ↦ isSmallKappaContinuous_of_areHomotopic hFG hκ

/-- Two naturally equivalent functors are accessible simultaneously. -/
theorem isAccessibleFunctor_iff_of_areHomotopic {C D : SSet.{v}} {F G : C ⟶ D}
    (hFG : AreHomotopic F G) :
    IsAccessibleFunctor.{u, v} F ↔ IsAccessibleFunctor.{u, v} G :=
  ⟨IsAccessibleFunctor.of_areHomotopic hFG, IsAccessibleFunctor.of_areHomotopic hFG.symm⟩

/-- The identity functor on a quasicategory admitting small `κ`-filtered colimits is accessible. -/
theorem IsAccessibleFunctor.id {C : SSet.{v}} {κ : Cardinal.{u}}
    (hC : HasSmallKappaFilteredColimits.{v, u, u} C κ) :
    IsAccessibleFunctor.{u, v} (𝟙 C) :=
  ⟨κ, isSmallKappaContinuous_id hC⟩

/-- The identity functor on an accessible ∞-category is accessible. -/
theorem IsAccessibleFunctor.id_of_accessible {C : SSet.{v}}
    (hC : IsAccessibleQuasicategory.{u, v} C) :
    IsAccessibleFunctor.{u, v} (𝟙 C) := by
  obtain ⟨κ, hκ⟩ := exists_hasSmallKappaFilteredColimits_of_isAccessible hC
  exact IsAccessibleFunctor.id hκ

/-- The composite of two accessible functors is accessible. -/
theorem IsAccessibleFunctor.comp {C D E : SSet.{v}} {F : C ⟶ D} {G : D ⟶ E}
    (hF : IsAccessibleFunctor.{u, v} F) (hG : IsAccessibleFunctor.{u, v} G) :
    IsAccessibleFunctor.{u, v} (F ≫ G) := by
  obtain ⟨κ₁, h₁⟩ := hF
  obtain ⟨κ₂, h₂⟩ := hG
  exact ⟨max κ₁ κ₂, isSmallKappaContinuous_comp_max h₁ h₂⟩

/-- Every categorical equivalence out of an accessible ∞-category into a quasicategory is
accessible. -/
theorem IsAccessibleFunctor.of_categoricalEquivalences {C D : SSet.{v}} [D.Quasicategory]
    (hC : IsAccessibleQuasicategory.{u, v} C)
    {F : C ⟶ D} (hF : SSet.categoricalEquivalences F) :
    IsAccessibleFunctor.{u, v} F := by
  obtain ⟨κ, hκ⟩ := exists_hasSmallKappaFilteredColimits_of_isAccessible hC
  exact ⟨κ, isSmallKappaContinuous_of_categoricalEquivalences hκ hF⟩

/-- Every categorical equivalence (in the Book sense) between accessible ∞-categories is
accessible. -/
theorem IsAccessibleFunctor.of_isCategoricalEquivalence {C D : SSet.{v}}
    (hC : IsAccessibleQuasicategory.{u, v} C) (hD : IsAccessibleQuasicategory.{u, v} D)
    {F : C ⟶ D} (hF : SimplicialMap.IsCategoricalEquivalence F) :
    IsAccessibleFunctor.{u, v} F := by
  let : D.Quasicategory := quasicategory_of_isAccessible hD
  exact IsAccessibleFunctor.of_categoricalEquivalences hC hF.categoricalEquivalences

end AccessibleFunctors

open AccessibleFunctors

/-! ### Section 3: The accessible functor ∞-category `Fun^A(C, D)` (HTT Notation 5.4.2.12) -/

/-- The object property on `hFun(C, D)` selecting accessible functors `C ⟶ D`. -/
@[expose] def accessibleFunctorProperty (C D : SSet.{v}) :
    ObjectProperty (functorSimplicialSet C D).HomotopyCategory :=
  fun F ↦ IsAccessibleFunctor.{u, v}
    (functorSimplicialSetVertexEquiv C D (SSet.HomotopyCategory.objEquiv F))

/-- **HTT Notation 5.4.2.12.** For accessible ∞-categories `C` and `D`, `accessibleFunctors C D`
is the full subcategory `Fun^A(C, D)` of `Fun(C, D) = functorSimplicialSet C D = (ihom C).obj D`
spanned by the accessible functors from `C` to `D`. -/
@[expose] def accessibleFunctors (C D : SSet.{v}) : (functorSimplicialSet C D).Subcomplex :=
  fullSubcategory (functorSimplicialSet C D) (accessibleFunctorProperty.{u, v} C D)

/-- `Fun^A(C, D)` is a quasicategory whenever `D` is a quasicategory (in particular whenever `C`
and `D` are accessible ∞-categories). -/
instance accessibleFunctors_quasicategory (C D : SSet.{v}) [D.Quasicategory] :
    (accessibleFunctors.{u, v} C D : SSet.{v}).Quasicategory := by
  let : (functorSimplicialSet C D).Quasicategory := functorSimplicialSet_quasicategory C D
  exact fullSubcategory_quasicategory _

/-- The inclusion `Fun^A(C, D) ↪ Fun(C, D)` is fully faithful whenever `D` is a quasicategory. -/
theorem isFullyFaithful_accessibleFunctors_ι (C D : SSet.{v}) [D.Quasicategory] :
    SimplicialMap.IsFullyFaithful (accessibleFunctors.{u, v} C D).ι := by
  let : (functorSimplicialSet C D).Quasicategory := functorSimplicialSet_quasicategory C D
  exact isFullyFaithful_fullSubcategory_ι _

/-- The accessible-functor property is replete (closed under isomorphism in `hFun(C, D)`, i.e.
under natural equivalence). -/
instance isClosedUnderIsomorphisms_accessibleFunctorProperty (C D : SSet.{v}) :
    (accessibleFunctorProperty.{u, v} C D).IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    have hHom : AreHomotopic
        (functorSimplicialSetVertexEquiv C D (SSet.HomotopyCategory.objEquiv X))
        (functorSimplicialSetVertexEquiv C D (SSet.HomotopyCategory.objEquiv Y)) := by
      refine ⟨?_⟩
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact eqToIso (SSet.HomotopyCategory.objEquiv.symm_apply_apply X) ≪≫
        e ≪≫ eqToIso (SSet.HomotopyCategory.objEquiv.symm_apply_apply Y).symm
    exact hX.of_areHomotopic hHom

/-- Repleteness of `Fun^A(C, D)` on vertices: any vertex of `Fun(C, D)` isomorphic in
`hFun(C, D)` to a vertex of `Fun^A(C, D)` also lies in `Fun^A(C, D)`. -/
theorem mem_accessibleFunctors_of_iso {C D : SSet.{v}} {x y : (functorSimplicialSet C D) _⦋0⦌}
    (e : SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y)
    (hx : x ∈ (accessibleFunctors.{u, v} C D).obj (op ⦋0⦌)) :
    y ∈ (accessibleFunctors.{u, v} C D).obj (op ⦋0⦌) := by
  rw [accessibleFunctors, mem_fullSubcategory_obj_zero] at hx ⊢
  exact (accessibleFunctorProperty.{u, v} C D).prop_of_iso e hx

/-! ### Section 4: Vertices and edges of `Fun^A(C, D)` -/

/-- A vertex of `Fun(C, D)` belongs to `Fun^A(C, D)` if and only if the corresponding functor
`C ⟶ D` is accessible. -/
@[simp]
theorem mem_accessibleFunctors_obj_zero (C D : SSet.{v}) (x : (functorSimplicialSet C D) _⦋0⦌) :
    x ∈ (accessibleFunctors.{u, v} C D).obj (op ⦋0⦌) ↔
      IsAccessibleFunctor.{u, v} (functorSimplicialSetVertexEquiv C D x) :=
  (mem_fullSubcategory_obj_zero (accessibleFunctorProperty.{u, v} C D) x).trans Iff.rfl

/-- A vertex of `Fun(C, D)` belongs to `Fun^A(C, D)` if and only if the functor selected by
`SSet.functionSpaceVertexEquiv` is accessible. -/
theorem mem_accessibleFunctors_obj_zero_iff_functionSpace (C D : SSet.{v})
    (x : (functorSimplicialSet C D) _⦋0⦌) :
    x ∈ (accessibleFunctors.{u, v} C D).obj (op ⦋0⦌) ↔
      IsAccessibleFunctor.{u, v} ((SSet.functionSpaceVertexEquiv C D).symm x) := by
  rw [mem_accessibleFunctors_obj_zero]
  have h : functorSimplicialSetVertexEquiv C D x =
      (SSet.functionSpaceVertexEquiv C D).symm x := by
    apply (SSet.functionSpaceVertexEquiv C D).injective
    exact ((functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv C D _).symm.trans
      ((functorSimplicialSetVertexEquiv C D).symm_apply_apply x)).trans
      ((SSet.functionSpaceVertexEquiv C D).apply_symm_apply x).symm
  rw [h]

/-- A simplex of `Fun(C, D)` belongs to `Fun^A(C, D)` if and only if all of its vertices are
accessible functors. -/
theorem mem_accessibleFunctors_obj (C D : SSet.{v}) {d : SimplexCategoryᵒᵖ}
    (x : (functorSimplicialSet C D).obj d) :
    x ∈ (accessibleFunctors.{u, v} C D).obj d ↔
      ∀ v : ⦋0⦌ ⟶ d.unop,
        IsAccessibleFunctor.{u, v}
          (functorSimplicialSetVertexEquiv C D ((functorSimplicialSet C D).map v.op x)) :=
  mem_fullSubcategory_obj (accessibleFunctorProperty.{u, v} C D) x

/-- An edge of `Fun(C, D)` belongs to `Fun^A(C, D)` if and only if its source and target functors
are both accessible. -/
theorem mem_accessibleFunctors_obj_one (C D : SSet.{v}) (e : (functorSimplicialSet C D) _⦋1⦌) :
    e ∈ (accessibleFunctors.{u, v} C D).obj (op ⦋1⦌) ↔
      IsAccessibleFunctor.{u, v}
        (functorSimplicialSetVertexEquiv C D ((functorSimplicialSet C D).δ 1 e)) ∧
      IsAccessibleFunctor.{u, v}
        (functorSimplicialSetVertexEquiv C D ((functorSimplicialSet C D).δ 0 e)) := by
  rw [mem_accessibleFunctors_obj]
  constructor
  · intro he
    exact ⟨he (SimplexCategory.δ (1 : Fin 2)), he (SimplexCategory.δ (0 : Fin 2))⟩
  · rintro ⟨hsrc, htgt⟩ v
    have hv : v = SimplexCategory.δ (1 : Fin 2) ∨ v = SimplexCategory.δ (0 : Fin 2) := by
      have h0 : v.toOrderHom 0 = 0 ∨ v.toOrderHom 0 = 1 := by
        generalize hk : v.toOrderHom 0 = k
        fin_cases k <;> simp
      rcases h0 with h0 | h0
      · left
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
        fin_cases i; exact h0
      · right
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
        fin_cases i; exact h0
    rcases hv with rfl | rfl
    · exact hsrc
    · exact htgt

/-- Equivalence between vertices of `Fun^A(C, D)` and accessible functors `C ⟶ D`. -/
@[expose] def accessibleFunctorsVertexEquiv (C D : SSet.{v}) :
    (accessibleFunctors.{u, v} C D : SSet.{v}) _⦋0⦌ ≃
      { F : C ⟶ D // IsAccessibleFunctor.{u, v} F } where
  toFun x := ⟨functorSimplicialSetVertexEquiv C D x.val,
    (mem_accessibleFunctors_obj_zero.{u, v} C D x.val).1 x.property⟩
  invFun F := ⟨(functorSimplicialSetVertexEquiv C D).symm F.val,
    (mem_accessibleFunctors_obj_zero.{u, v} C D _).2
      (by rw [Equiv.apply_symm_apply]; exact F.property)⟩
  left_inv x := Subtype.ext ((functorSimplicialSetVertexEquiv C D).symm_apply_apply x.val)
  right_inv F := Subtype.ext ((functorSimplicialSetVertexEquiv C D).apply_symm_apply F.val)

@[simp]
theorem accessibleFunctorsVertexEquiv_apply_val (C D : SSet.{v})
    (x : (accessibleFunctors.{u, v} C D : SSet.{v}) _⦋0⦌) :
    (accessibleFunctorsVertexEquiv.{u, v} C D x).val =
      functorSimplicialSetVertexEquiv C D x.val :=
  rfl

@[simp]
theorem accessibleFunctorsVertexEquiv_symm_val (C D : SSet.{v})
    (F : { F : C ⟶ D // IsAccessibleFunctor.{u, v} F }) :
    ((accessibleFunctorsVertexEquiv.{u, v} C D).symm F).val =
      (functorSimplicialSetVertexEquiv C D).symm F.val :=
  rfl

/-- Edges in `Fun^A(C, D)` between two accessible functors correspond canonically to natural
transformations (simplicial homotopies `C × Δ¹ ⟶ D`) between them. -/
@[expose] def accessibleFunctorsEdgeEquiv {C D : SSet.{v}} {F G : C ⟶ D}
    (hF : IsAccessibleFunctor.{u, v} F) (hG : IsAccessibleFunctor.{u, v} G) :
    SSet.Edge ((accessibleFunctorsVertexEquiv.{u, v} C D).symm ⟨F, hF⟩)
      ((accessibleFunctorsVertexEquiv.{u, v} C D).symm ⟨G, hG⟩) ≃ SSet.Homotopy F G where
  toFun e :=
    functorSimplicialSetEdgeEquiv F G
      (SSet.Edge.mk e.edge.val
        (congrArg Subtype.val e.src_eq)
        (congrArg Subtype.val e.tgt_eq))
  invFun H :=
    let e₀ := (functorSimplicialSetEdgeEquiv F G).symm H
    SSet.Edge.mk
      ⟨e₀.edge, (mem_accessibleFunctors_obj_one.{u, v} C D e₀.edge).2
        ⟨by rw [e₀.src_eq, Equiv.apply_symm_apply]; exact hF,
         by rw [e₀.tgt_eq, Equiv.apply_symm_apply]; exact hG⟩⟩
      (Subtype.ext e₀.src_eq)
      (Subtype.ext e₀.tgt_eq)
  left_inv e := by
    apply SSet.Edge.ext
    apply Subtype.ext
    change ((functorSimplicialSetEdgeEquiv F G).symm
      (functorSimplicialSetEdgeEquiv F G _)).edge = e.edge.val
    rw [Equiv.symm_apply_apply]
    rfl
  right_inv H := by
    change functorSimplicialSetEdgeEquiv F G (SSet.Edge.mk _ _ _) = H
    exact (congrArg (functorSimplicialSetEdgeEquiv F G) (SSet.Edge.ext rfl)).trans
      ((functorSimplicialSetEdgeEquiv F G).apply_symm_apply H)

/-! ### Section 5: Functoriality, identity vertex, and internal composition -/

/-- The vertex of `Fun^A(C, C)` represented by the identity functor `𝟙 C`, for any accessible
∞-category `C`. -/
@[expose] def accessibleFunctorsIdVertex {C : SSet.{v}}
    (hC : IsAccessibleQuasicategory.{u, v} C) :
    (accessibleFunctors.{u, v} C C : SSet.{v}) _⦋0⦌ :=
  (accessibleFunctorsVertexEquiv.{u, v} C C).symm ⟨𝟙 C, IsAccessibleFunctor.id_of_accessible hC⟩

/-- Internal composition of functor simplicial sets `Fun(C, D) ⊗ Fun(D, E) ⟶ Fun(C, E)`. -/
@[expose] def functorSimplicialSetComp (C D E : SSet.{v}) :
    functorSimplicialSet C D ⊗ functorSimplicialSet D E ⟶ functorSimplicialSet C E :=
  MonoidalClosed.curry
    ((α_ C (functorSimplicialSet C D) (functorSimplicialSet D E)).inv ≫
      ((ihom.ev C).app D ▷ functorSimplicialSet D E) ≫ (ihom.ev D).app E)

set_option backward.isDefEq.respectTransparency false in
/-- On vertices, `functorSimplicialSetComp` computes composition of simplicial maps. -/
theorem functorSimplicialSetVertexEquiv_comp (C D E : SSet.{v})
    (p : (functorSimplicialSet C D ⊗ functorSimplicialSet D E) _⦋0⦌) :
    functorSimplicialSetVertexEquiv C E
      ((functorSimplicialSetComp C D E).app (op ⦋0⦌) p) =
    functorSimplicialSetVertexEquiv C D p.1 ≫ functorSimplicialSetVertexEquiv D E p.2 := by
  let x : (functorSimplicialSet C D) _⦋0⦌ := p.1
  let y : (functorSimplicialSet D E) _⦋0⦌ := p.2
  let vx : (Δ[0] : SSet.{v}) ⟶ functorSimplicialSet C D := SSet.yonedaEquiv.symm x
  let vy : (Δ[0] : SSet.{v}) ⟶ functorSimplicialSet D E := SSet.yonedaEquiv.symm y
  let tC : C ⟶ (Δ[0] : SSet.{v}) := SSet.stdSimplex.isTerminalObj₀.from C
  let tD : D ⟶ (Δ[0] : SSet.{v}) := SSet.stdSimplex.isTerminalObj₀.from D
  let f : C ⟶ D := functorSimplicialSetVertexEquiv C D x
  let g : D ⟶ E := functorSimplicialSetVertexEquiv D E y
  have hp : SSet.yonedaEquiv.symm p = CartesianMonoidalCategory.lift vx vy := by
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, lift_fst, Equiv.apply_symm_apply]
      rfl
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, lift_snd, Equiv.apply_symm_apply]
      rfl
  have hf : CartesianMonoidalCategory.lift (𝟙 C) (tC ≫ vx) ≫ (ihom.ev C).app D = f := by
    have hlift : CartesianMonoidalCategory.lift (𝟙 C) (tC ≫ vx) =
        CartesianMonoidalCategory.lift (𝟙 C) tC ≫ (C ◁ vx) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hlift, Category.assoc]
    exact (functorSimplicialSetVertexEquiv_apply x).symm
  have hg : CartesianMonoidalCategory.lift (𝟙 D) (tD ≫ vy) ≫ (ihom.ev D).app E = g := by
    have hlift : CartesianMonoidalCategory.lift (𝟙 D) (tD ≫ vy) =
        CartesianMonoidalCategory.lift (𝟙 D) tD ≫ (D ◁ vy) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hlift, Category.assoc]
    exact (functorSimplicialSetVertexEquiv_apply y).symm
  have hcomp : (SSet.yonedaEquiv.symm
      ((functorSimplicialSetComp C D E).app (op ⦋0⦌) p) : (Δ[0] : SSet.{v}) ⟶ (ihom C).obj E) =
      SSet.yonedaEquiv.symm p ≫ functorSimplicialSetComp C D E := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  rw [functorSimplicialSetVertexEquiv_apply]
  change CartesianMonoidalCategory.lift (𝟙 C) tC ≫
    uncurry (SSet.yonedaEquiv.symm ((functorSimplicialSetComp C D E).app (op ⦋0⦌) p) :
      (Δ[0] : SSet.{v}) ⟶ (ihom C).obj E) = f ≫ g
  rw [hcomp, uncurry_natural_left, functorSimplicialSetComp, uncurry_curry, hp]
  have hstep1 : (CartesianMonoidalCategory.lift (𝟙 C) tC ≫
      (C ◁ CartesianMonoidalCategory.lift vx vy)) ≫
      (α_ C (functorSimplicialSet C D) (functorSimplicialSet D E)).inv =
      CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (𝟙 C) (tC ≫ vx)) (tC ≫ vy) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp
    · simp
  rw [← Category.assoc, ← Category.assoc, hstep1, ← Category.assoc]
  have hstep2 : CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift (𝟙 C) (tC ≫ vx)) (tC ≫ vy) ≫
      ((ihom.ev C).app D ▷ functorSimplicialSet D E) =
      f ≫ CartesianMonoidalCategory.lift (𝟙 D) (tD ≫ vy) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [hf]
    · simp only [Category.assoc, whiskerRight_snd]
      erw [lift_snd]
  rw [hstep2, Category.assoc, hg]

/-- Internal composition restricts to a functor
`Fun^A(C, D) ⊗ Fun^A(D, E) ⟶ Fun^A(C, E)` on accessible functor ∞-categories. -/
@[expose] def accessibleFunctorsComp (C D E : SSet.{v}) :
    (accessibleFunctors.{u, v} C D : SSet.{v}) ⊗
      (accessibleFunctors.{u, v} D E : SSet.{v}) ⟶
      (accessibleFunctors.{u, v} C E : SSet.{v}) :=
  SSet.Subcomplex.lift
    (((accessibleFunctors.{u, v} C D).ι ⊗ₘ (accessibleFunctors.{u, v} D E).ι) ≫
      functorSimplicialSetComp C D E)
    (range_le_fullSubcategory_of_vertices _ _ fun p ↦ by
      let p' : (functorSimplicialSet C D ⊗ functorSimplicialSet D E) _⦋0⦌ := (p.1.val, p.2.val)
      change IsAccessibleFunctor.{u, v} (functorSimplicialSetVertexEquiv C E
        ((functorSimplicialSetComp C D E).app (op ⦋0⦌) p'))
      rw [functorSimplicialSetVertexEquiv_comp]
      exact ((mem_accessibleFunctors_obj_zero.{u, v} C D p.1.val).1 p.1.property).comp
        ((mem_accessibleFunctors_obj_zero.{u, v} D E p.2.val).1 p.2.property))

/-- `accessibleFunctorsComp` is compatible with the full subcategory inclusions into `Fun`. -/
@[reassoc (attr := simp)]
theorem accessibleFunctorsComp_ι (C D E : SSet.{v}) :
    accessibleFunctorsComp.{u, v} C D E ≫ (accessibleFunctors.{u, v} C E).ι =
      ((accessibleFunctors.{u, v} C D).ι ⊗ₘ (accessibleFunctors.{u, v} D E).ι) ≫
        functorSimplicialSetComp C D E :=
  SSet.Subcomplex.lift_ι _ _

/-- On vertices, `accessibleFunctorsComp` acts by composition of accessible functors. -/
@[simp]
theorem accessibleFunctorsComp_vertex (C D E : SSet.{v})
    (p : ((accessibleFunctors.{u, v} C D : SSet.{v}) ⊗
      (accessibleFunctors.{u, v} D E : SSet.{v})) _⦋0⦌) :
    (accessibleFunctorsVertexEquiv.{u, v} C E
      ((accessibleFunctorsComp.{u, v} C D E).app (op ⦋0⦌) p)).val =
    (accessibleFunctorsVertexEquiv.{u, v} C D p.1).val ≫
      (accessibleFunctorsVertexEquiv.{u, v} D E p.2).val := by
  rw [accessibleFunctorsVertexEquiv_apply_val]
  let p' : (functorSimplicialSet C D ⊗ functorSimplicialSet D E) _⦋0⦌ := (p.1.val, p.2.val)
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (accessibleFunctorsComp_ι.{u, v} C D E) (op ⦋0⦌)) p
  change ((accessibleFunctorsComp.{u, v} C D E).app (op ⦋0⦌) p).val =
    (functorSimplicialSetComp C D E).app (op ⦋0⦌) p' at h
  rw [h, functorSimplicialSetVertexEquiv_comp]
  rfl

/-- Precomposition along an accessible functor `F : C ⟶ D` induces a functor
`Fun^A(D, E) ⟶ Fun^A(C, E)`. -/
@[expose] def accessibleFunctorsPre {C D : SSet.{v}} {F : C ⟶ D}
    (hF : IsAccessibleFunctor.{u, v} F) (E : SSet.{v}) :
    (accessibleFunctors.{u, v} D E : SSet.{v}) ⟶ (accessibleFunctors.{u, v} C E : SSet.{v}) :=
  SSet.Subcomplex.lift ((accessibleFunctors.{u, v} D E).ι ≫ (MonoidalClosed.pre F).app E)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      let y : (functorSimplicialSet C E) _⦋0⦌ := ((MonoidalClosed.pre F).app E).app (op ⦋0⦌) x.val
      have hpre : functorSimplicialSetVertexEquiv C E y =
          F ≫ functorSimplicialSetVertexEquiv D E x.val := by
        apply (SSet.functionSpaceVertexEquiv C E).injective
        rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
          (functorSimplicialSetVertexEquiv C E).symm_apply_apply y,
          ← SSet.functionSpaceVertexEquiv_pre,
          ← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
          (functorSimplicialSetVertexEquiv D E).symm_apply_apply x.val]
      change IsAccessibleFunctor.{u, v} (functorSimplicialSetVertexEquiv C E y)
      rw [hpre]
      exact hF.comp ((mem_accessibleFunctors_obj_zero.{u, v} D E x.val).1 x.property))

@[reassoc (attr := simp)]
theorem accessibleFunctorsPre_ι {C D : SSet.{v}} {F : C ⟶ D}
    (hF : IsAccessibleFunctor.{u, v} F) (E : SSet.{v}) :
    accessibleFunctorsPre.{u, v} hF E ≫ (accessibleFunctors.{u, v} C E).ι =
      (accessibleFunctors.{u, v} D E).ι ≫ (MonoidalClosed.pre F).app E :=
  SSet.Subcomplex.lift_ι _ _

/-- Postcomposition along an accessible functor `G : D ⟶ E` induces a functor
`Fun^A(C, D) ⟶ Fun^A(C, E)`. -/
@[expose] def accessibleFunctorsPost (C : SSet.{v}) {D E : SSet.{v}} {G : D ⟶ E}
    (hG : IsAccessibleFunctor.{u, v} G) :
    (accessibleFunctors.{u, v} C D : SSet.{v}) ⟶ (accessibleFunctors.{u, v} C E : SSet.{v}) :=
  SSet.Subcomplex.lift ((accessibleFunctors.{u, v} C D).ι ≫ (ihom C).map G)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      let y : (functorSimplicialSet C E) _⦋0⦌ := ((ihom C).map G).app (op ⦋0⦌) x.val
      have hpost : functorSimplicialSetVertexEquiv C E y =
          functorSimplicialSetVertexEquiv C D x.val ≫ G := by
        apply (SSet.functionSpaceVertexEquiv C E).injective
        rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
          (functorSimplicialSetVertexEquiv C E).symm_apply_apply y,
          ← SSet.functionSpaceVertexEquiv_post,
          ← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
          (functorSimplicialSetVertexEquiv C D).symm_apply_apply x.val]
      change IsAccessibleFunctor.{u, v} (functorSimplicialSetVertexEquiv C E y)
      rw [hpost]
      exact ((mem_accessibleFunctors_obj_zero.{u, v} C D x.val).1 x.property).comp hG)

@[reassoc (attr := simp)]
theorem accessibleFunctorsPost_ι (C : SSet.{v}) {D E : SSet.{v}} {G : D ⟶ E}
    (hG : IsAccessibleFunctor.{u, v} G) :
    accessibleFunctorsPost.{u, v} C hG ≫ (accessibleFunctors.{u, v} C E).ι =
      (accessibleFunctors.{u, v} C D).ι ≫ (ihom C).map G :=
  SSet.Subcomplex.lift_ι _ _

end

end HigherToposTheory
