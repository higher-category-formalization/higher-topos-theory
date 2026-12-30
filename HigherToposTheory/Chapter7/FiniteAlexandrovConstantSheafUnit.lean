module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import HigherToposTheory.Chapter7.FiniteAlexandrovSheafShape
public import HigherToposTheory.Chapter7.LeftAdjointableSquares
public import HigherToposTheory.Chapter4.LimitDiagramNaturality

import Mathlib.CategoryTheory.Monad.Adjunction
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import HigherToposTheory.Chapter6.PullbackStableSaturationDiagonalTransport
import all HigherToposTheory.Chapter4.RepresentableSpacesFunctors
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import HigherToposTheory.Chapter6.SmallKanExtensionSections
import HigherToposTheory.Chapter7.PointwiseRightKanRestriction
import all HigherToposTheory.Chapter5.AdjunctionUnitExchange
import all HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter6.CoveringSievePlusConstruction
import all HigherToposTheory.Chapter7.FiniteAlexandrovSheafShape

/-!
# The unit of the constant sheaf on spaces with finite neighbourhoods

[HTT Remark 7.1.0.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=708) (April 9, 2017,
printed p. 690) concerns the comparison `φ : [X, |K|] ⟶ π₀ Γ(X; Δ K)` of HTT Theorem 7.1.0.1 for
spaces `X` which are not paracompact. `Chapter7/FiniteAlexandrovSheafShape.lean` computes the
path components of `Γ(X; Δ K)` for a small space `X` in which every point has a finite open
neighbourhood, but only up to an unspecified bijection. Here we identify that bijection with the
map induced by the unit of the adjunction `Δ ⊣ Γ` and the restriction legs of `Δ K` at the smallest
neighbourhoods.

The Book's `constantSheafFunctor` is a chosen left adjoint of `sheafGlobalSections`, so its units
are the unit transformations `η` with `η.IsUnit`. Every statement below is made for an arbitrary
such `η`.

## Main results

* `sheafLeg V`: the restriction `Γ(X; F) = F(X) ⟶ F(V)` of sheaves, as a natural transformation of
  functors on the homotopy category of `Shv(X)`.
* `isIso_unit_comp_sheafLeg`: for a smallest neighbourhood `V` of a point, the composite
  `K ⟶ Γ(X; Δ K) ⟶ (Δ K)(V)` of the unit of `η` and the restriction leg is an equivalence.
* `unitComparison`, `isIso_unitComparison`: these composites assemble to an equivalence
  `const K ⟶ (Δ K)|_T` of diagrams on the poset `T` of smallest neighbourhoods.
* `constantSheafComponentsEquiv`: the bijection between `π₀ Γ(X; Δ K)` and the homotopy classes
  of maps from the shape of `T` to `K` induced by `unitComparison`. Here `Γ(X; Δ K)` is the
  limit of `(Δ K)|_T` along the restriction legs (`isLimitDiagram_smallestCone`), and the
  homotopy classes of maps are the components of the limit of `const K` (`conePointClass`).
* `alexandrovComponentsEquiv`: for a finite upper Alexandrov space `Q` this is
  `π₀ Γ(Q; Δ K) ≃ π₀ Fun(N(Q), K)`.
* `crownClassesEquiv`, `crownComponentsEquiv`: on the four-point crown `P` with `K = N(B C₂)`
  the two components of `Γ(P; Δ K)` correspond to the untwisted and the twisted local system
  (`crownComponentsEquiv_symm`, `crownComponentsEquiv_symm_false_ne_true`).

## The argument

The stalk computation `isIso_unit_comp_sheafLeg` is a statement about homotopy categories. Let
`ρ` be restriction of sheaves to the full subcategory `A` on the smallest neighbourhoods, and `R'`
an inverse of `ρ`. Restriction `r` of presheaves to `A` has a right adjoint section `R`, and `R'`
followed by the inclusion of sheaves is `R`. Then `Δ ⋙ ρ` and `const ⋙ r` are both left adjoints
of `R' ⋙ Γ ≅ R ⋙ ev_⊤`, so they agree by uniqueness of left adjoints compatibly with the units
(`isIso_unit_comp_leg`). The unit of `const ⊣ ev_⊤` is the identity and the legs of a constant
presheaf are identities, so the unit of `η` followed by the leg at `V` is an isomorphism.

The comparison `unitComparison` is the unit of `η` followed by the counit of `const ⊣ ev_⊤`,
restricted to `T`. Its value at each `V ∈ T` is the composite of the stalk computation, so it is
an isomorphism of diagrams (`PointwiseIsomorphisms.isIso_iff`). Limits of spaces form a functor
on the homotopy category of diagrams (`liftedLimitFunctor`), evaluated on any limit cone
(`liftedLimitFunctorOnConesIso`). Applied to `unitComparison` it gives an equivalence from the
chosen limit of `const K` to `Γ(X; Δ K)`.

## Scope

The comparison map `φ` of HTT Theorem 7.1.0.1 and Remark 7.1.0.2 is not constructed. The
statements here concern `π₀ Γ(X; Δ K)` only, and the row `7.1.0.2` remains `planned`.
-/

public section

open CategoryTheory Functor Limits MonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace
open SSet.HomotopyCategory (homMk homMk_id)
open HigherToposTheory.PointwiseKanExtension HigherToposTheory.SmallSetLocality
open scoped Simplicial

universe u

namespace HigherToposTheory
namespace FiniteAlexandrovConstantSheafUnit

section Abstract

variable {𝒞₁ 𝒞₂ 𝒞₃ 𝒞₄ : Type*} [Category 𝒞₁] [Category 𝒞₂] [Category 𝒞₃] [Category 𝒞₄]
  {Δ : 𝒞₁ ⥤ 𝒞₂} {Γ : 𝒞₂ ⥤ 𝒞₁} (adjΔ : Δ ⊣ Γ)
  {ι : 𝒞₂ ⥤ 𝒞₃} {evTop evV : 𝒞₃ ⥤ 𝒞₁} (lam : evTop ⟶ evV) (e₁ : ι ⋙ evTop ≅ Γ)
  {r : 𝒞₃ ⥤ 𝒞₄} {R : 𝒞₄ ⥤ 𝒞₃} (adj₂ : r ⊣ R) (e₄ : R ⋙ r ≅ 𝟭 𝒞₄)
  {c : 𝒞₁ ⥤ 𝒞₃} (adj₁ : c ⊣ evTop)
  {ρ : 𝒞₂ ⥤ 𝒞₄} {R' : 𝒞₄ ⥤ 𝒞₂} (adjρ : ρ ⊣ R') [ρ.Full] [ρ.Faithful] (e₂ : R' ⋙ ι ≅ R)
  {evV' : 𝒞₄ ⥤ 𝒞₁} (e₅ : r ⋙ evV' ≅ evV)

include adjΔ adj₂ e₄ adj₁ adjρ e₂ e₅ in
/-- The abstract stalk computation: if a functor `Γ` has a left adjoint `Δ`, and the
restriction of `Γ` along the equivalence `R'` is the composite of the right adjoints `R` and
`evTop`, then the unit of `Δ ⊣ Γ` followed by the leg `lam` is an isomorphism wherever the unit
of `c ⊣ evTop` and the leg at `c K` are. -/
theorem isIso_unit_comp_leg (K : 𝒞₁) [IsIso (adj₁.unit.app K)] [IsIso (lam.app (c.obj K))] :
    IsIso (adjΔ.unit.app K ≫ e₁.inv.app (Δ.obj K) ≫ lam.app (ι.obj (Δ.obj K))) := by
  have : R.Full := (adj₂.fullyFaithfulROfCompIsoId e₄).full
  have : R.Faithful := (adj₂.fullyFaithfulROfCompIsoId e₄).faithful
  let eG : R ⋙ evTop ≅ R' ⋙ Γ :=
    (isoWhiskerRight e₂ evTop).symm ≪≫ Functor.associator R' ι evTop ≪≫ isoWhiskerLeft R' e₁
  let adjL := adjΔ.comp adjρ
  let adjM := (adj₁.comp adj₂).ofNatIsoRight eG
  let θ := adjL.leftAdjointUniq adjM
  let τ : R' ⋙ Γ ⟶ R ⋙ evV :=
    whiskerLeft R' e₁.inv ≫ (Functor.associator R' ι evTop).inv ≫ whiskerLeft (R' ⋙ ι) lam ≫
      whiskerRight e₂.hom evV
  have hrel := adjL.unit_leftAdjointUniq_hom_app adjM K
  have h := congrArg (· ≫ τ.app (r.obj (c.obj K))) hrel
  simp only [Category.assoc] at h
  rw [show (R' ⋙ Γ).map (θ.hom.app K) ≫ τ.app (r.obj (c.obj K)) =
      τ.app (ρ.obj (Δ.obj K)) ≫ (R ⋙ evV).map (θ.hom.app K) from τ.naturality _] at h
  have hu : adjL.unit.app K = adjΔ.unit.app K ≫ Γ.map (adjρ.unit.app (Δ.obj K)) :=
    Adjunction.comp_unit_app _ _ K
  have hτ : ∀ Y, τ.app Y = e₁.inv.app (R'.obj Y) ≫ 𝟙 _ ≫ lam.app ((R' ⋙ ι).obj Y) ≫
      evV.map (e₂.hom.app Y) := fun _ ↦ rfl
  have n1 : Γ.map (adjρ.unit.app (Δ.obj K)) ≫ e₁.inv.app (R'.obj (ρ.obj (Δ.obj K))) =
      e₁.inv.app (Δ.obj K) ≫ evTop.map (ι.map (adjρ.unit.app (Δ.obj K))) :=
    e₁.inv.naturality _
  have n2 : evTop.map (ι.map (adjρ.unit.app (Δ.obj K))) ≫
      lam.app ((R' ⋙ ι).obj (ρ.obj (Δ.obj K))) =
      lam.app (ι.obj (Δ.obj K)) ≫ evV.map (ι.map (adjρ.unit.app (Δ.obj K))) :=
    lam.naturality _
  have hL : adjL.unit.app K ≫ τ.app (ρ.obj (Δ.obj K)) =
      (adjΔ.unit.app K ≫ e₁.inv.app (Δ.obj K) ≫ lam.app (ι.obj (Δ.obj K))) ≫
        evV.map (ι.map (adjρ.unit.app (Δ.obj K))) ≫ evV.map (e₂.hom.app (ρ.obj (Δ.obj K))) := by
    rw [hu, hτ, Category.id_comp]
    simp only [Category.assoc]
    rw [reassoc_of% n1, ← Category.assoc (evTop.map _), n2, Category.assoc]
  have hM : adjM.unit.app K =
      (adj₁.unit.app K ≫ evTop.map (adj₂.unit.app (c.obj K))) ≫ eG.hom.app (r.obj (c.obj K)) := by
    have := Adjunction.homEquiv_ofNatIsoRight_apply (adj₁.comp adj₂) eG (𝟙 ((c ⋙ r).obj K))
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id] at this
    erw [Category.comp_id, Category.comp_id, Adjunction.comp_unit_app] at this
    exact this
  have hGτ : eG.hom.app (r.obj (c.obj K)) ≫ τ.app (r.obj (c.obj K)) =
      lam.app (R.obj (r.obj (c.obj K))) := by
    have e1 : eG.hom.app (r.obj (c.obj K)) = evTop.map (e₂.inv.app (r.obj (c.obj K))) ≫ 𝟙 _ ≫
        e₁.hom.app (R'.obj (r.obj (c.obj K))) := rfl
    have n3 : evTop.map (e₂.inv.app (r.obj (c.obj K))) ≫ lam.app ((R' ⋙ ι).obj (r.obj (c.obj K))) =
        lam.app (R.obj (r.obj (c.obj K))) ≫ evV.map (e₂.inv.app (r.obj (c.obj K))) :=
      lam.naturality _
    rw [e1, hτ, Category.id_comp, Category.id_comp, Category.assoc, Iso.hom_inv_id_app_assoc,
      ← Category.assoc (evTop.map _), n3, Category.assoc, ← evV.map_comp, Iso.inv_hom_id_app,
      evV.map_id, Category.comp_id]
  have n4 : evTop.map (adj₂.unit.app (c.obj K)) ≫ lam.app (R.obj (r.obj (c.obj K))) =
      lam.app (c.obj K) ≫ evV.map (adj₂.unit.app (c.obj K)) :=
    lam.naturality _
  have hR : adjM.unit.app K ≫ τ.app (r.obj (c.obj K)) =
      adj₁.unit.app K ≫ lam.app (c.obj K) ≫ evV.map (adj₂.unit.app (c.obj K)) := by
    rw [hM]
    simp only [Category.assoc]
    rw [hGτ, n4]
  rw [reassoc_of% hL, hR] at h
  have hev : IsIso (evV.map (adj₂.unit.app (c.obj K))) := by
    have n5 : evV'.map (r.map (adj₂.unit.app (c.obj K))) ≫ e₅.hom.app (R.obj (r.obj (c.obj K))) =
        e₅.hom.app (c.obj K) ≫ evV.map (adj₂.unit.app (c.obj K)) :=
      e₅.hom.naturality _
    have h5 : evV.map (adj₂.unit.app (c.obj K)) = e₅.inv.app (c.obj K) ≫
        evV'.map (r.map (adj₂.unit.app (c.obj K))) ≫ e₅.hom.app (R.obj (r.obj (c.obj K))) := by
      rw [n5, Iso.inv_hom_id_app_assoc]
    rw [h5]
    infer_instance
  have hRHS : IsIso (adj₁.unit.app K ≫ lam.app (c.obj K) ≫ evV.map (adj₂.unit.app (c.obj K))) :=
    inferInstance
  rw [← h] at hRHS
  have : IsIso ((adjΔ.unit.app K ≫ e₁.inv.app (Δ.obj K) ≫ lam.app (ι.obj (Δ.obj K))) ≫
      evV.map (ι.map (adjρ.unit.app (Δ.obj K))) ≫ evV.map (e₂.hom.app (ρ.obj (Δ.obj K))) ≫
        (R ⋙ evV).map (θ.hom.app K)) := by
    simpa only [Category.assoc] using hRHS
  exact IsIso.of_isIso_comp_right _
    (evV.map (ι.map (adjρ.unit.app (Δ.obj K))) ≫ evV.map (e₂.hom.app (ρ.obj (Δ.obj K))) ≫
      (R ⋙ evV).map (θ.hom.app K))

end Abstract

/-! ### Restriction legs of sheaves -/

section Legs

variable {X : Type (u + 1)} [TopologicalSpace X]

/-- The restriction from `F(X)` to `F(V)`, as a natural transformation of evaluation functors on
presheaves. It is obtained by evaluating at `V` the cylinder of the arrows `X ⟶ U` of
`Opens(X)ᵒᵖ`. -/
noncomputable def presheafLegHomotopy (V : Opens X) :
    SSet.Homotopy (evalAtVertex (posetOpVertex (⊤ : Opens X)) spaces.{u})
      (evalAtVertex (posetOpVertex V) spaces.{u}) :=
  LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder
    (FiniteAlexandrovSheafShape.topCounit spaces.{u} ≫ evalAtVertex (posetOpVertex V) spaces.{u})
    (by rw [← Category.assoc, FiniteAlexandrovSheafShape.topCounit_start, Category.assoc,
      constDiagramFunctor_evalAtVertex, Category.comp_id])
    (by rw [← Category.assoc, FiniteAlexandrovSheafShape.topCounit_end, Category.id_comp])

/-- The restriction `Γ(X; F) = F(X) ⟶ F(V)` of sheaves of spaces, as a simplicial homotopy from the
global sections to the evaluation at `V`. -/
noncomputable def sheafLegHomotopy (V : Opens X) :
    SSet.Homotopy (sheafGlobalSections X spaces.{u}) (sheafEvaluation spaces.{u} V) :=
  LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder
    (((sheavesOfSpace X spaces.{u}).ι ▷ (Δ[1] : SSet.{u + 1})) ≫ (presheafLegHomotopy V).h)
    (by
      rw [← Category.assoc, show SSet.ι₀ ≫ ((sheavesOfSpace X spaces.{u}).ι ▷ (Δ[1] : SSet.{u + 1}))
        = (sheavesOfSpace X spaces.{u}).ι ≫ SSet.ι₀ from rfl, Category.assoc,
        (presheafLegHomotopy V).h₀]
      rfl)
    (by
      rw [← Category.assoc, show SSet.ι₁ ≫ ((sheavesOfSpace X spaces.{u}).ι ▷ (Δ[1] : SSet.{u + 1}))
        = (sheavesOfSpace X spaces.{u}).ι ≫ SSet.ι₁ from rfl, Category.assoc,
        (presheafLegHomotopy V).h₁]
      rfl)

/-- **The restriction legs** `Γ(X; F) ⟶ F(V)` as a natural transformation on the homotopy category
of `Shv(X)`. -/
noncomputable def sheafLeg (V : Opens X) :
    mapHomotopyCategory (sheafGlobalSections X spaces.{u}) ⟶
      mapHomotopyCategory (sheafEvaluation spaces.{u} V) :=
  homotopyNatTransOfHomotopy (sheafLegHomotopy V)

end Legs

/-! ### The stalks of the constant sheaf at the smallest neighbourhoods -/

section Stalks

private theorem isIso_homMk_of_yoneda_const {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (e : SSet.Edge x y) (z : C _⦋0⦌) (h : SSet.yonedaEquiv.symm e.edge = SSet.const z) :
    IsIso (homMk e) := by
  have he : e.edge = (SSet.Edge.id z).edge := by
    rw [← Equiv.apply_symm_apply SSet.yonedaEquiv e.edge, h,
      ← SSet.comp_const (SSet.stdSimplex.σ (0 : Fin 1)), SSet.stdSimplex.yonedaEquiv_σ_comp,
      SSet.yonedaEquiv_const, SSet.Edge.id_edge]
  have hx : x = z := by
    rw [← e.src_eq, he, SSet.Edge.src_eq]
  have hy : y = z := by
    rw [← e.tgt_eq, he, SSet.Edge.tgt_eq]
  subst hx hy
  rw [show e = SSet.Edge.id _ from SSet.Edge.ext he, homMk_id]
  infer_instance

private theorem isIso_homMk_comp_congr {C : SSet.{u}} [C.Quasicategory]
    {x y z x' y' z' : C _⦋0⦌} (a : SSet.Edge x y) (b : SSet.Edge y z) (a' : SSet.Edge x' y')
    (b' : SSet.Edge y' z') (hx : x = x') (hy : y = y') (hz : z = z') (ha : a.edge = a'.edge)
    (hb : b.edge = b'.edge) : IsIso (homMk a ≫ homMk b) ↔ IsIso (homMk a' ≫ homMk b') := by
  subst hx hy hz
  rw [SSet.Edge.ext ha, SSet.Edge.ext hb]

end Stalks

section StalkTheorem

variable (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
  (hFin : ∀ x : X, ∃ U : Opens X, x ∈ U ∧ (U : Set X).Finite)
include hFin

/-- **The unit of the constant sheaf at the smallest neighbourhoods.** Let `X` be a small space
in which every point has a finite open neighbourhood, and let `η` be any unit transformation of the
adjunction `Δ ⊣ Γ` between the Book's `constantSheafFunctor` and `sheafGlobalSections`. For every
space `K` and every smallest neighbourhood `V`, the composite of the unit `K ⟶ Γ(X; Δ K)` with the
restriction `Γ(X; Δ K) ⟶ (Δ K)(V)` is an equivalence. -/
theorem isIso_unit_comp_sheafLeg
    (η : AdjunctionUnitTransformation (constantSheafFunctor X) (sheafGlobalSections X spaces.{u}))
    (hη : η.IsUnit) (K : spaces.{u} _⦋0⦌) {V : Opens X} (hV : V ∈ smallestNeighborhoods X) :
    IsIso (homMk (η.component K) ≫
      (sheafLeg V).app (HomotopyCategory.mk ((constantSheafFunctor X).app (op ⦋0⦌) K))) := by
  let Sp := spaces.{u}
  let T := smallestNeighborhoods X
  let B := nerve (Opens X)ᵒᵖ
  let Pp := posetObjProp (· ∈ T)
  let A := FiniteAlexandrovSheafShape.smallestSubcategory X
  let iA := (fullSubcategory B Pp).ι
  let r := (pre iA).app Sp
  let Shv := (sheavesOfSpace X Sp : SSet.{u + 1})
  let ι := (sheavesOfSpace X Sp).ι
  have : Small.{u} (Opens X) :=
    small_of_injective (β := Set X) (f := fun U ↦ (U : Set X)) SetLike.coe_injective
  have : FunctorToTypes.Small.{u} B := small_nerve_op
  let : ((ihom A).obj Sp).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom B).obj Sp).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨R, hR, hRr, hRK⟩ := exists_rightKanSection (X := Sp) Pp
    fun {_} _ d ↦ CoveringSievePlus.exists_colimitDiagram_spaces_op d
  have hsheaf (v : ((ihom A).obj Sp) _⦋0⦌) :
      IsSheaf ((functionSpaceVertexEquiv B Sp).symm (R.app (op ⦋0⦌) v)) :=
    (FiniteAlexandrovSheafShape.isSheaf_iff_smallestRightKan hFin _).2 (hRK v)
  let R' : (ihom A).obj Sp ⟶ Shv := Subcomplex.lift R
    (range_le_fullSubcategory_of_vertices _ _ fun v ↦ hsheaf v)
  have hR' : R' ≫ ι = R := Subcomplex.lift_ι _ _
  let ρ := FiniteAlexandrovSheafShape.smallestFullRestriction X
  have hρR : R' ≫ ρ = 𝟙 _ := by
    change R' ≫ ι ≫ r = _
    rw [← Category.assoc, hR', hRr]
  have hρeq : categoricalEquivalences ρ :=
    categoricalEquivalence_of_rlp_monomorphisms (by
      rw [← trivialKanFibrations_eq_rlp_monomorphisms]
      exact FiniteAlexandrovSheafShape.trivialKanFibrations_smallestFullRestriction X hFin)
  have : (mapHomotopyCategory ρ).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      hρeq).isEquivalence_mapHomotopyCategory
  let v : A _⦋0⦌ := ⟨posetOpVertex V, (mem_fullSubcategory_obj _ _).2 fun _ ↦ hV⟩
  have hv : r ≫ evalAtVertex v Sp = evalAtVertex (posetOpVertex V) Sp :=
    pre_app_comp_evalAtVertex iA v Sp
  let adjΔ := ordinaryAdjunction η hη
  let adj₁ := ordinaryAdjunction (FiniteAlexandrovSheafShape.topUnit (P := Opens X) Sp)
    (FiniteAlexandrovSheafShape.topUnit_isUnit Sp)
  let adj₂ := hR.nonempty_adjunction.some
  let e₆ : mapHomotopyCategory R' ⋙ mapHomotopyCategory ρ ≅ 𝟭 _ :=
    (IntervalCorrespondence.mapHomotopyCategoryCompIso R' ρ).symm ≪≫
      eqToIso (by rw [hρR]; exact mapHomotopyCategory_id_eq _)
  let E := (mapHomotopyCategory ρ).asEquivalence
  let eR : E.inverse ≅ mapHomotopyCategory R' :=
    (Functor.leftUnitor _).symm ≪≫ isoWhiskerRight e₆.symm E.inverse ≪≫
      Functor.associator _ _ _ ≪≫ isoWhiskerLeft (mapHomotopyCategory R') E.unitIso.symm ≪≫
      Functor.rightUnitor _
  let adjρ := E.toAdjunction.ofNatIsoRight eR
  let e₂ : mapHomotopyCategory R' ⋙ mapHomotopyCategory ι ≅ mapHomotopyCategory R :=
    (IntervalCorrespondence.mapHomotopyCategoryCompIso R' ι).symm ≪≫
      eqToIso (congrArg mapHomotopyCategory hR')
  let e₄ : mapHomotopyCategory R ⋙ mapHomotopyCategory r ≅ 𝟭 _ :=
    (IntervalCorrespondence.mapHomotopyCategoryCompIso R r).symm ≪≫
      eqToIso (by rw [hRr]; exact mapHomotopyCategory_id_eq _)
  let e₅ : mapHomotopyCategory r ⋙ mapHomotopyCategory (evalAtVertex v Sp) ≅
      mapHomotopyCategory (evalAtVertex (posetOpVertex V) Sp) :=
    (IntervalCorrespondence.mapHomotopyCategoryCompIso r _).symm ≪≫
      eqToIso (congrArg mapHomotopyCategory hv)
  let lam := homotopyNatTransOfHomotopy (presheafLegHomotopy (X := X) V)
  have : IsIso (adj₁.unit.app (HomotopyCategory.mk K)) := by
    rw [ordinaryAdjunction_unit_app]
    exact isIso_homMk_of_yoneda_const _ K
      (FiniteAlexandrovSheafShape.topUnit_component_yoneda Sp K)
  have hlam : IsIso (homMk (SSet.Edge.ofSimplicialObjectHomotopy
      (presheafLegHomotopy (X := X) V).toSimplicialObjectHomotopy
        ((constDiagramFunctor B Sp).app (op ⦋0⦌) K))) := by
    refine isIso_homMk_of_yoneda_const _ K ?_
    rw [simplicialHomotopy_component_yoneda]
    have hl : CartesianMonoidalCategory.lift
        (SSet.const ((constDiagramFunctor B Sp).app (op ⦋0⦌) K)) (𝟙 (Δ[1] : SSet.{u + 1})) =
        CartesianMonoidalCategory.lift (SSet.const K) (𝟙 _) ≫
          (constDiagramFunctor B Sp ▷ (Δ[1] : SSet.{u + 1})) := by
      rw [CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
    change CartesianMonoidalCategory.lift
        (SSet.const ((constDiagramFunctor B Sp).app (op ⦋0⦌) K)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
      (FiniteAlexandrovSheafShape.topCounit Sp ≫ evalAtVertex (posetOpVertex V) Sp) = _
    rw [hl, Category.assoc, ← Category.assoc (constDiagramFunctor B Sp ▷ _),
      FiniteAlexandrovSheafShape.topCounit_const, Category.assoc,
      constDiagramFunctor_evalAtVertex, Category.comp_id, CartesianMonoidalCategory.lift_fst]
  have : IsIso (lam.app ((mapHomotopyCategory (constDiagramFunctor B Sp)).obj
      (HomotopyCategory.mk K))) := hlam
  have key := isIso_unit_comp_leg adjΔ lam
    (IntervalCorrespondence.mapHomotopyCategoryCompIso ι
      (evalAtVertex (posetOpVertex (⊤ : Opens X)) Sp)).symm
    adj₂ e₄ adj₁ adjρ e₂ e₅ (HomotopyCategory.mk K)
  have h1 : adjΔ.unit.app (HomotopyCategory.mk K) = homMk (η.component K) :=
    ordinaryAdjunction_unit_app η hη K
  have h3 : lam.app (HomotopyCategory.mk (ι.app (op ⦋0⦌) ((constantSheafFunctor X).app (op ⦋0⦌) K)))
      = (sheafLeg V).app (HomotopyCategory.mk ((constantSheafFunctor X).app (op ⦋0⦌) K)) := by
    show (homotopyNatTransOfHomotopy (presheafLegHomotopy (X := X) V)).app _ = _
    rw [homotopyNatTransOfHomotopy_app, sheafLeg, homotopyNatTransOfHomotopy_app]
    refine congrArg homMk (SSet.Edge.ext (SSet.yonedaEquiv.symm.injective ?_))
    have hl2 : CartesianMonoidalCategory.lift
        (SSet.const ((constantSheafFunctor X).app (op ⦋0⦌) K)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
          (ι ▷ (Δ[1] : SSet.{u + 1})) = CartesianMonoidalCategory.lift
            (SSet.const (ι.app (op ⦋0⦌) ((constantSheafFunctor X).app (op ⦋0⦌) K))) (𝟙 _) := by
      rw [CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
    refine (simplicialHomotopy_component_yoneda (presheafLegHomotopy (X := X) V) _).trans
      (Eq.trans ?_ (simplicialHomotopy_component_yoneda (sheafLegHomotopy (X := X) V) _).symm)
    change _ = CartesianMonoidalCategory.lift (SSet.const _) (𝟙 _) ≫
      ((ι ▷ (Δ[1] : SSet.{u + 1})) ≫ (presheafLegHomotopy (X := X) V).h)
    rw [← Category.assoc, hl2]
  have hid : ∀ y, (IntervalCorrespondence.mapHomotopyCategoryCompIso ι
      (evalAtVertex (posetOpVertex (⊤ : Opens X)) Sp)).hom.app y = 𝟙 _ := fun _ ↦ rfl
  simp only [Iso.symm_inv, hid] at key
  rw [h1] at key
  rw [← h3]
  exact key

end StalkTheorem

/-! ### The unit comparison on the smallest neighbourhoods -/

section Comparison

variable {X : Type (u + 1)} [TopologicalSpace X]

/-- The shape of the smallest neighbourhoods: the opposite of the poset of opens which are the
smallest neighbourhood of one of their points. -/
abbrev smallestShape (X : Type (u + 1)) [TopologicalSpace X] : SSet.{u + 1} :=
  nerve (posetSubBelow (· ∈ smallestNeighborhoods X) (⊤ : Opens X))ᵒᵖ

/-- The inclusion of the smallest neighbourhoods into the opens. -/
noncomputable abbrev smallestInclusion (X : Type (u + 1)) [TopologicalSpace X] :
    smallestShape X ⟶ nerve (Opens X)ᵒᵖ :=
  nerveMap (posetSubBelowIncl (· ∈ smallestNeighborhoods X) (⊤ : Opens X))

/-- The restriction of a sheaf to the smallest neighbourhoods, as a cone with apex `Γ(X; F)` whose
legs are the restrictions `F(X) ⟶ F(V)`. -/
noncomputable def smallestCone (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    simplicialLeftCone (smallestShape X) ⟶ spaces.{u} :=
  posetCone (· ∈ smallestNeighborhoods X) ⊤ ≫ sheafDiagram F

/-- The apex of `smallestCone F` is `Γ(X; F)`. -/
theorem smallestCone_point (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    simplicialLeftConePoint.app _ ≫ smallestCone F =
      SSet.const ((sheafGlobalSections X spaces.{u}).app (op ⦋0⦌) F) := by
  change simplicialJoinInl _ _ ≫ posetCone _ _ ≫ sheafDiagram F = _
  rw [posetCone_inl_assoc, SSet.const_comp]
  congr 1
  rw [sheafDiagram]
  exact (evalAtVertex_app_functionSpaceVertexEquiv _ _).symm.trans
    (congrArg (fun v ↦ (evalAtVertex (posetOpVertex (⊤ : Opens X)) spaces.{u}).app (op ⦋0⦌) v)
      (Equiv.apply_symm_apply _ F.val))

/-- The base of `smallestCone F` is the restriction of `F` to the smallest neighbourhoods. -/
theorem smallestCone_base (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    simplicialLeftConeDiagram.app _ ≫ smallestCone F = smallestInclusion X ≫ sheafDiagram F := by
  change simplicialJoinInr _ _ ≫ posetCone _ _ ≫ sheafDiagram F = _
  rw [posetCone_inr_assoc]

/-- If every point has a finite open neighbourhood, `smallestCone F` is a limit cone. -/
theorem isLimitDiagram_smallestCone (hFin : ∀ x : X, ∃ U : Opens X, x ∈ U ∧ (U : Set X).Finite)
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) : IsLimitDiagram (smallestCone F) :=
  (isSheaf_sheafDiagram F).isLimitDiagram_posetCone_smallest hFin ⊤

/-- The cylinder of the arrows `X ⟶ U` of `Opens(X)ᵒᵖ`, as a homotopy from `const ∘ ev_X` to the
identity of presheaves. -/
noncomputable def topCounitHomotopy (X : Type (u + 1)) [TopologicalSpace X] :
    SSet.Homotopy (evalAtVertex (posetOpVertex (⊤ : Opens X)) spaces.{u} ≫
      constDiagramFunctor (nerve (Opens X)ᵒᵖ) spaces.{u}) (𝟙 _) :=
  LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder
    (FiniteAlexandrovSheafShape.topCounit spaces.{u})
    (FiniteAlexandrovSheafShape.topCounit_start _) (FiniteAlexandrovSheafShape.topCounit_end _)

private theorem vertex_eq_posetOpVertex (w : (nerve (Opens X)ᵒᵖ) _⦋0⦌) :
    w = posetOpVertex ((w.obj 0).unop) :=
  ComposableArrows.ext₀ rfl

variable [Small.{u} X]
  (η : AdjunctionUnitTransformation (constantSheafFunctor X) (sheafGlobalSections X spaces.{u}))

/-- The edge `const (Γ(X; Δ K)) ⟶ Δ K` of presheaves given by the arrows `X ⟶ U` of
`Opens(X)ᵒᵖ`, the counit of `const ⊣ ev_⊤` at `Δ K`. -/
noncomputable def counitEdge (K : spaces.{u} _⦋0⦌) :
    SSet.Edge ((constDiagramFunctor (nerve (Opens X)ᵒᵖ) spaces.{u}).app (op ⦋0⦌)
        ((constantSheafFunctor X ≫ sheafGlobalSections X spaces.{u}).app (op ⦋0⦌) K))
      ((sheavesOfSpace X spaces.{u}).ι.app (op ⦋0⦌) ((constantSheafFunctor X).app (op ⦋0⦌) K)) :=
  let e := SSet.Edge.ofSimplicialObjectHomotopy (topCounitHomotopy X).toSimplicialObjectHomotopy
    ((sheavesOfSpace X spaces.{u}).ι.app (op ⦋0⦌) ((constantSheafFunctor X).app (op ⦋0⦌) K))
  SSet.Edge.mk e.edge e.src_eq e.tgt_eq

/-- The map `const K ⟶ Δ K` of presheaves whose component at `U` is the unit
`K ⟶ Γ(X; Δ K)` followed by the restriction `Γ(X; Δ K) ⟶ (Δ K)(U)`. -/
noncomputable def unitDiagramMap (K : spaces.{u} _⦋0⦌) :
    HomotopyCategory.mk ((constDiagramFunctor (nerve (Opens X)ᵒᵖ) spaces.{u}).app (op ⦋0⦌) K) ⟶
      HomotopyCategory.mk ((sheavesOfSpace X spaces.{u}).ι.app (op ⦋0⦌)
        ((constantSheafFunctor X).app (op ⦋0⦌) K)) :=
  homMk ((η.component K).map (constDiagramFunctor (nerve (Opens X)ᵒᵖ) spaces.{u})) ≫
    homMk (counitEdge K)

omit [Small.{u} X] in
private theorem unitComparison_source (K : spaces.{u} _⦋0⦌) :
    diagramHomotopyObject (SSet.const K : smallestShape X ⟶ spaces.{u}) =
      (mapHomotopyCategory ((pre (smallestInclusion X)).app spaces.{u})).obj
        (HomotopyCategory.mk
          ((constDiagramFunctor (nerve (Opens X)ᵒᵖ) spaces.{u}).app (op ⦋0⦌) K)) := by
  rw [SSet.mapHomotopyCategory_obj_mk]
  show HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (SSet.const K)) = _
  congr 1
  rw [← constDiagramFunctor_app_zero, ← constDiagramFunctor_pre (smallestInclusion X)]
  rfl

private theorem unitComparison_target (K : spaces.{u} _⦋0⦌) :
    (mapHomotopyCategory ((pre (smallestInclusion X)).app spaces.{u})).obj
        (HomotopyCategory.mk ((sheavesOfSpace X spaces.{u}).ι.app (op ⦋0⦌)
          ((constantSheafFunctor X).app (op ⦋0⦌) K))) =
      diagramHomotopyObject (smallestInclusion X ≫
        sheafDiagram ((constantSheafFunctor X).app (op ⦋0⦌) K)) := by
  rw [SSet.mapHomotopyCategory_obj_mk]
  congr 1
  rw [← functionSpaceVertexEquiv_pre, sheafDiagram, Equiv.apply_symm_apply]
  rfl

/-- **The unit comparison** `const K ⟶ (Δ K)|_T` of diagrams on the smallest neighbourhoods, in the
homotopy category of `Fun(T, 𝒮)`. Its component at `V` is the unit `K ⟶ Γ(X; Δ K)` of the given
unit transformation `η` of `Δ ⊣ Γ`, followed by the restriction `Γ(X; Δ K) ⟶ (Δ K)(V)`. -/
noncomputable def unitComparison (K : spaces.{u} _⦋0⦌) :
    diagramHomotopyObject (SSet.const K : smallestShape X ⟶ spaces.{u}) ⟶
      diagramHomotopyObject (smallestInclusion X ≫
        sheafDiagram ((constantSheafFunctor X).app (op ⦋0⦌) K)) :=
  eqToHom (unitComparison_source K) ≫
    (mapHomotopyCategory ((pre (smallestInclusion X)).app spaces.{u})).map (unitDiagramMap η K) ≫
    eqToHom (unitComparison_target K)

variable (hFin : ∀ x : X, ∃ U : Opens X, x ∈ U ∧ (U : Set X).Finite)
include hFin

private theorem isIso_evalAtVertex_map_unitDiagramMap (hη : η.IsUnit) (K : spaces.{u} _⦋0⦌)
    {V : Opens X} (hV : V ∈ smallestNeighborhoods X) :
    IsIso ((mapHomotopyCategory (evalAtVertex (posetOpVertex V) spaces.{u})).map
      (unitDiagramMap η K)) := by
  let Sp := spaces.{u}
  let c := constDiagramFunctor (nerve (Opens X)ᵒᵖ) Sp
  let ev := evalAtVertex (posetOpVertex V) Sp
  let F := (constantSheafFunctor X).app (op ⦋0⦌) K
  have hce : ∀ {n : SimplexCategoryᵒᵖ} (z : Sp.obj n), ev.app n (c.app n z) = z := fun z ↦ by
    change (c ≫ ev).app _ z = _
    rw [constDiagramFunctor_evalAtVertex]
    rfl
  have hl2 : CartesianMonoidalCategory.lift (SSet.const F) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
      ((sheavesOfSpace X Sp).ι ▷ (Δ[1] : SSet.{u + 1})) = CartesianMonoidalCategory.lift
        (SSet.const ((sheavesOfSpace X Sp).ι.app (op ⦋0⦌) F)) (𝟙 _) := by
    rw [CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
  have hb : ((counitEdge K).map ev).edge = (SSet.Edge.ofSimplicialObjectHomotopy
      (sheafLegHomotopy (X := X) V).toSimplicialObjectHomotopy F).edge := by
    apply SSet.yonedaEquiv.symm.injective
    refine (SSet.yonedaEquiv_symm_comp (SSet.Edge.ofSimplicialObjectHomotopy
      (topCounitHomotopy X).toSimplicialObjectHomotopy
        ((sheavesOfSpace X Sp).ι.app (op ⦋0⦌) F)).edge ev).symm.trans ?_
    refine (congrArg (· ≫ ev) (simplicialHomotopy_component_yoneda (topCounitHomotopy X) _)).trans
      (Eq.trans ?_ (simplicialHomotopy_component_yoneda (sheafLegHomotopy (X := X) V) F).symm)
    change (CartesianMonoidalCategory.lift (SSet.const ((sheavesOfSpace X Sp).ι.app (op ⦋0⦌) F))
        (𝟙 _) ≫ FiniteAlexandrovSheafShape.topCounit Sp) ≫ ev =
      CartesianMonoidalCategory.lift (SSet.const F) (𝟙 _) ≫
        (((sheavesOfSpace X Sp).ι ▷ (Δ[1] : SSet.{u + 1})) ≫
          (FiniteAlexandrovSheafShape.topCounit Sp ≫ ev))
    rw [← Category.assoc _ ((sheavesOfSpace X Sp).ι ▷ _), hl2, Category.assoc]
  rw [unitDiagramMap, CategoryTheory.Functor.map_comp]
  refine (isIso_homMk_comp_congr (((η.component K).map c).map ev) ((counitEdge K).map ev)
    (η.component K) (SSet.Edge.ofSimplicialObjectHomotopy
      (sheafLegHomotopy (X := X) V).toSimplicialObjectHomotopy F)
    (hce K) (hce _) rfl (hce (η.component K).edge) hb).2 ?_
  exact isIso_unit_comp_sheafLeg X hFin η hη K hV

/-- **The unit comparison is an equivalence.** For every unit transformation `η` of `Δ ⊣ Γ`, the
map `const K ⟶ (Δ K)|_T` of diagrams on the smallest neighbourhoods given by the unit and the
restriction legs is an isomorphism in the homotopy category of `Fun(T, 𝒮)`. -/
theorem isIso_unitComparison (hη : η.IsUnit) (K : spaces.{u} _⦋0⦌) :
    IsIso (unitComparison η K) := by
  let Sp := spaces.{u}
  let T := smallestNeighborhoods X
  let B := nerve (Opens X)ᵒᵖ
  let Pp := posetObjProp (· ∈ T)
  let A := FiniteAlexandrovSheafShape.smallestSubcategory X
  let iA := (fullSubcategory B Pp).ι
  let r := (pre iA).app Sp
  let i' : smallestShape X ⟶ A := Subcomplex.lift (smallestInclusion X)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ (x.obj 0).unop.2.2)
  have hi : smallestInclusion X = i' ≫ iA := (Subcomplex.lift_ι _ _).symm
  let : ((ihom A).obj Sp).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom B).obj Sp).Quasicategory := functorSimplicialSet_quasicategory _ _
  suffices h : IsIso ((mapHomotopyCategory ((pre (smallestInclusion X)).app Sp)).map
      (unitDiagramMap η K)) by
    rw [unitComparison]
    infer_instance
  have hr : IsIso ((mapHomotopyCategory r).map (unitDiagramMap η K)) := by
    rw [LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_iff]
    intro w
    change IsIso ((mapHomotopyCategory r ⋙ mapHomotopyCategory (evalAtVertex w Sp)).map
      (unitDiagramMap η K))
    rw [← NatIso.isIso_map_iff
      (IntervalCorrespondence.mapHomotopyCategoryCompIso r (evalAtVertex w Sp)),
      show r ≫ evalAtVertex w Sp = evalAtVertex (iA.app (op ⦋0⦌) w) Sp from
        pre_app_comp_evalAtVertex _ _ _]
    have hw := vertex_eq_posetOpVertex (iA.app (op ⦋0⦌) w)
    have hV : ((iA.app (op ⦋0⦌) w).obj 0).unop ∈ T := by
      have := (mem_fullSubcategory_obj _ _).1 w.2 (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)
      exact this
    rw [hw]
    exact isIso_evalAtVertex_map_unitDiagramMap η hFin hη K hV
  have e : (pre (smallestInclusion X)).app Sp = r ≫ (pre i').app Sp := by
    rw [hi, pre_map]
    rfl
  rw [e]
  rw [NatIso.isIso_map_iff
    (IntervalCorrespondence.mapHomotopyCategoryCompIso r ((pre i').app Sp))]
  change IsIso ((mapHomotopyCategory ((pre i').app Sp)).map
    ((mapHomotopyCategory r).map (unitDiagramMap η K)))
  infer_instance

end Comparison

/-! ### The components of the global sections of a constant sheaf -/

section Components

variable {X : Type (u + 1)} [TopologicalSpace X] [Small.{u} X]
  (hFin : ∀ x : X, ∃ U : Opens X, x ∈ U ∧ (U : Set X).Finite)
  (η : AdjunctionUnitTransformation (constantSheafFunctor X) (sheafGlobalSections X spaces.{u}))
  (hη : η.IsUnit)

instance small_smallestShape : FunctorToTypes.Small.{u} (smallestShape X) :=
  have : Small.{u} (Opens X) :=
    small_of_injective (β := Set X) (f := fun U ↦ (U : Set X)) SetLike.coe_injective
  small_nerve_op

include hFin in
/-- `smallestCone F` as an object of the homotopy category of limiting cones. -/
noncomputable def smallestLimitingCone (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    LimitingConeDiagrams (smallestShape X) :=
  ⟨diagramHomotopyObject (smallestCone F), by
    exact (congrArg (fun q : simplicialLeftCone (smallestShape X) ⟶ spaces.{u} ↦ IsLimitDiagram q)
      (Equiv.symm_apply_apply (functionSpaceVertexEquiv _ _) (smallestCone F))).mpr
        (isLimitDiagram_smallestCone hFin F)⟩

omit [Small.{u} X] in
private theorem smallestLimitingCone_base (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    (limitingConeBaseDiagramFunctor (smallestShape X)).obj (smallestLimitingCone hFin F) =
      diagramHomotopyObject (smallestInclusion X ≫ sheafDiagram F) := by
  change (mapHomotopyCategory ((pre (simplicialLeftConeDiagram.app (smallestShape X))).app
    spaces.{u})).obj (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (smallestCone F))) =
      HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (smallestInclusion X ≫ sheafDiagram F))
  rw [SSet.mapHomotopyCategory_obj_mk]
  congr 1
  rw [functionSpaceVertexEquiv_pre, smallestCone_base]
  rfl

include hη in
/-- The equivalence of lifted limit apexes induced by `unitComparison`: from the chosen limit of the
constant diagram `const K` on the smallest neighbourhoods to `Γ(X; Δ K)`. -/
noncomputable def unitApexIso (K : spaces.{u} _⦋0⦌) :
    (limitingApexSpaceFunctor (smallestShape X)).obj
        (chosenLimitingCone (diagramHomotopyObject (SSet.const K : smallestShape X ⟶ spaces.{u}))) ≅
      (limitingApexSpaceFunctor (smallestShape X)).obj
        (smallestLimitingCone hFin ((constantSheafFunctor X).app (op ⦋0⦌) K)) :=
  have := isIso_unitComparison η hFin hη K
  (liftedLimitFunctorOnConesIso (smallestShape X)).symm.app _ ≪≫
    (liftedLimitFunctor (smallestShape X)).mapIso
      (eqToIso (chosenLimitingCone_base _) ≪≫ asIso (unitComparison η K) ≪≫
        eqToIso (smallestLimitingCone_base hFin _).symm) ≪≫
    (liftedLimitFunctorOnConesIso (smallestShape X)).app _

omit [Small.{u} X] in
private theorem π₀_apex_eq (c : LimitingConeDiagrams (smallestShape X)) :
    π₀ ((limitingApexSpaceFunctor (smallestShape X)).obj c).obj =
      π₀ ((SSet.uliftFunctor.{u + 1, u}).obj (spaces.vertexEquiv (SSet.yonedaEquiv
        (simplicialLeftConePoint.app _ ≫ (functionSpaceVertexEquiv _ _).symm
          (SSet.HomotopyCategory.objEquiv c.obj)))).obj) := by
  rw [limitingApexSpaceFunctor_obj]

omit [Small.{u} X] in
private theorem π₀_smallestLimitingCone_eq (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    π₀ ((limitingApexSpaceFunctor (smallestShape X)).obj (smallestLimitingCone hFin F)).obj =
      π₀ ((SSet.uliftFunctor.{u + 1, u}).obj
        (spaces.vertexEquiv ((sheafGlobalSections X spaces.{u}).app (op ⦋0⦌) F)).obj) := by
  rw [π₀_apex_eq]
  change π₀ ((SSet.uliftFunctor.{u + 1, u}).obj (spaces.vertexEquiv (SSet.yonedaEquiv
    (simplicialLeftConePoint.app _ ≫ (functionSpaceVertexEquiv _ _).symm
      (functionSpaceVertexEquiv _ _ (smallestCone F))))).obj) = _
  rw [Equiv.symm_apply_apply, smallestCone_point, SSet.yonedaEquiv_const]

include hFin hη in
/-- **Path components of the global sections of the constant sheaf, canonically.** Let `X` be a
small space in which every point has a finite open neighbourhood, and suppose that the shape of the
smallest neighbourhoods is the universe lift of a small simplicial set `K₀`. Let `η` be a unit
transformation of the adjunction `Δ ⊣ Γ` between the Book's `constantSheafFunctor` and
`sheafGlobalSections`. For every space `K`, this is the bijection between the path components of
`Γ(X; Δ K)` and the homotopy classes of maps `K₀ ⟶ K` induced by `unitComparison η K`: the map of
limits over the smallest neighbourhoods induced by the unit `K ⟶ Γ(X; Δ K)` followed by the
restriction legs `Γ(X; Δ K) ⟶ (Δ K)(V)`, which is an equivalence of diagrams
(`isIso_unitComparison`), followed by `conePointClass` for the chosen limit of the constant
diagram. -/
noncomputable def constantSheafComponentsEquiv {K₀ : SSet.{u}}
    (j : (SSet.uliftFunctor.{u + 1, u}).obj K₀ ≅ smallestShape X) (K : spaces.{u} _⦋0⦌) :
    π₀ (spaces.vertexEquiv ((constantSheafFunctor X ≫
        sheafGlobalSections X spaces.{u}).app (op ⦋0⦌) K)).obj ≃
      (simplicialMapClasses K₀).obj (spaces.vertexEquiv K).obj :=
  let S := smallestShape X
  let c₀ := chosenLimitingCone (diagramHomotopyObject (SSet.const K : S ⟶ spaces.{u}))
  let q₀ := (functionSpaceVertexEquiv _ _).symm (SSet.HomotopyCategory.objEquiv c₀.obj)
  have ha : simplicialLeftConePoint.app S ≫ q₀ =
      SSet.const (SSet.yonedaEquiv (simplicialLeftConePoint.app S ≫ q₀)) := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hy : simplicialLeftConeDiagram.app S ≫ q₀ = SSet.const K := by
    have h := chosenLimitingCone_base (diagramHomotopyObject (SSet.const K : S ⟶ spaces.{u}))
    have hc : c₀.obj = diagramHomotopyObject q₀ := by
      change c₀.obj = HomotopyCategory.mk (functionSpaceVertexEquiv _ _
        ((functionSpaceVertexEquiv _ _).symm (SSet.HomotopyCategory.objEquiv c₀.obj)))
      rw [Equiv.apply_symm_apply]
      exact (SSet.HomotopyCategory.objEquiv.symm_apply_apply _).symm
    change (mapHomotopyCategory ((pre (simplicialLeftConeDiagram.app S)).app _)).obj c₀.obj = _
      at h
    rw [hc] at h
    change (mapHomotopyCategory ((pre (simplicialLeftConeDiagram.app S)).app _)).obj
      (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ q₀)) =
        HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (SSet.const K)) at h
    rw [SSet.mapHomotopyCategory_obj_mk, functionSpaceVertexEquiv_pre] at h
    exact (functionSpaceVertexEquiv _ _).injective
      (congrArg SSet.HomotopyCategory.objEquiv h)
  have hq : IsLimitDiagram q₀ := c₀.property
  (liftComponentsEquiv _).trans <|
    (Equiv.cast (π₀_smallestLimitingCone_eq hFin _).symm).trans <|
    ((PullbackStableSaturation.KanDiagonals.kanComponents.mapIso
      (unitApexIso hFin η hη K)).toEquiv.symm).trans <|
    (Equiv.cast (π₀_apex_eq c₀)).trans <|
    (liftComponentsEquiv _).symm.trans <|
    Equiv.ofBijective _ (conePointClass_bijective j q₀ ha hy hq)

end Components

/-! ### Finite upper Alexandrov spaces and the crown -/

section Alexandrov

open FiniteAlexandrovSheafShape

variable {Q : Type u} [PartialOrder Q] [TopologicalSpace Q] [Finite Q]
  (hOpen : ∀ U : Set Q, IsOpen U ↔ IsUpperSet U)
  (η : AdjunctionUnitTransformation (constantSheafFunctor (ULift.{u + 1} Q))
    (sheafGlobalSections (ULift.{u + 1} Q) spaces.{u}))
  (hη : η.IsUnit)

include hOpen hη in
/-- **Global sections of constant sheaves on a finite upper Alexandrov space, canonically.** For a
unit transformation `η` of `Δ ⊣ Γ` and a space `K`, the bijection `π₀ Γ(Q; Δ K) ≃ π₀ Fun(N(Q), K)`
induced by the unit `K ⟶ Γ(Q; Δ K)` and the restrictions `Γ(Q; Δ K) ⟶ (Δ K)(↑q)` to the principal
opens (`constantSheafComponentsEquiv`). -/
noncomputable def alexandrovComponentsEquiv (K : spaces.{u} _⦋0⦌) :
    π₀ (spaces.vertexEquiv ((constantSheafFunctor (ULift.{u + 1} Q) ≫
        sheafGlobalSections (ULift.{u + 1} Q) spaces.{u}).app (op ⦋0⦌) K)).obj ≃
      (simplicialMapClasses (nerve Q)).obj (spaces.vertexEquiv K).obj :=
  constantSheafComponentsEquiv forall_exists_finite_nhd η hη
    (principalNerveIso hOpen (fun V ↦ V ≤ ⊤ ∧ V ∈ smallestNeighborhoods (ULift.{u + 1} Q))
      (fun _ ↦ ⟨And.right, fun h ↦ ⟨le_top, h⟩⟩)) K

end Alexandrov

section Crown

open FiniteAlexandrovSheafShape AlexandrovCrown

variable (η : AdjunctionUnitTransformation (constantSheafFunctor (ULift.{1} AlexandrovCrown.P))
    (sheafGlobalSections (ULift.{1} AlexandrovCrown.P) spaces.{0}))
  (hη : η.IsUnit)

include hη in
/-- **The crown, canonically.** For a unit transformation `η` of `Δ ⊣ Γ` on the four-point crown
`P`, the bijection `π₀ Γ(P; Δ N(B C₂)) ≃ π₀ Fun(N(P), N(B C₂))` given by the unit and the
restriction legs at the principal opens (`alexandrovComponentsEquiv`). -/
noncomputable def crownClassesEquiv : π₀ (spaces.vertexEquiv crownGlobalSections).obj ≃
    (simplicialMapClasses (nerve AlexandrovCrown.P)).obj (nerve AlexandrovCrown.B) :=
  alexandrovComponentsEquiv (fun _ ↦ Iff.rfl) η hη crownCoefficients

include hη in
/-- The canonical bijection `π₀ Γ(P; Δ N(B C₂)) ≃ Bool`: `crownClassesEquiv` followed by the
square monodromy of `crownMapClassesEquiv`. -/
noncomputable def crownComponentsEquiv : π₀ (spaces.vertexEquiv crownGlobalSections).obj ≃ Bool :=
  (crownClassesEquiv η hη).trans crownMapClassesEquiv

include hη in
/-- `crownComponentsEquiv` is the monodromy of the class given by `crownClassesEquiv`. -/
theorem crownComponentsEquiv_apply (x : π₀ (spaces.vertexEquiv crownGlobalSections).obj) :
    crownComponentsEquiv η hη x = crownMapClassesEquiv (crownClassesEquiv η hη x) := by
  rw [crownComponentsEquiv, Equiv.trans_apply]

include hη in
/-- The component of `Γ(P; Δ N(B C₂))` with monodromy `s` is the one which the unit and the
restriction legs send to the class of the normal form `norm s`. -/
theorem crownComponentsEquiv_symm (s : Bool) :
    (crownComponentsEquiv η hη).symm s =
      (crownClassesEquiv η hη).symm (simplicialMapClass (nerveMap (norm s))) := by
  rw [crownComponentsEquiv, Equiv.symm_trans_apply, crownMapClassesEquiv_symm]

include hη in
/-- The two components of `Γ(P; Δ N(B C₂))`, corresponding under the canonical bijection to the
untwisted and twisted local systems `norm false` and `norm true`, are different. -/
theorem crownComponentsEquiv_symm_false_ne_true :
    (crownComponentsEquiv η hη).symm false ≠ (crownComponentsEquiv η hη).symm true :=
  fun h ↦ Bool.false_ne_true ((crownComponentsEquiv η hη).symm.injective h)

end Crown

end FiniteAlexandrovConstantSheafUnit
end HigherToposTheory
