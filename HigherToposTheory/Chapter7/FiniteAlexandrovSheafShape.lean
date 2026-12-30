module

public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter5.AdjunctionUnit
public import HigherToposTheory.Chapter5.SmallSetLocalityTransfer
public import HigherToposTheory.Chapter5.SpacesCotensorPoints
public import HigherToposTheory.Chapter7.AlexandrovCrownMonodromy
public import HigherToposTheory.Chapter7.BasisSheaves
public import HigherToposTheory.Chapter7.InverseImageSheaves
public import HigherToposTheory.Chapter7.SheafLocalHomotopyDimension

import HigherToposTheory.Chapter1.RealizationHausdorff
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.LeftAdjointSpaces
import HigherToposTheory.Chapter5.OrdinarySiftedCategories
import HigherToposTheory.Chapter6.OrdinarySimplicialObjects
import HigherToposTheory.Chapter6.SmallKanExtensionSections
import HigherToposTheory.Chapter7.KSheavesToSheaves
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.PointwiseRightKanRestriction
import HigherToposTheory.Chapter7.PosetConeCofinality
import all HigherToposTheory.Chapter6.CoveringSievePlusConstruction
import all HigherToposTheory.Chapter7.IrreducibleSpaceShape
import all HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms

/-!
# Sheaves of spaces on finite Alexandrov spaces and global sections of constant sheaves

[HTT Remark 7.1.0.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=708) (April 9, 2017,
printed p. 690) says that for a space `X` which is not paracompact the comparison
`φ : [X, |K|] ⟶ π₀ Γ(X; Δ K)` of HTT Theorem 7.1.0.1 need not be bijective. Here `Δ = p^*` is
the constant sheaf functor and `Γ = p_*` the global sections. We compute `π₀ Γ(X; Δ K)` in the
Book's `Shv(X)` for a finite partially ordered set with its upper Alexandrov topology, and deduce
the failure of bijectivity on the four-point crown of `Chapter7/AlexandrovCrownMonodromy.lean`.

As elsewhere in the Book, `Shv(X)` with values in `spaces.{u}` is formed for the copy
`ULift.{u + 1} Q` of the space `Q`, and `Fun(N(Q), 𝒮)` is formed on the universe lift of `N(Q)`.

## Main results

* `isSheaf_iff_smallestRightKan`: if every point of `X` has a finite open neighbourhood, a
  presheaf is a sheaf if and only if it is a pointwise right Kan extension of its restriction to
  the smallest neighbourhoods. The converse direction holds for every covering sieve, including
  the empty one. The smallest neighbourhoods need not be closed under intersection.
* `trivialKanFibrations_smallestFullRestriction`: hence restriction of sheaves to the smallest
  neighbourhoods is a trivial Kan fibration.
* `principalRestriction`, `trivialKanFibrations_principalRestriction`,
  `categoricalEquivalences_principalRestriction`: for a finite poset `Q` with the upper
  Alexandrov topology, the smallest neighbourhoods are the principal opens `↑q`, and restriction
  `Shv(Q; 𝒮) ⟶ Fun(N(Q), 𝒮)` along `q ↦ ↑q` is a categorical equivalence. An arrow `q ⟶ q'`
  goes to the inclusion `↑q' ⊆ ↑q` (`principalFunctor`).
* `constDiagramFunctor_isLeftAdjoint_evalAtVertex_top`: for a poset `P` with a largest element,
  the constant diagram functor `C ⟶ Fun(N(Pᵒᵖ), C)` is left adjoint to evaluation at `⊤`, with
  the unit `topUnit` whose components are identities (`topUnit_component_yoneda`,
  `topUnit_isUnit`).
* `nonempty_equiv_π₀_constantSheaf_globalSections`: for a small space in which every point has a
  finite open neighbourhood, the path components of `Γ(X; Δ K)`, for the Book's
  `constantSheafFunctor`, are the homotopy classes of maps from the shape of the smallest
  neighbourhoods to `K`. For a finite upper Alexandrov space `Q` this is
  `π₀ Γ(Q; Δ K) ≃ π₀ Fun(N(Q), K)` (`nonempty_equiv_π₀_constantSheaf_globalSections_alexandrov`).
* `nonempty_equiv_bool_π₀_crown_globalSections`: for the crown `P` and `K = N(B C₂)` this set has
  two elements. The classes of `norm false` and `norm true` are the two homotopy classes of maps
  `N(P) ⟶ N(B C₂)` (`simplicialMapClass_norm_ne`, `simplicialMapClass_eq_norm`).
* `not_surjective_crown_realization`: hence no function `[P, |N(B C₂)|] ⟶ π₀ Γ(P; Δ N(B C₂))` is
  surjective, so the comparison of HTT Remark 7.1.0.2 is not bijective for this `P`.

## The argument

The constant sheaf functor is defined as some left adjoint of `Γ`, so we identify it by
uniqueness of left adjoints (`IsQuasicategoryLeftAdjoint.areHomotopic_of_commonRightAdjoint`).
Let `A` be the full subcategory of `N(Opens(X)ᵒᵖ)` on the smallest neighbourhoods, `r` the
restriction of presheaves to `A` and `R` a right Kan extension section of `r` with `R ≫ r = 𝟙`
(`exists_rightKanSection`). Its values are sheaves, so `R` factors through an inverse `R'` of the
restriction of sheaves. Composing the adjunctions `const ⊣ ev_⊤`, `r ⊣ R` and `R' ⊣ (r on Shv)`
shows that `K ↦ R'(const K)` is left adjoint to `Γ`, so it is homotopic to `Δ`. Finally
`Γ(R'(const K))` is the apex of the limit cone `posetCone` over the diagram which is constant with
value `K`, so `conePointClass_bijective` identifies its components with homotopy classes of maps.
The adjunction `const ⊣ ev_⊤` has identity unit and the counit given by the arrows `⊤ ⟶ U` of
`Opens(X)ᵒᵖ`, as in `Chapter7/IrreducibleSpaceShape.lean`.

## Scope

The equivalences of path components are stated here as `Nonempty`. They are identified with the
map induced by the unit `K ⟶ Γ(Δ K)` and the restriction legs at the smallest neighbourhoods in
`Chapter7/FiniteAlexandrovConstantSheafUnit.lean` (`constantSheafComponentsEquiv`,
`alexandrovComponentsEquiv`, `crownComponentsEquiv`), which uses the explicit unit `topUnit` of
`const ⊣ ev_⊤` and its counit cylinder given here.

The comparison map `φ` itself, whose existence for arbitrary `X` is the
first clause of HTT Remark 7.1.0.2, is not constructed here: the second clause follows because no
function between these sets is surjective. The row `7.1.0.2` therefore remains `planned`.
-/

public section

open TopologicalSpace HigherToposTheory.PointwiseKanExtension
open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet CartesianMonoidalCategory
open HigherToposTheory.SmallSetLocality
open scoped Simplicial

universe u

namespace HigherToposTheory
namespace FiniteAlexandrovSheafShape

noncomputable section

variable {P : Type u} [PartialOrder P] [OrderTop P]

omit [OrderTop P] in
private theorem nerve_op_hom_ext {K : SSet.{u}} {f g : K ⟶ nerve Pᵒᵖ}
    (h : ∀ x : K _⦋0⦌, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) : f = g := by
  apply SSet.hom_ext
  rintro ⟨d⟩
  apply ConcreteCategory.hom_ext
  intro x
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  let v := SimplexCategory.const ⦋0⦌ d i
  have restrict (t : K ⟶ nerve Pᵒᵖ) :
      (t.app (op d) x).obj i = (t.app (op ⦋0⦌) (K.map v.op x)).obj 0 := by
    rw [NatTrans.naturality_apply]
    rfl
  rw [restrict f, restrict g, h]

/-- The arrows `⊤ ⟶ U` of `Pᵒᵖ`, from the constant functor at `⊤` to the identity. -/
private def topTransformation : (Functor.const Pᵒᵖ).obj (op ⊤) ⟶ 𝟭 Pᵒᵖ where
  app _ := (homOfLE le_top).op
  naturality _ _ _ := Subsingleton.elim _ _

private abbrev topCylinder : nerve Pᵒᵖ ⊗ Δ[1] ⟶ nerve Pᵒᵖ :=
  nerveNatTransCylinder (topTransformation (P := P))

private abbrev topPoint : (Δ[0] : SSet.{u}) ⟶ nerve Pᵒᵖ := SSet.const (posetOpVertex (⊤ : P))

private theorem nerveMap_const_top :
    nerveMap ((Functor.const Pᵒᵖ).obj (op (⊤ : P))) = stdSimplex.isTerminalObj₀.from _ ≫ topPoint :=
  nerve_op_hom_ext fun _ ↦ ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)

private theorem topCylinder_start :
    SSet.ι₀ ≫ topCylinder (P := P) = stdSimplex.isTerminalObj₀.from _ ≫ topPoint := by
  rw [ι₀_nerveNatTransCylinder, nerveMap_const_top]

private theorem topCylinder_end : SSet.ι₁ ≫ topCylinder (P := P) = 𝟙 _ := by
  rw [ι₁_nerveNatTransCylinder]
  rfl

private theorem topCylinder_top :
    (topPoint ▷ (Δ[1] : SSet.{u})) ≫ topCylinder (P := P) = fst _ _ ≫ topPoint := by
  apply nerve_op_hom_ext
  intro z
  rcases IrreducibleSpaceShape.intervalCases z with hz | hz
  · rw [hz]
    have h := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ nerve Pᵒᵖ ↦ f.app (op ⦋0⦌) z.1)
      (show SSet.ι₀ ≫ (topPoint ▷ (Δ[1] : SSet.{u})) ≫ topCylinder (P := P) =
        SSet.ι₀ ≫ fst _ _ ≫ topPoint by
          rw [← Category.assoc, show SSet.ι₀ ≫ (topPoint ▷ (Δ[1] : SSet.{u})) =
            topPoint ≫ SSet.ι₀ from rfl, Category.assoc, topCylinder_start, SSet.ι₀_fst_assoc]
          rw [← Category.assoc, show topPoint ≫ stdSimplex.isTerminalObj₀.from (nerve Pᵒᵖ) = 𝟙 _
            from stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp])
    exact h
  · rw [hz]
    have h := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ nerve Pᵒᵖ ↦ f.app (op ⦋0⦌) z.1)
      (show SSet.ι₁ ≫ (topPoint ▷ (Δ[1] : SSet.{u})) ≫ topCylinder (P := P) =
        SSet.ι₁ ≫ fst _ _ ≫ topPoint by
          rw [← Category.assoc, show SSet.ι₁ ≫ (topPoint ▷ (Δ[1] : SSet.{u})) =
            topPoint ≫ SSet.ι₁ from rfl, Category.assoc, topCylinder_end, SSet.ι₁_fst_assoc,
            Category.comp_id])
    exact h

omit [PartialOrder P] [OrderTop P] in
private theorem evalAtVertex_point_cancel {C Z : SSet.{u}} (x : (Δ[0] : SSet.{u}) _⦋0⦌)
    {f g : Z ⟶ (ihom (Δ[0] : SSet.{u})).obj C}
    (h : f ≫ evalAtVertex x C = g ≫ evalAtVertex x C) : f = g := by
  have hs : snd (Δ[0] : SSet.{u}) Z ≫ lift (SSet.const x) (𝟙 Z) = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp
  have key (k : Z ⟶ (ihom (Δ[0] : SSet.{u})).obj C) :
      uncurry k = snd _ Z ≫ (k ≫ evalAtVertex x C) := by
    rw [comp_evalAtVertex, ← Category.assoc, hs, Category.id_comp]
  apply uncurry_injective
  rw [key f, key g, h]

private theorem pre_topPoint (C : SSet.{u}) :
    (pre (topPoint (P := P))).app C =
      evalAtVertex (posetOpVertex (⊤ : P)) C ≫ constDiagramFunctor (Δ[0] : SSet.{u}) C := by
  apply evalAtVertex_point_cancel (stdSimplex.obj₀Equiv.symm 0)
  rw [pre_app_comp_evalAtVertex, Category.assoc, constDiagramFunctor_evalAtVertex,
    Category.comp_id]
  rfl

private abbrev topCounit (C : SSet.{u}) :
    (ihom (nerve Pᵒᵖ)).obj C ⊗ Δ[1] ⟶ (ihom (nerve Pᵒᵖ)).obj C :=
  IrreducibleSpaceShape.preCylinder topCylinder C

private theorem topCounit_start (C : SSet.{u}) :
    SSet.ι₀ ≫ topCounit (P := P) C =
      evalAtVertex (posetOpVertex (⊤ : P)) C ≫ constDiagramFunctor (nerve Pᵒᵖ) C := by
  have hpre := constDiagramFunctor_pre (C := C) (stdSimplex.isTerminalObj₀.from (nerve Pᵒᵖ))
  rw [topCounit, IrreducibleSpaceShape.preCylinder_endpoint _ _ SSet.ι₀ _ rfl,
    topCylinder_start, pre_map, NatTrans.comp_app, pre_topPoint, Category.assoc, hpre]

private theorem topCounit_end (C : SSet.{u}) : SSet.ι₁ ≫ topCounit (P := P) C = 𝟙 _ := by
  rw [topCounit, IrreducibleSpaceShape.preCylinder_endpoint _ _ SSet.ι₁ _ rfl,
    topCylinder_end, pre_id, NatTrans.id_app]

private theorem topCounit_const (C : SSet.{u}) :
    (constDiagramFunctor (nerve Pᵒᵖ) C ▷ (Δ[1] : SSet.{u})) ≫ topCounit (P := P) C =
      fst C Δ[1] ≫ constDiagramFunctor (nerve Pᵒᵖ) C := by
  have hpre := constDiagramFunctor_pre (C := C) (stdSimplex.isTerminalObj₀.from (nerve Pᵒᵖ))
  rw [topCounit, ← hpre, comp_whiskerRight, Category.assoc,
    IrreducibleSpaceShape.pre_preCylinder,
    show topCylinder (P := P) ≫ stdSimplex.isTerminalObj₀.from (nerve Pᵒᵖ) =
      fst _ _ ≫ stdSimplex.isTerminalObj₀.from (nerve Pᵒᵖ) from
      stdSimplex.isTerminalObj₀.hom_ext _ _,
    IrreducibleSpaceShape.preCylinder_fst, whiskerRight_fst_assoc]

/-- The identity unit `C ⟶ ev_⊤ ∘ const = 𝟙` of the adjunction of
`constDiagramFunctor_isLeftAdjoint_evalAtVertex_top`. -/
def topUnit (C : SSet.{u}) :
    AdjunctionUnitTransformation (constDiagramFunctor (nerve Pᵒᵖ) C)
      (evalAtVertex (posetOpVertex (⊤ : P)) C) :=
  IrreducibleSpaceShape.strictIdentityUnit
    (constDiagramFunctor_evalAtVertex (nerve Pᵒᵖ) C (posetOpVertex (⊤ : P)))

/-- The components of `topUnit` are degenerate edges. -/
theorem topUnit_component_yoneda (C : SSet.{u}) (x : C _⦋0⦌) :
    SSet.yonedaEquiv.symm ((topUnit (P := P) C).component x).edge = SSet.const x := by
  rw [AdjunctionUnitTransformation.component_yoneda]
  exact CartesianMonoidalCategory.lift_fst _ _

/-- `topUnit` is a unit transformation. -/
theorem topUnit_isUnit (C : SSet.{u}) [C.Quasicategory] : (topUnit (P := P) C).IsUnit := by
  let : ((ihom (nerve Pᵒᵖ)).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hsq := constDiagramFunctor_evalAtVertex (nerve Pᵒᵖ) C (posetOpVertex (⊤ : P))
  refine IrreducibleSpaceShape.splitAdjunctionUnit_isUnit hsq (topCounit C)
    (topCounit_start C) (topCounit_end C) (topCounit_const C) ?_
  have hq : evalAtVertex (posetOpVertex (⊤ : P)) C =
      (pre (topPoint (P := P))).app C ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C := by
    rw [pre_app_comp_evalAtVertex]
    rfl
  rw [hq, topCounit, ← Category.assoc, IrreducibleSpaceShape.preCylinder_pre, topCylinder_top,
    IrreducibleSpaceShape.preCylinder_fst, Category.assoc]

/-- **Evaluation at the largest element `⊤` is right adjoint to the constant diagram.** For a
partially ordered set `P` with a largest element, evaluation at `⊤` of presheaves on `P` with values
in a quasicategory `C` is right adjoint to the constant diagram functor `C ⟶ Fun(N(Pᵒᵖ), C)`, with
identity unit (`topUnit`). -/
theorem constDiagramFunctor_isLeftAdjoint_evalAtVertex_top (C : SSet.{u}) [C.Quasicategory] :
    IsQuasicategoryLeftAdjoint (constDiagramFunctor (nerve Pᵒᵖ) C)
      (evalAtVertex (posetOpVertex (⊤ : P)) C) := by
  let : ((ihom (nerve Pᵒᵖ)).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2
    ⟨topUnit C, topUnit_isUnit C⟩

/-! ### Sheaves on a locally finite space -/

omit [PartialOrder P] [OrderTop P] in
theorem isSheaf_iff_smallestRightKan {X : Type u} [TopologicalSpace X]
    (hFin : ∀ x : X, ∃ U : Opens X, x ∈ U ∧ (U : Set X).Finite)
    {C : SSet.{u}} [C.Quasicategory] (F : nerve (Opens X)ᵒᵖ ⟶ C) :
    IsSheaf F ↔ IsPointwiseRightKan (posetObjProp (· ∈ smallestNeighborhoods X)) F := by
  rw [isPointwiseRightKan_posetObjProp_iff]
  constructor
  · intro hF U _
    exact hF.isLimitDiagram_posetCone_smallest hFin U
  · intro hF
    have hLim (U : Opens X) :
        IsLimitDiagram (posetCone (· ∈ smallestNeighborhoods X) U ≫ F) := by
      by_cases hU : U ∈ smallestNeighborhoods X
      · exact isLimitDiagram_posetCone_of_prop F hU
      · exact hF U hU
    intro U S hS
    refine (isLimitDiagram_posetCone_iff_of_middle F
      (Q₀ := (· ∈ smallestNeighborhoods X)) (Q₁ := (· ∈ S)) ?_
      (fun V _ _ ↦ hLim V)).2 (hLim U)
    intro V hVU hV
    obtain ⟨x, hxV, hsmall⟩ := hV
    obtain ⟨W, hWS, hxW⟩ := Set.mem_iUnion₂.1 (hS.2.2 (hVU hxV))
    exact hS.1 (hsmall W hxW) hWS

omit [PartialOrder P] [OrderTop P] in
private theorem isIso_top_inclusion (D : SSet.{u}) :
    IsIso (fullSubcategory D ⊤).ι := by
  have h : fullSubcategory D ⊤ = ⊤ := by
    ext d x
    exact iff_of_true ((mem_fullSubcategory_obj _ _).2 fun _ ↦ trivial) trivial
  rw [h]
  infer_instance

end

section Sheaves

variable (X : Type (u + 1)) [TopologicalSpace X]

/-- The full simplicial subcategory of `N(Opens(X)ᵒᵖ)` on the smallest neighbourhoods. -/
abbrev smallestSubcategory : SSet.{u + 1} :=
  (fullSubcategory (nerve (Opens X)ᵒᵖ) (posetObjProp (· ∈ smallestNeighborhoods X)) : SSet.{u + 1})

/-- Restriction of sheaves of spaces to the smallest neighbourhoods. -/
noncomputable def smallestFullRestriction :
    (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) ⟶ (ihom (smallestSubcategory X)).obj spaces.{u} :=
  (sheavesOfSpace X spaces.{u}).ι ≫
    (pre (fullSubcategory (nerve (Opens X)ᵒᵖ) (posetObjProp (· ∈ smallestNeighborhoods X))).ι).app
      spaces.{u}

variable [Small.{u} X] (hFin : ∀ x : X, ∃ U : Opens X, x ∈ U ∧ (U : Set X).Finite)
include hFin

theorem trivialKanFibrations_smallestFullRestriction :
    trivialKanFibrations (smallestFullRestriction X) := by
  let T := smallestNeighborhoods X
  let N := nerve (Opens X)ᵒᵖ
  let P := posetObjProp (· ∈ T)
  let A := smallestSubcategory X
  have : Small.{u} (Opens X) :=
    small_of_injective (β := Set X) (f := fun U ↦ (U : Set X)) SetLike.coe_injective
  have : FunctorToTypes.Small.{u} N := small_nerve_op
  have := isIso_top_inclusion ((ihom A).obj spaces.{u})
  let s : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) ⟶
      (fullSubcategory ((ihom A).obj spaces.{u}) ⊤ : SSet.{u + 1}) :=
    smallestFullRestriction X ≫ inv (fullSubcategory _ ⊤).ι
  have hs : s ≫ (fullSubcategory _ ⊤).ι = smallestFullRestriction X := by
    simp [s]
  have h : trivialKanFibrations s :=
    trivialKanFibrations_restriction_of_isPointwiseRightKan (Iso.refl A) (Category.id_comp _)
      (L := sheafObjects X spaces.{u}) (M := ⊤) (fun F ↦ ?_)
      (fun F₀ _ x ↦ ?_) hs
  · rw [← hs]
    exact trivialKanFibrations.comp_mem _ _ h (trivialKanFibrations.of_isIso _)
  · change IsSheaf
        ((functionSpaceVertexEquiv N spaces.{u}).symm
          (functionSpaceVertexEquiv N spaces.{u} F)) ↔
        IsPointwiseRightKan P F ∧ True
    rw [Equiv.symm_apply_apply, and_true]
    exact isSheaf_iff_smallestRightKan hFin F
  · have hSmall := small_rightCommaLink P x
    exact (@exists_limitDiagram_spaces _ hSmall _).imp fun _ h ↦ ⟨h.1, h.2.2⟩

/-- **Global sections of constant sheaves on a locally finite space.** Let `X` be a small space in
which every point has a finite open neighbourhood, and let `K` be a space. Suppose that the shape
of the smallest neighbourhoods is the universe lift of a small simplicial set `K₀`. Then the path
components of `Γ(X; Δ K)` are the homotopy classes of maps `K₀ ⟶ K`. -/
theorem nonempty_equiv_π₀_constantSheaf_globalSections {K₀ : SSet.{u}}
    (j : (SSet.uliftFunctor.{u + 1, u}).obj K₀ ≅
      nerve (posetSubBelow (· ∈ smallestNeighborhoods X) ⊤)ᵒᵖ)
    (K : spaces.{u} _⦋0⦌) :
    Nonempty (π₀ (spaces.vertexEquiv ((constantSheafFunctor X ≫
        sheafGlobalSections X spaces.{u}).app (op ⦋0⦌) K)).obj ≃
      (simplicialMapClasses K₀).obj (spaces.vertexEquiv K).obj) := by
  let Sp := spaces.{u}
  let T := smallestNeighborhoods X
  let B := nerve (Opens X)ᵒᵖ
  let Pp := posetObjProp (· ∈ T)
  let A := smallestSubcategory X
  let iA := (fullSubcategory B Pp).ι
  let r := (pre iA).app Sp
  let Shv := (sheavesOfSpace X Sp : SSet.{u + 1})
  have : Small.{u} (Opens X) :=
    small_of_injective (β := Set X) (f := fun U ↦ (U : Set X)) SetLike.coe_injective
  have : FunctorToTypes.Small.{u} B := small_nerve_op
  let : ((ihom A).obj Sp).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom B).obj Sp).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨R, hR, hRr, hRK⟩ := exists_rightKanSection (X := Sp) Pp
    fun {_} _ d ↦ CoveringSievePlus.exists_colimitDiagram_spaces_op d
  have hsheaf (v : ((ihom A).obj Sp) _⦋0⦌) :
      IsSheaf ((functionSpaceVertexEquiv B Sp).symm (R.app (op ⦋0⦌) v)) :=
    (isSheaf_iff_smallestRightKan hFin _).2 (hRK v)
  let R' : (ihom A).obj Sp ⟶ Shv := Subcomplex.lift R
    (range_le_fullSubcategory_of_vertices _ _ fun v ↦ hsheaf v)
  have hR' : R' ≫ (sheavesOfSpace X Sp).ι = R := Subcomplex.lift_ι _ _
  let ρ := smallestFullRestriction X
  have hρR : R' ≫ ρ = 𝟙 _ := by
    change R' ≫ (sheavesOfSpace X Sp).ι ≫ r = _
    rw [← Category.assoc, hR', hRr]
  have hρ := trivialKanFibrations_smallestFullRestriction X hFin
  have hρeq : categoricalEquivalences ρ :=
    categoricalEquivalence_of_rlp_monomorphisms
      (by rwa [← trivialKanFibrations_eq_rlp_monomorphisms])
  obtain ⟨t, ht₁, ht₂⟩ := (categoricalEquivalences_iff_exists_inverse ρ).1 hρeq
  have ht₁ := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 ht₁
  have hR't : AreHomotopic R' t := by
    have h := ht₁.comp_left R'
    rw [← Category.assoc, hρR, Category.id_comp, Category.comp_id] at h
    exact h.symm
  have hρR' : AreHomotopic (ρ ≫ R') (𝟙 _) := (hR't.comp_left ρ).trans ht₁
  have hAdjR' : IsQuasicategoryLeftAdjoint R' ρ :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id (by rw [hρR]; exact .refl _) hρR'
  have hAdj₁ := constDiagramFunctor_isLeftAdjoint_evalAtVertex_top (P := Opens X) Sp
  have hAdj := isQuasicategoryLeftAdjoint_comp _ _ _ _
    (isQuasicategoryLeftAdjoint_comp _ _ _ _ hAdj₁ hR) hAdjR'
  have hΓ : R ≫ evalAtVertex (posetOpVertex (⊤ : Opens X)) Sp =
      R' ≫ sheafGlobalSections X Sp := by
    rw [← hR']
    rfl
  rw [hΓ, ← Category.assoc] at hAdj
  have hAdj' := hAdj.of_areHomotopic_right
    ((hρR'.comp_right (sheafGlobalSections X Sp)).trans (by rw [Category.id_comp]; exact .refl _))
  have hΔ := (constantSheafFunctor_isLeftAdjoint X).areHomotopic_of_commonRightAdjoint hAdj'
  obtain ⟨e⟩ := (areHomotopic_iff_nonempty_iso _ _).1 (hΔ.comp_right (sheafGlobalSections X Sp))
  have e' := (spacesπ₀.mapIso ((SSet.mapHomotopyCategory (evalAtVertex K Sp)).mapIso e)).toEquiv
  rw [SSet.mapHomotopyCategory_obj_mk, SSet.mapHomotopyCategory_obj_mk,
    evalAtVertex_app_functionSpaceVertexEquiv, evalAtVertex_app_functionSpaceVertexEquiv,
    spacesπ₀_obj, spacesπ₀_obj] at e'
  refine ⟨e'.trans ?_⟩
  let w := (constDiagramFunctor B Sp ≫ r).app (op ⦋0⦌) K
  have hw : w = functionSpaceVertexEquiv A Sp (SSet.const K) := by
    change (constDiagramFunctor B Sp ≫ (pre iA).app Sp).app (op ⦋0⦌) K = _
    rw [constDiagramFunctor_pre, constDiagramFunctor_app_zero]
  let G := (functionSpaceVertexEquiv B Sp).symm (R.app (op ⦋0⦌) w)
  have hval : (((constDiagramFunctor B Sp ≫ r) ≫ R') ≫ sheafGlobalSections X Sp).app (op ⦋0⦌) K =
      G.app (op ⦋0⦌) (posetOpVertex ⊤) := by
    change (R' ≫ sheafGlobalSections X Sp).app _ w = _
    rw [← hΓ]
    change (evalAtVertex _ Sp).app _ (R.app _ w) = _
    rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv B Sp) (R.app _ w),
      evalAtVertex_app_functionSpaceVertexEquiv]
  rw [hval]
  have hGres : iA ≫ G = SSet.const K := by
    apply (functionSpaceVertexEquiv A Sp).injective
    rw [← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply, ← hw]
    change (R ≫ r).app _ w = _
    rw [hRr]
    rfl
  let q := posetCone (· ∈ T) (⊤ : Opens X) ≫ G
  have hq : IsLimitDiagram q := by
    by_cases hT : (⊤ : Opens X) ∈ T
    · exact isLimitDiagram_posetCone_of_prop G hT
    · exact (isPointwiseRightKan_posetObjProp_iff _ G).1 (hRK w) ⊤ hT
  have ha : simplicialLeftConePoint.app _ ≫ q = SSet.const (G.app (op ⦋0⦌) (posetOpVertex ⊤)) := by
    change simplicialJoinInl _ _ ≫ posetCone _ _ ≫ G = _
    rw [posetCone_inl_assoc, SSet.const_comp]
  have hy : simplicialLeftConeDiagram.app _ ≫ q = SSet.const K := by
    change simplicialJoinInr _ _ ≫ posetCone _ _ ≫ G = _
    rw [posetCone_inr_assoc]
    have hfac : nerveMap (posetSubBelowIncl (· ∈ T) ⊤) =
        Subcomplex.lift (nerveMap (posetSubBelowIncl (· ∈ T) ⊤))
          (range_le_fullSubcategory_of_vertices _ _ fun x ↦ (x.obj 0).unop.2.2) ≫ iA :=
      (Subcomplex.lift_ι _ _).symm
    rw [hfac, Category.assoc, hGres, SSet.comp_const]
    rfl
  exact Equiv.ofBijective _ (conePointClass_bijective j q ha hy hq)

end Sheaves

/-! ### Universe lifts of nerves -/

section ULiftNerve

variable {C : Type u} [SmallCategory C] {D : Type (u + 1)} [Category.{u + 1} D]

/-- An isomorphism of categories `C ≅ D`, with `C` small, identifies the universe lift of the nerve
of `C` with the nerve of `D`. -/
@[expose] def uliftNerveIso (F : C ⥤ D) (G : D ⥤ C) (h₁ : F ⋙ G = 𝟭 C) (h₂ : G ⋙ F = 𝟭 D) :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve C) ≅ nerve D where
  hom := { app _ := ↾fun x ↦ (x.down ⋙ F : ComposableArrows D _), naturality _ _ _ := rfl }
  inv := { app _ := ↾fun y ↦ ULift.up (y ⋙ G : ComposableArrows C _), naturality _ _ _ := rfl }
  hom_inv_id := by
    ext n x
    change ULift.up (x.down ⋙ (F ⋙ G)) = x
    rw [h₁]
    rfl
  inv_hom_id := by
    ext n y
    change y ⋙ (G ⋙ F) = y
    rw [h₂]
    rfl

/-- On simplices, `uliftNerveIso` composes a chain with `F`. -/
theorem uliftNerveIso_hom_app (F : C ⥤ D) (G : D ⥤ C) (h₁ : F ⋙ G = 𝟭 C) (h₂ : G ⋙ F = 𝟭 D)
    (n : SimplexCategoryᵒᵖ) (x : ComposableArrows C n.unop.len) :
    (uliftNerveIso F G h₁ h₂).hom.app n (ULift.up x) = x ⋙ F :=
  rfl

end ULiftNerve

/-! ### Finite posets with the upper Alexandrov topology -/

section Alexandrov

variable {Q : Type u} [PartialOrder Q] [TopologicalSpace Q]
  (hOpen : ∀ U : Set Q, IsOpen U ↔ IsUpperSet U)

/-- The principal open `↑q = {q' | q ≤ q'}` of the universe lift of an upper Alexandrov space. -/
@[expose] def principalOpen (q : Q) : Opens (ULift.{u + 1} Q) :=
  ⟨ULift.down ⁻¹' Set.Ici q, ULift.isOpen_iff.2 ((hOpen _).2 fun _ _ hab ha ↦ le_trans ha hab)⟩

/-- The points of `↑q` are the points above `q`. -/
theorem mem_principalOpen {q : Q} {x : ULift.{u + 1} Q} : x ∈ principalOpen hOpen q ↔ q ≤ x.down :=
  Iff.rfl

/-- `↑q` is contained in every open set containing `q`. -/
theorem principalOpen_le {q : Q} {V : Opens (ULift.{u + 1} Q)} (hq : ULift.up q ∈ V) :
    principalOpen hOpen q ≤ V := by
  intro x hx
  have hV : IsUpperSet (ULift.up ⁻¹' (V : Set (ULift.{u + 1} Q))) :=
    (hOpen _).1 (ULift.isOpen_iff.1 V.isOpen)
  exact hV (show q ≤ x.down from hx) hq

/-- The principal opens reverse the order: `↑q ⊆ ↑q'` if and only if `q' ≤ q`. -/
theorem principalOpen_le_iff (q q' : Q) :
    principalOpen hOpen q ≤ principalOpen hOpen q' ↔ q' ≤ q :=
  ⟨fun h ↦ h (show q ≤ q from le_rfl), fun h _ hx ↦ le_trans h hx⟩

/-- `↑q` is the smallest neighbourhood of `q`. -/
theorem principalOpen_mem (q : Q) :
    principalOpen hOpen q ∈ smallestNeighborhoods (ULift.{u + 1} Q) :=
  ⟨ULift.up q, show q ≤ q from le_rfl, fun _ hV ↦ principalOpen_le hOpen hV⟩

/-- Distinct points have distinct principal opens. -/
theorem principalOpen_injective : Function.Injective (principalOpen hOpen) := fun q q' h ↦
  le_antisymm ((principalOpen_le_iff hOpen q' q).1 h.ge) ((principalOpen_le_iff hOpen q q').1 h.le)

/-- Every smallest neighbourhood is a principal open. -/
theorem exists_principalOpen_eq {V : Opens (ULift.{u + 1} Q)}
    (hV : V ∈ smallestNeighborhoods (ULift.{u + 1} Q)) : ∃ q, principalOpen hOpen q = V := by
  obtain ⟨x, hx, hmin⟩ := hV
  exact ⟨x.down, le_antisymm (principalOpen_le hOpen hx)
    (hmin _ (show x.down ≤ x.down from le_rfl))⟩

variable (p : Opens (ULift.{u + 1} Q) → Prop)
  (hp : ∀ V, p V ↔ V ∈ smallestNeighborhoods (ULift.{u + 1} Q))

/-- The principal opens as a functor `Q ⥤ {V // p V}ᵒᵖ`: an inequality `q ≤ q'` gives the
inclusion `↑q' ⊆ ↑q`. -/
@[expose] def principalFunctor : Q ⥤ { V : Opens (ULift.{u + 1} Q) // p V }ᵒᵖ where
  obj q := op ⟨principalOpen hOpen q, (hp _).2 (principalOpen_mem hOpen q)⟩
  map {q q'} f := (homOfLE ((principalOpen_le_iff hOpen q' q).2 (leOfHom f))).op

/-- The point of which a smallest neighbourhood is the principal open. -/
@[expose] noncomputable def principalPoint (V : { V : Opens (ULift.{u + 1} Q) // p V }) : Q :=
  (exists_principalOpen_eq hOpen ((hp _).1 V.2)).choose

/-- The principal open of `principalPoint V` is `V`. -/
theorem principalOpen_principalPoint (V : { V : Opens (ULift.{u + 1} Q) // p V }) :
    principalOpen hOpen (principalPoint hOpen p hp V) = V.1 :=
  (exists_principalOpen_eq hOpen ((hp _).1 V.2)).choose_spec

/-- The inverse of `principalFunctor`. -/
@[expose] noncomputable def principalInverse : { V : Opens (ULift.{u + 1} Q) // p V }ᵒᵖ ⥤ Q where
  obj V := principalPoint hOpen p hp V.unop
  map {V W} f := homOfLE (by
    have h : W.unop.1 ≤ V.unop.1 := leOfHom f.unop
    rw [← principalOpen_principalPoint hOpen p hp W.unop,
      ← principalOpen_principalPoint hOpen p hp V.unop] at h
    exact (principalOpen_le_iff hOpen _ _).1 h)

/-- `principalInverse` is a left inverse of `principalFunctor`. -/
theorem principalFunctor_comp_inverse :
    principalFunctor hOpen p hp ⋙ principalInverse hOpen p hp = 𝟭 Q :=
  CategoryTheory.Functor.ext (fun q ↦ principalOpen_injective hOpen
    (principalOpen_principalPoint hOpen p hp
      ⟨principalOpen hOpen q, (hp _).2 (principalOpen_mem hOpen q)⟩))
    (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- `principalInverse` is a right inverse of `principalFunctor`. -/
theorem principalInverse_comp_functor :
    principalInverse hOpen p hp ⋙ principalFunctor hOpen p hp = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun V ↦ congrArg op (Subtype.ext
    (principalOpen_principalPoint hOpen p hp V.unop))) (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- The universe lift of `N(Q)` is the nerve of the poset of principal opens, with the reversed
inclusions. -/
@[expose] noncomputable def principalNerveIso :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve Q) ≅ nerve { V : Opens (ULift.{u + 1} Q) // p V }ᵒᵖ :=
  uliftNerveIso (principalFunctor hOpen p hp) (principalInverse hOpen p hp)
    (principalFunctor_comp_inverse hOpen p hp) (principalInverse_comp_functor hOpen p hp)

/-- On simplices, `principalNerveIso` sends a chain `q₀ ≤ ⋯ ≤ qₙ` to `↑q₀ ⊇ ⋯ ⊇ ↑qₙ`. -/
theorem principalNerveIso_hom_app (n : SimplexCategoryᵒᵖ) (x : ComposableArrows Q n.unop.len) :
    (principalNerveIso hOpen p hp).hom.app n (ULift.up x) = x ⋙ principalFunctor hOpen p hp :=
  rfl

end Alexandrov

/-! ### Sheaves on finite upper Alexandrov spaces -/

private theorem isIso_pre_app_hom {A A' : SSet.{u}} (e : A ≅ A') (C : SSet.{u}) :
    IsIso ((pre e.hom).app C) :=
  ⟨(pre e.inv).app C, by rw [← NatTrans.comp_app, ← pre_map, e.inv_hom_id, pre_id]; rfl,
    by rw [← NatTrans.comp_app, ← pre_map, e.hom_inv_id, pre_id]; rfl⟩

section AlexandrovSheaves

variable {Q : Type u} [PartialOrder Q] [TopologicalSpace Q]
  (hOpen : ∀ U : Set Q, IsOpen U ↔ IsUpperSet U)

/-- The restriction of sheaves on `ULift Q` to the principal opens `↑q`, as diagrams on the universe
lift of `N(Q)`. It is precomposition with `q ↦ ↑q`; an arrow `q ⟶ q'` goes to the inclusion
`↑q' ⊆ ↑q`. -/
noncomputable def principalRestriction :
    (sheavesOfSpace (ULift.{u + 1} Q) spaces.{u} : SSet.{u + 1}) ⟶
      (ihom ((SSet.uliftFunctor.{u + 1, u}).obj (nerve Q))).obj spaces.{u} :=
  (sheavesOfSpace (ULift.{u + 1} Q) spaces.{u}).ι ≫
    (pre ((principalNerveIso hOpen (· ∈ smallestNeighborhoods (ULift.{u + 1} Q))
      (fun _ ↦ Iff.rfl)).hom ≫ basisInclusion (smallestNeighborhoods (ULift.{u + 1} Q)))).app
        spaces.{u}

/-- On simplices, the map along which `principalRestriction` precomposes is `q ↦ ↑q`. -/
theorem principalNerveIso_basisInclusion_app (n : SimplexCategoryᵒᵖ)
    (x : ComposableArrows Q n.unop.len) :
    ((principalNerveIso hOpen (· ∈ smallestNeighborhoods (ULift.{u + 1} Q)) (fun _ ↦ Iff.rfl)).hom ≫
        basisInclusion (smallestNeighborhoods (ULift.{u + 1} Q))).app n (ULift.up x) =
      x ⋙ principalFunctor hOpen _ (fun _ ↦ Iff.rfl) ⋙
        posetSubIncl (· ∈ smallestNeighborhoods (ULift.{u + 1} Q)) :=
  rfl

/-- `principalRestriction` is `smallestFullRestriction` followed by an isomorphism. -/
theorem principalRestriction_eq :
    principalRestriction hOpen = smallestFullRestriction (ULift.{u + 1} Q) ≫
      (pre ((principalNerveIso hOpen (· ∈ smallestNeighborhoods (ULift.{u + 1} Q))
        (fun _ ↦ Iff.rfl)).hom ≫ (posetFullIso _).hom)).app spaces.{u} := by
  rw [principalRestriction, smallestFullRestriction, basisInclusion, ← posetFullIso_hom_ι,
    ← Category.assoc, pre_map, NatTrans.comp_app, Category.assoc]

variable [Finite Q]

omit [PartialOrder Q] in
theorem forall_exists_finite_nhd :
    ∀ x : ULift.{u + 1} Q, ∃ U : Opens (ULift.{u + 1} Q),
      x ∈ U ∧ (U : Set (ULift.{u + 1} Q)).Finite :=
  fun _ ↦ ⟨⊤, trivial, Set.toFinite _⟩

/-- **Sheaves on a finite upper Alexandrov space.** Restriction to the principal opens is a trivial
Kan fibration from `Shv(Q; 𝒮)` to `Fun(N(Q), 𝒮)`. -/
theorem trivialKanFibrations_principalRestriction :
    trivialKanFibrations (principalRestriction hOpen) := by
  rw [principalRestriction_eq]
  have : IsIso ((pre ((principalNerveIso hOpen (· ∈ smallestNeighborhoods (ULift.{u + 1} Q))
      (fun _ ↦ Iff.rfl)).hom ≫ (posetFullIso _).hom)).app spaces.{u}) :=
    isIso_pre_app_hom ((principalNerveIso hOpen (· ∈ smallestNeighborhoods (ULift.{u + 1} Q))
      (fun _ ↦ Iff.rfl)) ≪≫ posetFullIso _) spaces.{u}
  exact trivialKanFibrations.comp_mem _ _
    (trivialKanFibrations_smallestFullRestriction _ forall_exists_finite_nhd)
    (trivialKanFibrations.of_isIso _)

/-- **Sheaves on a finite upper Alexandrov space.** Restriction to the principal opens is a
categorical equivalence `Shv(Q; 𝒮) ⟶ Fun(N(Q), 𝒮)`. -/
theorem categoricalEquivalences_principalRestriction :
    categoricalEquivalences (principalRestriction hOpen) :=
  categoricalEquivalence_of_rlp_monomorphisms
    (by rw [← trivialKanFibrations_eq_rlp_monomorphisms]
        exact trivialKanFibrations_principalRestriction hOpen)

include hOpen in
/-- **Global sections of constant sheaves on a finite upper Alexandrov space.** For every space `K`,
the path components of `Γ(Q; Δ K)` are the homotopy classes of maps `N(Q) ⟶ K`, that is the path
components of `Fun(N(Q), K)`. -/
theorem nonempty_equiv_π₀_constantSheaf_globalSections_alexandrov (K : spaces.{u} _⦋0⦌) :
    Nonempty (π₀ (spaces.vertexEquiv ((constantSheafFunctor (ULift.{u + 1} Q) ≫
        sheafGlobalSections (ULift.{u + 1} Q) spaces.{u}).app (op ⦋0⦌) K)).obj ≃
      (simplicialMapClasses (nerve Q)).obj (spaces.vertexEquiv K).obj) :=
  nonempty_equiv_π₀_constantSheaf_globalSections _ forall_exists_finite_nhd
    (principalNerveIso hOpen (fun V ↦ V ≤ ⊤ ∧ V ∈ smallestNeighborhoods (ULift.{u + 1} Q))
      (fun _ ↦ ⟨And.right, fun h ↦ ⟨le_top, h⟩⟩)) K

end AlexandrovSheaves

/-! ### The four-point crown -/

section Crown

open AlexandrovCrown

/-- The nerve of the one-object groupoid `B C₂`, as a space. -/
noncomputable def crownCoefficients : spaces.{0} _⦋0⦌ :=
  spaces.ofKan ⟨nerve AlexandrovCrown.B, kanComplex_nerve_of_isGroupoid AlexandrovCrown.B⟩

/-- The homotopy classes of maps `N(P) ⟶ N(B C₂)` are classified by square monodromy. -/
noncomputable def crownMapClassesEquiv :
    (simplicialMapClasses (nerve AlexandrovCrown.P)).obj (nerve AlexandrovCrown.B) ≃ Bool :=
  (π₀Functor.mapIso
    (nerveFunctorCategoryIso AlexandrovCrown.P AlexandrovCrown.B)).toEquiv.symm.trans components

private theorem mapπ₀_component (F : AlexandrovCrown.P ⥤ AlexandrovCrown.B) :
    mapπ₀ (nerveFunctorCategoryIso AlexandrovCrown.P AlexandrovCrown.B).hom (component F) =
      simplicialMapClass (nerveMap F) := by
  refine (mapπ₀_mk _ _).trans ?_
  rw [← nerveFunctorCategoryComparison_vertex F, simplicialMapClass, Equiv.apply_symm_apply]
  rfl

/-- The class with monodromy `s` is the class of the normal form `norm s`. -/
theorem crownMapClassesEquiv_symm (s : Bool) :
    crownMapClassesEquiv.symm s = simplicialMapClass (nerveMap (norm s)) :=
  mapπ₀_component (norm s)

/-- The homotopy class of the nerve of a local system `F : P ⥤ B` is determined by its square
monodromy: it is the class of the normal form `norm (parity (edges F))`. -/
theorem crownMapClassesEquiv_nerveMap (F : AlexandrovCrown.P ⥤ AlexandrovCrown.B) :
    crownMapClassesEquiv (simplicialMapClass (nerveMap F)) = parity (edges F) := by
  rw [← mapπ₀_component]
  exact congrArg components ((π₀Functor.mapIso
    (nerveFunctorCategoryIso AlexandrovCrown.P AlexandrovCrown.B)).toEquiv.symm_apply_apply
      (component F))

/-- The class of the nerve of `F : P ⥤ B` is that of `norm (parity (edges F))`. -/
theorem simplicialMapClass_nerveMap (F : AlexandrovCrown.P ⥤ AlexandrovCrown.B) :
    simplicialMapClass (nerveMap F) = simplicialMapClass (nerveMap (norm (parity (edges F)))) := by
  rw [← crownMapClassesEquiv_symm, ← crownMapClassesEquiv_nerveMap, Equiv.symm_apply_apply]

/-- The classes of the untwisted and twisted local systems `norm false` and `norm true` are the
two homotopy classes of maps `N(P) ⟶ N(B C₂)`. -/
theorem simplicialMapClass_norm_ne :
    simplicialMapClass (nerveMap (norm false)) ≠ simplicialMapClass (nerveMap (norm true)) := by
  rw [← crownMapClassesEquiv_symm, ← crownMapClassesEquiv_symm]
  exact fun h ↦ Bool.false_ne_true (crownMapClassesEquiv.symm.injective h)

/-- Every homotopy class of maps `N(P) ⟶ N(B C₂)` is that of `norm false` or of `norm true`. -/
theorem simplicialMapClass_eq_norm
    (c : (simplicialMapClasses (nerve AlexandrovCrown.P)).obj (nerve AlexandrovCrown.B)) :
    c = simplicialMapClass (nerveMap (norm false)) ∨
      c = simplicialMapClass (nerveMap (norm true)) := by
  rw [← crownMapClassesEquiv_symm, ← crownMapClassesEquiv_symm,
    ← crownMapClassesEquiv.symm_apply_apply c]
  cases crownMapClassesEquiv c
  · exact .inl rfl
  · exact .inr rfl

/-- The four points of the crown, numbered `a, b, c, d`. -/
def crownIndex (x : AlexandrovCrown.P) : Fin 4 :=
  AlexandrovCrown.P.casesOn x 0 1 2 3

/-- The crown has four points. -/
instance finite_crown : Finite AlexandrovCrown.P :=
  Finite.of_injective crownIndex (by
    intro x y h
    cases x <;> cases y <;> first | rfl | exact absurd h (by decide))

private theorem crown_hOpen : ∀ U : Set AlexandrovCrown.P, IsOpen U ↔ IsUpperSet U :=
  fun _ ↦ Iff.rfl

/-- The global sections `Γ(P; Δ N(B C₂))` of the constant sheaf with fibre `N(B C₂)` on the crown,
for the Book's `constantSheafFunctor` and `sheafGlobalSections`. -/
noncomputable abbrev crownGlobalSections : spaces.{0} _⦋0⦌ :=
  (constantSheafFunctor (ULift.{1} AlexandrovCrown.P) ≫
    sheafGlobalSections (ULift.{1} AlexandrovCrown.P) spaces.{0}).app (op ⦋0⦌) crownCoefficients

/-- **The crown's constant sheaf with fibre `B C₂`.** The path components of the global sections
of the constant sheaf `Δ N(B C₂)` on the four-point Alexandrov crown are the homotopy classes of
maps `N(P) ⟶ N(B C₂)`, of which there are exactly two. -/
theorem nonempty_equiv_π₀_crown_globalSections :
    Nonempty (π₀ (spaces.vertexEquiv crownGlobalSections).obj ≃
      (simplicialMapClasses (nerve AlexandrovCrown.P)).obj (nerve AlexandrovCrown.B)) :=
  nonempty_equiv_π₀_constantSheaf_globalSections_alexandrov crown_hOpen crownCoefficients

/-- `π₀ Γ(P; Δ N(B C₂))` has exactly two elements. -/
theorem nonempty_equiv_bool_π₀_crown_globalSections :
    Nonempty (π₀ (spaces.vertexEquiv crownGlobalSections).obj ≃
      Bool) :=
  nonempty_equiv_π₀_crown_globalSections.map (·.trans crownMapClassesEquiv)

/-- **HTT Remark 7.1.0.2 on the crown.** For every path-connected `T₁` space `T`, no function from
the homotopy classes of continuous maps `P ⟶ T` to the path components of the global sections of
the constant sheaf `Δ N(B C₂)` on `P` is surjective. -/
theorem not_surjective_crown_globalSections {T : Type*} [TopologicalSpace T] [T1Space T]
    [PathConnectedSpace T]
    (φ : Quot (@ContinuousMap.Homotopic AlexandrovCrown.P T _ _) →
      π₀ (spaces.vertexEquiv crownGlobalSections).obj) :
    ¬ Function.Surjective φ := by
  obtain ⟨e⟩ := nonempty_equiv_bool_π₀_crown_globalSections
  intro hφ
  obtain ⟨f, hf⟩ := (e.surjective.comp hφ) false
  obtain ⟨g, hg⟩ := (e.surjective.comp hφ) true
  have := (homotopy_classes_subsingleton (T := T)).elim f g
  rw [this, hg] at hf
  cases hf

private theorem subsingleton_π₀_nerve_B : Subsingleton (π₀ (nerve AlexandrovCrown.B)) := by
  constructor
  intro x y
  obtain ⟨x, rfl⟩ := π₀.mk_surjective x
  obtain ⟨y, rfl⟩ := π₀.mk_surjective y
  have h : x = y := nerveEquiv.injective (by cases nerveEquiv x; cases nerveEquiv y; rfl)
  rw [h]

/-- The geometric realization of `N(B C₂)` is path connected. -/
theorem pathConnectedSpace_realization_nerve_B : PathConnectedSpace |nerve AlexandrovCrown.B| :=
  have := subsingleton_π₀_nerve_B
  pathConnectedSpace_iff_zerothHomotopy.2
    ⟨⟨realizationComponentEquiv _ (π₀.mk (nerveEquiv.symm AlexandrovCrown.B.star))⟩,
      (realizationComponentEquiv (nerve AlexandrovCrown.B)).symm.subsingleton⟩

/-- **HTT Remark 7.1.0.2: the comparison `φ : [X, |K|] ⟶ π₀ Γ(X; Δ K)` need not be bijective.**
For the four-point Alexandrov crown `X = P` and `K = N(B C₂)`, the homotopy classes of maps from
`P` to the geometric realization `|K|` form a subsingleton, while `π₀ Γ(P; Δ K)` has two elements.
So no function `[P, |K|] ⟶ π₀ Γ(P; Δ K)` is surjective. -/
theorem not_surjective_crown_realization
    (φ : Quot (@ContinuousMap.Homotopic AlexandrovCrown.P |nerve AlexandrovCrown.B| _ _) →
      π₀ (spaces.vertexEquiv crownGlobalSections).obj) :
    ¬ Function.Surjective φ :=
  have : T2Space |nerve AlexandrovCrown.B| := t2Space_realization _
  have := pathConnectedSpace_realization_nerve_B
  not_surjective_crown_globalSections φ

end Crown

end FiniteAlexandrovSheafShape
end HigherToposTheory
