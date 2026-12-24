module

public import HigherToposTheory.Chapter5.AdjunctionEquivalences
public import HigherToposTheory.Chapter5.RightExactInvariance
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter7.RelativeSingularBasisSheaf
public import HigherToposTheory.Chapter7.SheafBasisEquivalences

import all HigherToposTheory.Chapter7.BasisSheaves
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.PosetConeCofinality
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks

/-!
# Equivalence between sheaves on a space and sheaves on a basis, and equivalence invariance of ∞-topoi

Let `X` be a topological space and `B` a basis of `X` closed under binary intersections (for
instance, the open `Fσ` basis `liftedParacompactOpens X` of a paracompact Hausdorff space in
[HTT Proposition 7.1.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=708)). For any
quasicategory `C` admitting limits over `{V ∈ B | V ≤ U}ᵒᵖ` for every open `U`, we show that
restriction along `basisInclusion B : N(Bᵒᵖ) ⟶ N(Opens(X)ᵒᵖ)` induces a trivial Kan fibration
(hence a categorical equivalence) from `Shv(X; C)` to the full subcategory `basisSheaves B C` of
`Fun(N(Bᵒᵖ), C)` spanned by diagrams satisfying `IsBasisSheaf B`.

We also record the categorical-equivalence invariance of `IsInfinityTopos`
([HTT Definition 6.1.0.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=547)), used in
[HTT Corollary 7.1.4.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=721).

## Main results

- `basisSheaves B C`: the full subcategory of `Fun(N(Bᵒᵖ), C)` spanned by `IsBasisSheaf B`.
- `isBasisSheaf_of_isSheaf`: the restriction of a sheaf to an intersection-closed basis satisfies
  descent on `B`.
- `trivialKanFibrations_sheafBasisRestriction`: restriction `Shv(X; C) ⟶ basisSheaves B C` is a
  trivial Kan fibration.
- `basisSheafExtension`: a chosen section `basisSheaves B C ⟶ Shv(X; C)` of
  `sheafBasisRestriction`, which is a categorical equivalence.
- `paracompactBasisSheaves`, `paracompactSheafBasisRestriction`, `paracompactBasisSheafExtension`:
  specialization to `Shv(ULift X; spaces)` and `liftedParacompactOpens X`.
- `IsInfinityTopos.of_categoricalEquivalence`: if `f : X ⟶ Y` is a categorical equivalence of
  quasicategories and `Y` is an `∞`-topos, then `X` is an `∞`-topos.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
  TopologicalSpace
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Basis sheaves and trivial Kan restriction from `Shv(X; C)` -/

section BasisSheaves

variable {X : Type u} [TopologicalSpace X]

/-- The object property on `Fun(N(Bᵒᵖ), C)` cutting out diagrams that satisfy descent on `B`. -/
@[expose]
def basisSheafObjects (B : Set (Opens X)) (C : SSet.{u}) :
    ObjectProperty ((ihom (nerve Bᵒᵖ)).obj C).HomotopyCategory :=
  fun x ↦ IsBasisSheaf B ((functionSpaceVertexEquiv (nerve Bᵒᵖ) C).symm
    (HomotopyCategory.objEquiv x))

/-- The full `∞`-subcategory of `Fun(N(Bᵒᵖ), C)` spanned by diagrams satisfying descent on `B`. -/
@[expose]
def basisSheaves (B : Set (Opens X)) (C : SSet.{u}) :
    ((ihom (nerve Bᵒᵖ)).obj C).Subcomplex :=
  fullSubcategory ((ihom (nerve Bᵒᵖ)).obj C) (basisSheafObjects B C)

instance basisSheaves_quasicategory (B : Set (Opens X)) (C : SSet.{u}) [C.Quasicategory] :
    (basisSheaves B C : SSet.{u}).Quasicategory := by
  let : ((ihom (nerve Bᵒᵖ)).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact fullSubcategory_quasicategory (basisSheafObjects B C)

/-- A vertex of `Fun(N(Bᵒᵖ), C)` lies in `basisSheaves B C` iff its diagram satisfies
`IsBasisSheaf B`. -/
theorem mem_basisSheaves_vertex {B : Set (Opens X)} {C : SSet.{u}} (G : nerve Bᵒᵖ ⟶ C) :
    functionSpaceVertexEquiv (nerve Bᵒᵖ) C G ∈ (basisSheaves B C).obj (op ⦋0⦌) ↔
      IsBasisSheaf B G := by
  rw [basisSheaves, mem_fullSubcategory_obj_zero]
  change IsBasisSheaf B ((functionSpaceVertexEquiv (nerve Bᵒᵖ) C).symm
      (functionSpaceVertexEquiv (nerve Bᵒᵖ) C G)) ↔ _
  rw [Equiv.symm_apply_apply]

/-- Restriction of a sheaf `F : N(Opens(X)ᵒᵖ) ⟶ C` to a basis closed under binary intersections
satisfies descent on `B`. -/
theorem isBasisSheaf_of_isSheaf {B : Set (Opens X)}
    (hinf : ∀ V ∈ B, ∀ W ∈ B, V ⊓ W ∈ B) {C : SSet.{u}} [C.Quasicategory]
    {F : nerve (Opens X)ᵒᵖ ⟶ C} (hF : IsSheaf F) :
    IsBasisSheaf B (basisInclusion B ≫ F) := by
  intro U S hLow hle hCov
  let S' : Set (Opens X) := {W | ∃ V ∈ S, W ≤ V.1}
  have hS' : IsCoveringSieve U.1 S' := by
    refine ⟨fun V W hWV ⟨V₀, hV₀, hWle⟩ ↦ ⟨V₀, hV₀, hWV.trans hWle⟩,
      fun V ⟨V₀, hV₀, hVle⟩ ↦ hVle.trans (hle V₀ hV₀), fun x hx ↦ ?_⟩
    obtain ⟨V, hVS, hxV⟩ := Set.mem_iUnion₂.1 (hCov hx)
    exact Set.mem_iUnion₂.2 ⟨V.1, ⟨V, hVS, le_rfl⟩, hxV⟩
  let SB : Set (Opens X) := {W | ∃ hW : W ∈ B, (⟨W, hW⟩ : B) ∈ S}
  have hLimSB : IsLimitDiagram (posetCone (· ∈ SB) U.1 ≫ F) := by
    refine (isLimitDiagram_posetCone_iff_of_subset F (Q₁ := (· ∈ S'))
      (fun W _ ⟨hWB, hWS⟩ ↦ ⟨⟨W, hWB⟩, hWS, le_rfl⟩)
      fun W _ ⟨V₀, hV₀, hWV₀⟩ ↦ ⟨⟨V₀.1, hle V₀ hV₀, ⟨V₀.2, hV₀⟩, hWV₀⟩,
        .inr fun V₁ h₁ V₂ h₂ ↦ ?_⟩).2 (hF U.1 S' hS')
    rcases h₁.2.1 with ⟨hV₁B, hV₁S⟩
    rcases h₂.2.1 with ⟨hV₂B, hV₂S⟩
    refine ⟨V₁ ⊓ V₂, ⟨inf_le_left.trans h₁.1, ⟨hinf V₁ hV₁B V₂ hV₂B, ?_⟩,
      le_inf h₁.2.2 h₂.2.2⟩, inf_le_left, inf_le_right⟩
    exact hLow (show (⟨V₁ ⊓ V₂, hinf V₁ hV₁B V₂ hV₂B⟩ : B) ≤ ⟨V₁, hV₁B⟩ from
      show V₁ ⊓ V₂ ≤ V₁ from inf_le_left) hV₁S
  let eSub : nerve (posetSubBelow (· ∈ S) U)ᵒᵖ ≅ nerve (posetSubBelow (· ∈ SB) U.1)ᵒᵖ :=
    { hom := nerveMap
        { obj := fun w ↦ op ⟨w.unop.1.1, w.unop.2.1, ⟨w.unop.1.2, w.unop.2.2⟩⟩
          map := fun f ↦ (homOfLE (leOfHom f.unop)).op }
      inv := nerveMap
        { obj := fun w ↦ op ⟨⟨w.unop.1, w.unop.2.2.1⟩, w.unop.2.1, w.unop.2.2.2⟩
          map := fun f ↦ (homOfLE (leOfHom f.unop)).op }
      hom_inv_id := by
        apply nerve_thin_hom_ext; intro _
        exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
      inv_hom_id := by
        apply nerve_thin_hom_ext; intro _
        exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _) }
  have hConeEq : (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ eSub.hom) :
        simplicialJoin _ _ ⟶ simplicialJoin _ _) ≫ posetCone (· ∈ SB) U.1 =
      posetCone (· ∈ S) U ≫ basisInclusion B := by
    apply nerve_join_hom_ext
    · intro y
      rw [← Category.assoc, joinInl_map, Category.id_comp, posetCone_inl, ← Category.assoc,
        posetCone_inl, SSet.const_comp]
      rfl
    · intro y
      rw [← Category.assoc, joinInr_map, Category.assoc, posetCone_inr, ← Category.assoc,
        posetCone_inr]
      rfl
  have hConeF : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ eSub.hom) ≫
        (posetCone (· ∈ SB) U.1 ≫ F) =
      posetCone (· ∈ S) U ≫ (basisInclusion B ≫ F) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F) hConeEq).trans (Category.assoc _ _ _))
  exact (isLimitDiagram_restrict_iff_of_op_cofinal (isCofinal_of_isIso (SSet.opFunctor.mapIso eSub).hom) _).1
    hLimSB |> Eq.mp (congrArg IsLimitDiagram hConeF)

/-- A diagram `F : N(Opens(X)ᵒᵖ) ⟶ C` is a sheaf iff it is a pointwise right Kan extension of its
restriction to an intersection-closed basis `B` and that restriction satisfies `IsBasisSheaf B`. -/
theorem isSheaf_iff_rightKanExtension_and_isBasisSheaf {B : Set (Opens X)}
    (hB : Opens.IsBasis B) (hinf : ∀ V ∈ B, ∀ W ∈ B, V ⊓ W ∈ B)
    {C : SSet.{u}} [C.Quasicategory] (F : nerve (Opens X)ᵒᵖ ⟶ C) :
    IsSheaf F ↔
      IsPointwiseRightKanExtension (posetObjProp (· ∈ B))
        ((fullSubcategory (nerve (Opens X)ᵒᵖ) (posetObjProp (· ∈ B))).ι ≫ F) F ∧
        IsBasisSheaf B (basisInclusion B ≫ F) :=
  ⟨fun hF ↦ ⟨hF.isPointwiseRightKanExtension_basis hB hinf, isBasisSheaf_of_isSheaf hinf hF⟩,
    fun ⟨hRKE, hG⟩ ↦ isSheaf_of_isPointwiseRightKanExtension hB F hRKE hG⟩

/-- Precomposition along `basisInclusion B` on `Shv(X; C)` lands in `basisSheaves B C`. -/
@[expose]
def sheafBasisRestriction {B : Set (Opens X)}
    (hinf : ∀ V ∈ B, ∀ W ∈ B, V ⊓ W ∈ B) (C : SSet.{u}) [C.Quasicategory] :
    (sheavesOfSpace X C : SSet.{u}) ⟶ (basisSheaves B C : SSet.{u}) :=
  Subcomplex.lift ((sheavesOfSpace X C).ι ≫ (pre (basisInclusion B)).app C) (by
    rintro ⟨n⟩ _ ⟨x, rfl⟩
    rw [basisSheaves, mem_fullSubcategory_obj]
    intro v
    have hv := (mem_fullSubcategory_obj (sheafObjects X C) x.1).1 x.2 v
    change IsBasisSheaf B ((functionSpaceVertexEquiv (nerve Bᵒᵖ) C).symm
      (((ihom (nerve Bᵒᵖ)).obj C).map v.op
        (((pre (basisInclusion B)).app C).app (op n) x.1)))
    rw [pre_map_apply (basisInclusion B) v x.1, Equiv.symm_apply_apply]
    exact isBasisSheaf_of_isSheaf hinf hv)

@[reassoc]
theorem sheafBasisRestriction_ι {B : Set (Opens X)}
    (hinf : ∀ V ∈ B, ∀ W ∈ B, V ⊓ W ∈ B) (C : SSet.{u}) [C.Quasicategory] :
    sheafBasisRestriction hinf C ≫ (basisSheaves B C).ι =
      (sheavesOfSpace X C).ι ≫ (pre (basisInclusion B)).app C :=
  rfl

/-- **Trivial Kan fibration from `Shv(X; C)` to `basisSheaves B C`.** For any basis `B` of `X`
closed under binary intersections and any quasicategory `C` admitting limits over
`{V ∈ B | V ≤ U}ᵒᵖ` for every open `U`, restriction `Shv(X; C) ⟶ basisSheaves B C` is a trivial
Kan fibration. -/
theorem trivialKanFibrations_sheafBasisRestriction {B : Set (Opens X)}
    (hB : Opens.IsBasis B) (hinf : ∀ V ∈ B, ∀ W ∈ B, V ⊓ W ∈ B)
    (C : SSet.{u}) [C.Quasicategory]
    (hLim : ∀ (U : Opens X) (d : nerve (posetSubBelow (· ∈ B) U)ᵒᵖ ⟶ C),
      ∃ q : simplicialLeftCone _ ⟶ C, simplicialLeftConeDiagram.app _ ≫ q = d ∧ IsLimitDiagram q) :
    trivialKanFibrations (sheafBasisRestriction hinf C) := by
  let N := nerve (Opens X)ᵒᵖ
  let P := posetObjProp (fun V : Opens X ↦ V ∈ B)
  let ePos := posetFullIso (fun V : Opens X ↦ V ∈ B)
  -- Identify `Fun(fullSubcategory N P, C)` with `Fun(nerve Bᵒᵖ, C)` via `ePos`.
  let eFun : (ihom (fullSubcategory N P : SSet.{u})).obj C ≅ (ihom (nerve Bᵒᵖ)).obj C :=
    { hom := (pre ePos.hom).app C
      inv := (pre ePos.inv).app C
      hom_inv_id := by
        change ((pre ePos.hom).app C) ≫ ((pre ePos.inv).app C) = 𝟙 _
        rw [← NatTrans.comp_app, ← pre_map, ePos.inv_hom_id, pre_id, NatTrans.id_app]
      inv_hom_id := by
        change ((pre ePos.inv).app C) ≫ ((pre ePos.hom).app C) = 𝟙 _
        rw [← NatTrans.comp_app, ← pre_map, ePos.hom_inv_id, pre_id, NatTrans.id_app] }
  -- Every diagram on `B` has outgoing comma limits at all opens of `X`.
  have hAllComma : commaLimitDiagrams N P C = ⊤ := by
    ext d x
    simp only [Subfunctor.top_obj, Set.mem_univ, iff_true]
    rw [mem_fullSubcategory_obj]
    intro v
    change HasRelativeCommaLimits P
      ((functionSpaceVertexEquiv (fullSubcategory N P : SSet.{u}) C).symm
        (((ihom (fullSubcategory N P : SSet.{u})).obj C).map v.op x))
      (terminal.from C) (terminal.from N)
    intro y
    obtain ⟨U, rfl⟩ := nerveVertex_surjective y
    let e := posetRightCommaIso (fun V : Opens X ↦ V ∈ B) U.unop
    let F₀ := (functionSpaceVertexEquiv (fullSubcategory N P : SSet.{u}) C).symm
      (((ihom (fullSubcategory N P : SSet.{u})).obj C).map v.op x)
    let diag := coLinkProjection (fullSubcategory N P).ι
      (SSet.yonedaEquiv.symm (posetOpVertex U.unop)) ≫ F₀
    obtain ⟨q, hq, hql⟩ := hLim U.unop (e.hom ≫ diag)
    refine ⟨simplicialLeftConeFunctor.map e.inv ≫ q, ?_, terminal.hom_ext _ _, ?_⟩
    · change simplicialLeftConeDiagram.app _ ≫ simplicialLeftConeFunctor.map e.inv ≫ q = diag
      refine (simplicialLeftConeDiagram.naturality_assoc e.inv q).symm.trans ?_
      exact (congrArg (e.inv ≫ ·) hq).trans (Iso.inv_hom_id_assoc _ _)
    · exact (isRelativeLimitDiagram_terminal_iff _).2
        ((isLimitDiagram_restrict_iff_of_op_cofinal (isCofinal_of_isIso (SSet.opFunctor.mapIso e).inv) q).1 hql)
  -- The restriction `r₀ : pointwiseRightExtensions N P C ⟶ (ihom (nerve Bᵒᵖ)).obj C`
  -- is a trivial Kan fibration.
  let r₀ : (pointwiseRightExtensions N P C : SSet.{u}) ⟶ (ihom (nerve Bᵒᵖ)).obj C :=
    pointwiseRightRestriction N P C ≫ (commaLimitDiagrams N P C).ι ≫ eFun.hom
  have hr₀_eq : r₀ = (pointwiseRightExtensions N P C).ι ≫ (pre (basisInclusion B)).app C := by
    dsimp only [r₀, eFun]
    rw [pointwiseRightRestriction_ι_assoc]
    change (pointwiseRightExtensions N P C).ι ≫
        (((pre (fullSubcategory N P).ι).app C) ≫ ((pre ePos.hom).app C)) = _
    rw [← NatTrans.comp_app, ← pre_map, posetFullIso_hom_ι]
  have hr₀_triv : trivialKanFibrations r₀ := by
    have hι : IsIso (commaLimitDiagrams N P C).ι := by
      have : (commaLimitDiagrams N P C).ι =
          (Subcomplex.eqToIso hAllComma).hom ≫ (Subcomplex.topIso _).hom := by
        ext n x; rfl
      rw [this]
      infer_instance
    have : IsIso eFun.hom := ⟨⟨eFun.inv, eFun.hom_inv_id, eFun.inv_hom_id⟩⟩
    exact trivialKanFibrations.comp_mem _ _ (trivialKanFibrations_pointwiseRightRestriction N P C)
      (trivialKanFibrations.comp_mem _ _ (MorphismProperty.of_isIso _ _)
        (MorphismProperty.of_isIso _ _))
  -- Pull back `r₀` along `basisSheaves B C`.
  let preShv := (basisSheaves B C).preimage r₀
  have hPb : IsPullback ((basisSheaves B C).fromPreimage r₀) preShv.ι
      (basisSheaves B C).ι r₀ :=
    (basisSheaves B C).isPullback_fromPreimage r₀
  have hFromPreTriv : trivialKanFibrations ((basisSheaves B C).fromPreimage r₀) :=
    trivialKanFibrations.of_isPullback hPb.flip hr₀_triv
  -- Identify `preShv` with `sheavesOfSpace X C`.
  have hShvSub : sheavesOfSpace X C ≤ pointwiseRightExtensions N P C := by
    intro d x hx
    rw [mem_fullSubcategory_obj] at hx ⊢
    intro v
    exact (hx v).isPointwiseRightKanExtension_basis hB hinf
  let toExt : (sheavesOfSpace X C : SSet.{u}) ⟶ (pointwiseRightExtensions N P C : SSet.{u}) :=
    Subcomplex.homOfLE hShvSub
  have hPreEq : Subcomplex.range toExt = preShv := by
    ext d x
    cases d with | op d =>
    constructor
    · rintro ⟨⟨y, hy⟩, rfl⟩
      change r₀.app (op d) ⟨y, hShvSub _ hy⟩ ∈ (basisSheaves B C).obj (op d)
      rw [hr₀_eq]
      change ((pre (basisInclusion B)).app C).app (op d) y ∈ (basisSheaves B C).obj (op d)
      rw [basisSheaves, mem_fullSubcategory_obj]
      intro v
      have hv := (mem_fullSubcategory_obj (sheafObjects X C) y).1 hy v
      change IsBasisSheaf B ((functionSpaceVertexEquiv (nerve Bᵒᵖ) C).symm
        (((ihom (nerve Bᵒᵖ)).obj C).map v.op
          (((pre (basisInclusion B)).app C).app (op d) y)))
      rw [pre_map_apply (basisInclusion B) v y, Equiv.symm_apply_apply]
      exact isBasisSheaf_of_isSheaf hinf hv
    · intro hx
      refine ⟨⟨x.1, ?_⟩, rfl⟩
      rw [mem_fullSubcategory_obj]
      intro v
      have hRKEv : IsPointwiseRightKanExtension P
          ((fullSubcategory N P).ι ≫ (functionSpaceVertexEquiv N C).symm
            (((ihom N).obj C).map v.op x.1))
          ((functionSpaceVertexEquiv N C).symm (((ihom N).obj C).map v.op x.1)) :=
        (mem_fullSubcategory_obj (pointwiseRightExtensionObjects N P C) x.1).1 x.2 v
      have hShv0 : IsBasisSheaf B
          (basisInclusion B ≫ (functionSpaceVertexEquiv N C).symm
            (((ihom N).obj C).map v.op x.1)) := by
        have hmem := (mem_fullSubcategory_obj (basisSheafObjects B C) (r₀.app (op d) x)).1 hx v
        have hr0x : r₀.app (op d) x = ((pre (basisInclusion B)).app C).app (op d) x.1 := by
          rw [hr₀_eq]; rfl
        rw [hr0x] at hmem
        change IsBasisSheaf B ((functionSpaceVertexEquiv (nerve Bᵒᵖ) C).symm
          (((ihom (nerve Bᵒᵖ)).obj C).map v.op
            (((pre (basisInclusion B)).app C).app (op d) x.1))) at hmem
        rw [pre_map_apply (basisInclusion B) v x.1, Equiv.symm_apply_apply] at hmem
        exact hmem
      exact (isSheaf_iff_rightKanExtension_and_isBasisSheaf hB hinf _).2 ⟨hRKEv, hShv0⟩
  let eShv : (sheavesOfSpace X C : SSet.{u}) ≅ (preShv : SSet.{u}) :=
    asIso (Subcomplex.toRange toExt) ≪≫ Subcomplex.eqToIso hPreEq
  have hFactor : sheafBasisRestriction hinf C =
      eShv.hom ≫ (basisSheaves B C).fromPreimage r₀ := by
    apply (cancel_mono (basisSheaves B C).ι).1
    rw [sheafBasisRestriction_ι, Category.assoc, Subcomplex.fromPreimage_ι]
    have h1 : eShv.hom ≫ preShv.ι = toExt := by
      dsimp only [eShv, Iso.trans_hom, asIso_hom]
      rw [Category.assoc]
      change Subcomplex.toRange toExt ≫ (Subcomplex.range toExt).ι = toExt
      exact Subcomplex.toRange_ι toExt
    rw [← Category.assoc, h1, hr₀_eq]
    rfl
  rw [hFactor]
  exact trivialKanFibrations.comp_mem _ _ (MorphismProperty.of_isIso _ _) hFromPreTriv

/-- Restriction `Shv(X; C) ⟶ basisSheaves B C` is a categorical equivalence. -/
theorem categoricalEquivalences_sheafBasisRestriction {B : Set (Opens X)}
    (hB : Opens.IsBasis B) (hinf : ∀ V ∈ B, ∀ W ∈ B, V ⊓ W ∈ B)
    (C : SSet.{u}) [C.Quasicategory]
    (hLim : ∀ (U : Opens X) (d : nerve (posetSubBelow (· ∈ B) U)ᵒᵖ ⟶ C),
      ∃ q : simplicialLeftCone _ ⟶ C, simplicialLeftConeDiagram.app _ ≫ q = d ∧ IsLimitDiagram q) :
    SSet.categoricalEquivalences (sheafBasisRestriction hinf C) := by
  have hTriv := trivialKanFibrations_sheafBasisRestriction hB hinf C hLim
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hTriv
  exact SSet.categoricalEquivalence_of_rlp_monomorphisms hTriv

/-- A chosen section `basisSheaves B C ⟶ Shv(X; C)` of `sheafBasisRestriction`, extending basis
sheaves by pointwise right Kan extension. -/
def basisSheafExtension {B : Set (Opens X)}
    (hB : Opens.IsBasis B) (hinf : ∀ V ∈ B, ∀ W ∈ B, V ⊓ W ∈ B)
    (C : SSet.{u}) [C.Quasicategory]
    (hLim : ∀ (U : Opens X) (d : nerve (posetSubBelow (· ∈ B) U)ᵒᵖ ⟶ C),
      ∃ q : simplicialLeftCone _ ⟶ C, simplicialLeftConeDiagram.app _ ≫ q = d ∧ IsLimitDiagram q) :
    (basisSheaves B C : SSet.{u}) ⟶ (sheavesOfSpace X C : SSet.{u}) :=
  (exists_section_of_trivialKanFibrations
    (trivialKanFibrations_sheafBasisRestriction hB hinf C hLim)).choose

@[reassoc (attr := simp)]
theorem basisSheafExtension_comp_restriction {B : Set (Opens X)}
    (hB : Opens.IsBasis B) (hinf : ∀ V ∈ B, ∀ W ∈ B, V ⊓ W ∈ B)
    (C : SSet.{u}) [C.Quasicategory]
    (hLim : ∀ (U : Opens X) (d : nerve (posetSubBelow (· ∈ B) U)ᵒᵖ ⟶ C),
      ∃ q : simplicialLeftCone _ ⟶ C, simplicialLeftConeDiagram.app _ ≫ q = d ∧ IsLimitDiagram q) :
    basisSheafExtension hB hinf C hLim ≫ sheafBasisRestriction hinf C = 𝟙 _ :=
  (exists_section_of_trivialKanFibrations
    (trivialKanFibrations_sheafBasisRestriction hB hinf C hLim)).choose_spec

/-- The section `basisSheafExtension : basisSheaves B C ⟶ Shv(X; C)` is a categorical
equivalence. -/
theorem categoricalEquivalences_basisSheafExtension {B : Set (Opens X)}
    (hB : Opens.IsBasis B) (hinf : ∀ V ∈ B, ∀ W ∈ B, V ⊓ W ∈ B)
    (C : SSet.{u}) [C.Quasicategory]
    (hLim : ∀ (U : Opens X) (d : nerve (posetSubBelow (· ∈ B) U)ᵒᵖ ⟶ C),
      ∃ q : simplicialLeftCone _ ⟶ C, simplicialLeftConeDiagram.app _ ≫ q = d ∧ IsLimitDiagram q) :
    SSet.categoricalEquivalences (basisSheafExtension hB hinf C hLim) := by
  have hRes := categoricalEquivalences_sheafBasisRestriction hB hinf C hLim
  have hComp : SSet.categoricalEquivalences
      (basisSheafExtension hB hinf C hLim ≫ sheafBasisRestriction hinf C) := by
    rw [basisSheafExtension_comp_restriction]
    exact SSet.categoricalEquivalences.id_mem _
  exact SSet.categoricalEquivalences.of_postcomp _ _ hRes hComp

end BasisSheaves

/-! ### Section 2: Specialization to the open `Fσ` basis of a paracompact Hausdorff space -/

section ParacompactBasis

variable (X : TopCat.{u}) [T2Space X] [ParacompactSpace X]

omit [T2Space X] [ParacompactSpace X] in
/-- The open `Fσ` basis on `ULift X` is closed under binary intersections. -/
theorem inf_mem_liftedParacompactOpens {V W : Opens (ULift.{u + 1} X)}
    (hV : V ∈ liftedParacompactOpens X) (hW : W ∈ liftedParacompactOpens X) :
    V ⊓ W ∈ liftedParacompactOpens X := by
  change ((Homeomorph.ulift.{u + 1, u}.opensCongr (V ⊓ W) : Opens X) : Set X) ∈
    paracompactOpenBasis X
  have hEq : ((Homeomorph.ulift.{u + 1, u}.opensCongr (V ⊓ W) : Opens X) : Set X) =
      ((Homeomorph.ulift.{u + 1, u}.opensCongr V : Opens X) : Set X) ∩
        ((Homeomorph.ulift.{u + 1, u}.opensCongr W : Opens X) : Set X) := rfl
  rw [hEq]
  have hS := biInter_finset_mem_paracompactOpenBasis
    (s := ({true, false} : Finset Bool))
    (U := fun b : Bool ↦ if b = true then ((Homeomorph.ulift.{u + 1, u}.opensCongr V : Opens X) : Set X)
      else ((Homeomorph.ulift.{u + 1, u}.opensCongr W : Opens X) : Set X))
    (fun b _ ↦ by cases b <;> simpa using ‹_›)
  convert hS using 1
  ext x
  simp [and_comm]

omit [T2Space X] [ParacompactSpace X] in
private theorem liftedParacompactOpens_hasLimits (U : Opens (ULift.{u + 1} X))
    (d : nerve (posetSubBelow (· ∈ liftedParacompactOpens X) U)ᵒᵖ ⟶ spaces.{u}) :
    ∃ q : simplicialLeftCone _ ⟶ spaces.{u},
      simplicialLeftConeDiagram.app _ ≫ q = d ∧ IsLimitDiagram q := by
  have : Small.{u} (posetSubBelow (· ∈ liftedParacompactOpens X) U) :=
    small_of_injective (f := fun w ↦ w.1) fun _ _ h ↦ Subtype.ext h
  let := small_nerve_op (P := posetSubBelow (· ∈ liftedParacompactOpens X) U)
  obtain ⟨q, hq, -, hl⟩ := exists_limitDiagram_spaces d
  exact ⟨q, hq, hl⟩

/-- The `∞`-category of sheaves of spaces on the open `Fσ` basis of a paracompact Hausdorff space
`X`, formed on `ULift X`. -/
abbrev paracompactBasisSheaves :=
  basisSheaves (liftedParacompactOpens X) spaces.{u}

/-- Restriction from `Shv(ULift X; spaces)` to sheaves on the open `Fσ` basis. -/
abbrev paracompactSheafBasisRestriction :
    (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) ⟶
      (paracompactBasisSheaves X : SSet.{u + 1}) :=
  sheafBasisRestriction (fun _ hV _ hW ↦ inf_mem_liftedParacompactOpens X hV hW) spaces.{u}

/-- Restriction from `Shv(ULift X; spaces)` to sheaves on the open `Fσ` basis is a trivial Kan
fibration. -/
theorem trivialKanFibrations_paracompactSheafBasisRestriction :
    trivialKanFibrations (paracompactSheafBasisRestriction X) :=
  trivialKanFibrations_sheafBasisRestriction (isBasis_liftedParacompactOpens X)
    (fun _ hV _ hW ↦ inf_mem_liftedParacompactOpens X hV hW) spaces.{u}
    (liftedParacompactOpens_hasLimits X)

/-- Restriction from `Shv(ULift X; spaces)` to sheaves on the open `Fσ` basis is a categorical
equivalence. -/
theorem categoricalEquivalences_paracompactSheafBasisRestriction :
    SSet.categoricalEquivalences (paracompactSheafBasisRestriction X) :=
  categoricalEquivalences_sheafBasisRestriction (isBasis_liftedParacompactOpens X)
    (fun _ hV _ hW ↦ inf_mem_liftedParacompactOpens X hV hW) spaces.{u}
    (liftedParacompactOpens_hasLimits X)

/-- Right-Kan extension section from sheaves on the open `Fσ` basis to `Shv(ULift X; spaces)`. -/
def paracompactBasisSheafExtension :
    (paracompactBasisSheaves X : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) :=
  basisSheafExtension (isBasis_liftedParacompactOpens X)
    (fun _ hV _ hW ↦ inf_mem_liftedParacompactOpens X hV hW) spaces.{u}
    (liftedParacompactOpens_hasLimits X)

@[reassoc (attr := simp)]
theorem paracompactBasisSheafExtension_comp_restriction :
    paracompactBasisSheafExtension X ≫ paracompactSheafBasisRestriction X = 𝟙 _ :=
  basisSheafExtension_comp_restriction _ _ _ _

/-- The right-Kan extension section `paracompactBasisSheafExtension X` is a categorical
equivalence. -/
theorem categoricalEquivalences_paracompactBasisSheafExtension :
    SSet.categoricalEquivalences (paracompactBasisSheafExtension X) :=
  categoricalEquivalences_basisSheafExtension _ _ _ _

end ParacompactBasis

/-! ### Section 3: Invariance of `IsInfinityTopos` under categorical equivalence -/

section ToposInvariance

/-- A categorical equivalence between quasicategories is left exact (dual of HTT Prop 5.3.2.4(2)). -/
theorem isLeftExact_of_categoricalEquivalences {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {F : A ⟶ B} (hF : SSet.categoricalEquivalences F) : IsLeftExact F := by
  unfold IsLeftExact
  rw [isKappaLeftExact_iff_op]
  let : A.op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  have hOp : SSet.categoricalEquivalences (SSet.opFunctor.map F) :=
    (SSet.categoricalEquivalences_op_iff F).2 hF
  exact isKappaRightExact_of_categoricalEquivalence Cardinal.isRegular_aleph0 hOp

/-- `IsKappaContinuousOfSize` is invariant under natural equivalence (`AreHomotopic`). -/
theorem IsKappaContinuousOfSize.of_areHomotopic {C D : SSet.{v}} {F G : C ⟶ D}
    {κ : Cardinal.{u}} (hF : IsKappaContinuousOfSize F κ) (hFG : AreHomotopic F G) :
    IsKappaContinuousOfSize G κ where
  sourceQuasicategory := hF.sourceQuasicategory
  targetQuasicategory := hF.targetQuasicategory
  isRegular := hF.isRegular
  exists_colimit := hF.exists_colimit
  preserves_colimit hK c hc := by
    let := hF.targetQuasicategory
    exact (isColimitDiagram_iff_of_areHomotopic (hFG.comp_left c)).1 (hF.preserves_colimit hK c hc)

set_option linter.checkUnivs false in
/-- **Invariance of `∞`-topoi under categorical equivalence.** If `f : X ⟶ Y` is a categorical
equivalence of quasicategories and `Y` is an `∞`-topos (HTT Definition 6.1.0.4), then `X` is an
`∞`-topos. -/
theorem IsInfinityTopos.of_categoricalEquivalence {X Y : SSet.{max (u + 1) v}}
    [X.Quasicategory] [Y.Quasicategory] {f : X ⟶ Y}
    (hf : SimplicialMap.IsCategoricalEquivalence f) (hY : IsInfinityTopos.{u, v} Y) :
    IsInfinityTopos.{u, v} X := by
  obtain ⟨C, hC, L, R, hAdj, hFF, hLex, κ, hCont⟩ := hY
  have hf' : SSet.categoricalEquivalences f := hf.categoricalEquivalences
  obtain ⟨g, hfg0, hgf0⟩ := (SSet.categoricalEquivalences_iff_exists_inverse f).1 hf'
  have hfg : AreHomotopic (f ≫ g) (𝟙 X) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hfg0
  have hgf : AreHomotopic (g ≫ f) (𝟙 Y) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hgf0
  have hg' : SSet.categoricalEquivalences g :=
    (SSet.categoricalEquivalences_iff_exists_inverse g).2 ⟨f, hgf0, hfg0⟩
  have hAdj_gf : IsQuasicategoryLeftAdjoint g f :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id hgf hfg
  have hLex_g : IsLeftExact g := isLeftExact_of_categoricalEquivalences hg'
  refine ⟨C, hC, L ≫ g, f ≫ R,
    isQuasicategoryLeftAdjoint_comp _ _ _ _ hAdj hAdj_gf,
    ((SimplicialMap.isGeometricEquivalence_iff f).1 hf).1.comp hFF,
    hLex.comp hLex_g,
    κ, ?_⟩
  have hLR : AreHomotopic (L ≫ R) ((L ≫ g) ≫ (f ≫ R)) := by
    have h1 : AreHomotopic (𝟙 Y) (g ≫ f) := hgf.symm
    have h2 : AreHomotopic (L ≫ 𝟙 Y) (L ≫ (g ≫ f)) := h1.comp_left L
    rw [Category.comp_id] at h2
    have h3 : AreHomotopic (L ≫ R) ((L ≫ (g ≫ f)) ≫ R) := h2.comp_right R
    simpa only [Category.assoc] using h3
  exact hCont.of_areHomotopic hLR

end ToposInvariance

end

end HigherToposTheory
