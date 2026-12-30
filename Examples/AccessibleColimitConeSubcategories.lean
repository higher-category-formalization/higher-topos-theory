module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter4.Cofinality
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter5.AccessibleColimitConeSubcategories
import HigherToposTheory.Chapter6.LiteralAccessibility

/-!
# Moving example for HTT Example 5.4.7.9 (colimit-cocone inclusion)

We instantiate the colimit-cocone clause of HTT Example 5.4.7.9 on the accessible ∞-category
`C = spaces.{0}` (whose opposite is not accessible) and the small shape `K = Δ[1]` (as well as
the disconnected shape `∂Δ[1]`), directly on the original full subcategory inclusion
`ι : fullSubcategory Fun(K▹, spaces.{0}) (colimitConeObjects K spaces.{0}) ↪ Fun(K▹, spaces.{0})`.

Concretely, over the nonconstant diagram `movingBase : Δ[1] ⟶ spaces.{0}` picking out the unique
map `∅ ⟶ *`:
1. `movingBase(0) = ∅` and `movingBase(1) = *` are not equivalent in `spaces.{0}`.
2. `colimitCocone` (the cocone `∅ ⟶ * ⟶ *`) lies in `colimitConeObjects Δ[1] spaces.{0}`.
3. `nonColimitCocone` (the cocone `∅ ⟶ * ⟶ Bool` over the same base `movingBase`) does not lie in
   `colimitConeObjects Δ[1] spaces.{0}`, witnessing that the inclusion `ι` is genuinely proper.
4. `IsIndAccessibleSubcategory`, `IsAccessibleFullSubcategory`, and the common-rank witness apply
   directly to the original inclusion `ι`.
5. The literal right adjoint `R` to `ι` from `exists_fixedShapeColimitCompletion` carries
   `nonColimitCocone` to a colimit cocone over the same nonconstant diagram `movingBase`, with
   apex equivalent to `*` (rather than `Bool`).
-/

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.Examples.AccessibleColimitConeSubcategories

noncomputable section

private abbrev K : SSet.{1} := Δ[1]
private abbrev J : SSet.{1} := simplicialJoin K (Δ[0] : SSet.{1})
private abbrev C : SSet.{1} := spaces.{0}
private abbrev X : SSet.{1} := (ihom J).obj C
private abbrev Y : SSet.{1} := (ihom K).obj C
private abbrev P : ObjectProperty X.HomotopyCategory := colimitConeObjects K C
private abbrev D' : SSet.{1} := (fullSubcategory X P : SSet.{1})
private abbrev ι : D' ⟶ X := (fullSubcategory X P).ι
private abbrev r : X ⟶ Y := (pre (simplicialJoinInl K (Δ[0] : SSet.{1}))).app C

private local instance : FunctorToTypes.Small.{0} (Δ[1] : SSet.{1}) := fun d ↦
  @Countable.toSmall _ (inferInstance : Finite ((Δ[1] : SSet.{1}).obj d)).to_countable

private local instance : X.Quasicategory := functorSimplicialSet_quasicategory J C
private local instance : Y.Quasicategory := functorSimplicialSet_quasicategory K C
private local instance : D'.Quasicategory := fullSubcategory_quasicategory P

private def emptyToUnit : (PEmpty.{1} : Type 0) ⟶ (PUnit.{1} : Type 0) :=
  TypeCat.ofHom PEmpty.elim

private def unitToBool : (PUnit.{1} : Type 0) ⟶ (Bool : Type 0) :=
  TypeCat.ofHom fun _ ↦ false

/-- A nonconstant diagram `Δ[1] ⟶ spaces.{0}` picking out `∅ ⟶ *`. -/
private def movingBase : K ⟶ C :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ emptyToUnit) ≫ discreteSpaces.{0}

/-- A cocone over `movingBase` with apex `Z` determined by `g : * ⟶ Z`. -/
private def coconeOf {Z : Type 0} (g : (PUnit.{1} : Type 0) ⟶ Z) : J ⟶ C :=
  (simplicialJoinStdIso 1 0).hom ≫
    SSet.yonedaEquiv.symm (ComposableArrows.mk₂ emptyToUnit g) ≫ discreteSpaces.{0}

/-- The colimiting cocone `∅ ⟶ * ⟶ *` over `movingBase`. -/
private def colimitCocone : J ⟶ C := coconeOf (𝟙 (PUnit.{1} : Type 0))

/-- A non-colimiting cocone `∅ ⟶ * ⟶ Bool` over the same base `movingBase`. -/
private def nonColimitCocone : J ⟶ C := coconeOf unitToBool

private theorem discreteSpaces_obj_zero (A : Type 0) :
    discreteSpaces.{0}.app (op ⦋0⦌) (nerveEquiv.symm A) = spaces.ofKan (discreteKan A) := by
  apply spaces.vertexEquiv.injective
  exact (spaces.vertexEquiv_ofKan _).symm

private theorem inl_one_zero_eq_δ2 :
    AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ = SimplexCategory.δ (2 : Fin 3) := by
  ext i
  fin_cases i <;> rfl

private theorem inr_one_zero_eq_const2 :
    AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌ = SimplexCategory.const ⦋0⦌ ⦋2⦌ 2 := by
  ext i
  fin_cases i
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem coconeOf_base {Z : Type 0} (g : (PUnit.{1} : Type 0) ⟶ Z) :
    simplicialJoinInl K (Δ[0] : SSet.{1}) ≫ coconeOf g = movingBase := by
  unfold coconeOf movingBase
  rw [← Category.assoc, ← Category.assoc, simplicialJoinStdIso_inl, inl_one_zero_eq_δ2]
  congr 1
  apply SSet.yonedaEquiv.injective
  change SSet.yonedaEquiv
      (stdSimplex.δ (2 : Fin 3) ≫
        (SSet.yonedaEquiv (X := nerve (Type 0))).symm (ComposableArrows.mk₂ emptyToUnit g)) =
    SSet.yonedaEquiv
      ((SSet.yonedaEquiv (X := nerve (Type 0))).symm (ComposableArrows.mk₁ emptyToUnit))
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ComposableArrows.ext₁ rfl rfl rfl

set_option backward.isDefEq.respectTransparency false in
private theorem coconeOf_apex {Z : Type 0} (g : (PUnit.{1} : Type 0) ⟶ Z) :
    (coconeOf g).app (op ⦋0⦌) (simplicialRightConeVertex K) = spaces.ofKan (discreteKan Z) := by
  unfold simplicialRightConeVertex
  change (coconeOf g).app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{1}))) = _
  rw [← SSet.yonedaEquiv_comp]
  unfold coconeOf
  rw [← Category.assoc, ← Category.assoc, simplicialJoinStdIso_inr, inr_one_zero_eq_const2,
    SSet.yonedaEquiv_comp]
  have hnerve : SSet.yonedaEquiv
      (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) ≫
        (SSet.yonedaEquiv (X := nerve (Type 0))).symm (ComposableArrows.mk₂ emptyToUnit g)) =
      (nerveEquiv.symm Z : (nerve (Type 0)) _⦋0⦌) :=
    ComposableArrows.ext₀ rfl
  rw [hnerve]
  exact discreteSpaces_obj_zero Z

set_option backward.isDefEq.respectTransparency false in
private theorem movingBase_endpoints :
    movingBase.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = spaces.ofKan (discreteKan PEmpty) ∧
    movingBase.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = spaces.ofKan (discreteKan PUnit) := by
  constructor
  · have h₀ : stdSimplex.obj₀Equiv.symm (0 : Fin 2) =
        SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) := by
      apply stdSimplex.objEquiv.injective
      ext i; fin_cases i; rfl
    rw [h₀, ← SSet.yonedaEquiv_comp, movingBase, ← Category.assoc, SSet.yonedaEquiv_comp]
    have hnerve : SSet.yonedaEquiv
        (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫
          (SSet.yonedaEquiv (X := nerve (Type 0))).symm (ComposableArrows.mk₁ emptyToUnit)) =
        (nerveEquiv.symm PEmpty : (nerve (Type 0)) _⦋0⦌) :=
      ComposableArrows.ext₀ rfl
    rw [hnerve]
    exact discreteSpaces_obj_zero PEmpty
  · have h₁ : stdSimplex.obj₀Equiv.symm (1 : Fin 2) =
        SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) := by
      apply stdSimplex.objEquiv.injective
      ext i; fin_cases i; rfl
    rw [h₁, ← SSet.yonedaEquiv_comp, movingBase, ← Category.assoc, SSet.yonedaEquiv_comp]
    have hnerve : SSet.yonedaEquiv
        (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫
          (SSet.yonedaEquiv (X := nerve (Type 0))).symm (ComposableArrows.mk₁ emptyToUnit)) =
        (nerveEquiv.symm PUnit : (nerve (Type 0)) _⦋0⦌) :=
      ComposableArrows.ext₀ rfl
    rw [hnerve]
    exact discreteSpaces_obj_zero PUnit

private theorem not_iso_discreteKan {A B : Type 0} (h : IsEmpty (A ≃ B)) :
    IsEmpty (HomotopyCategory.mk (spaces.ofKan (discreteKan A)) ≅
      HomotopyCategory.mk (spaces.ofKan (discreteKan B))) := by
  refine ⟨fun e ↦ ?_⟩
  have eπ : π₀ (discreteKan A).obj ≃ π₀ (discreteKan B).obj := by
    have e' := (spacesπ₀.mapIso e).toEquiv
    rwa [spacesπ₀_obj, spacesπ₀_obj, spaces.vertexEquiv_ofKan, spaces.vertexEquiv_ofKan] at e'
  exact h.false ((π₀DiscreteKanEquiv A).symm.trans (eπ.trans (π₀DiscreteKanEquiv B)))

/-- `movingBase` is genuinely nonconstant: its two endpoints `∅` and `*` are not equivalent. -/
private theorem movingBase_nonconstant :
    IsEmpty (HomotopyCategory.mk (movingBase.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ≅
      HomotopyCategory.mk (movingBase.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) := by
  rw [movingBase_endpoints.1, movingBase_endpoints.2]
  exact not_iso_discreteKan ⟨fun e ↦ (e.symm PUnit.unit).elim⟩

set_option backward.isDefEq.respectTransparency false in
private theorem colimitCocone_isColimit : IsColimitDiagram colimitCocone := by
  apply (isCofinal_terminalEndpoint.isColimitDiagram_reindex_iff colimitCocone).1
  have hconst : simplicialRightConeFunctor.map (stdSimplex.δ (0 : Fin 2)) ≫ colimitCocone =
      SSet.const (spaces.ofKan (discreteKan PUnit)) := by
    unfold colimitCocone coconeOf
    rw [← Category.assoc, ← Category.assoc]
    have hnat := simplicialJoinStdIso_naturality.{1}
      (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
    rw [CategoryTheory.Functor.map_id] at hnat
    have hmap : simplicialRightConeFunctor.map (stdSimplex.δ (0 : Fin 2)) ≫
        (simplicialJoinStdIso 1 0).hom =
        (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (0 : Fin 3) := by
      have heq : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌) =
          SimplexCategory.δ (0 : Fin 3) := by
        ext i
        fin_cases i
        · exact congrArg Fin.val (joinPointMap_castSucc (SimplexCategory.δ (0 : Fin 2)) 0)
        · exact congrArg Fin.val (joinPointMap_last (SimplexCategory.δ (0 : Fin 2)))
      rw [heq] at hnat
      exact hnat
    rw [hmap, Category.assoc, Category.assoc]
    have hface : stdSimplex.δ (0 : Fin 3) ≫
        (SSet.yonedaEquiv (X := nerve (Type 0))).symm (ComposableArrows.mk₂ emptyToUnit (𝟙 PUnit)) =
        SSet.const (nerveEquiv.symm PUnit : (nerve (Type 0)) _⦋0⦌) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact ComposableArrows.ext₁ rfl rfl (by ext x; rfl)
    rw [← Category.assoc (stdSimplex.δ (0 : Fin 3)), hface, SSet.const_comp,
      discreteSpaces_obj_zero, SSet.comp_const]
  rw [hconst]
  exact isColimitDiagram_const_of_isWeaklyContractible
    (isWeaklyContractible_stdSimplex ⦋0⦌) (spaces.ofKan (discreteKan PUnit))

set_option backward.isDefEq.respectTransparency false in
private theorem apex_iso_of_isColimitDiagram {c : J ⟶ C}
    (hcBase : simplicialJoinInl K (Δ[0] : SSet.{1}) ≫ c = movingBase)
    (hcColim : IsColimitDiagram c) :
    Nonempty (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
      HomotopyCategory.mk (spaces.ofKan (discreteKan PUnit))) := by
  let : (simplicialUndercategory movingBase).Quasicategory :=
    quasicategory_simplicialUndercategory movingBase
  let v₁ : (simplicialUndercategory movingBase) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv movingBase).symm ⟨colimitCocone, coconeOf_base _⟩
  let v₂ : (simplicialUndercategory movingBase) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv movingBase).symm ⟨c, hcBase⟩
  have hv₁ : IsInfinityColimit movingBase v₁ :=
    (isInfinityColimit_iff_isColimitDiagram movingBase v₁).2
      (by simpa only [v₁, Equiv.apply_symm_apply] using colimitCocone_isColimit)
  have hv₂ : IsInfinityColimit movingBase v₂ :=
    (isInfinityColimit_iff_isColimitDiagram movingBase v₂).2
      (by simpa only [v₂, Equiv.apply_symm_apply] using hcColim)
  obtain ⟨hInit₁⟩ := ((isInfinityColimit_iff_isHInitial movingBase v₁).1 hv₁).isInitial_homotopyCategory
  obtain ⟨hInit₂⟩ := ((isInfinityColimit_iff_isHInitial movingBase v₂).1 hv₂).isInitial_homotopyCategory
  let e : HomotopyCategory.mk v₂ ≅ HomotopyCategory.mk v₁ := hInit₂.uniqueUpToIso hInit₁
  let eApex := (mapHomotopyCategory (simplicialUndercategoryProjection movingBase)).mapIso e
  have hproj (d : J ⟶ C) (hd : simplicialJoinInl K (Δ[0] : SSet.{1}) ≫ d = movingBase) :
      (simplicialUndercategoryProjection movingBase).app (op ⦋0⦌)
        ((simplicialUndercategoryVertexEquiv movingBase).symm ⟨d, hd⟩) =
        d.app (op ⦋0⦌) (simplicialRightConeVertex K) := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, simplicialUndercategoryVertexEquiv_symm_apply,
      Equiv.symm_apply_apply, simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    unfold simplicialRightConeVertex
    rw [← SSet.yonedaEquiv_symm_comp]
    change simplicialJoinInr K (Δ[0] : SSet.{1}) ≫ d =
      SSet.yonedaEquiv.symm (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{1}))) ≫ d
    rw [Equiv.symm_apply_apply]
  have h₂ : (mapHomotopyCategory (simplicialUndercategoryProjection movingBase)).obj
      (HomotopyCategory.mk v₂) =
      HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) :=
    congrArg HomotopyCategory.mk (hproj c hcBase)
  have h₁ : (mapHomotopyCategory (simplicialUndercategoryProjection movingBase)).obj
      (HomotopyCategory.mk v₁) =
      HomotopyCategory.mk (spaces.ofKan (discreteKan PUnit)) :=
    congrArg HomotopyCategory.mk ((hproj colimitCocone (coconeOf_base _)).trans (coconeOf_apex _))
  exact ⟨eqToIso h₂.symm ≪≫ eApex ≪≫ eqToIso h₁⟩

private theorem nonColimitCocone_not_colimit : ¬ IsColimitDiagram nonColimitCocone := by
  intro h
  obtain ⟨e⟩ := apex_iso_of_isColimitDiagram (coconeOf_base unitToBool) h
  rw [coconeOf_apex unitToBool] at e
  exact (not_iso_discreteKan ⟨fun f ↦
    Bool.noConfusion (f.injective (Subsingleton.elim (f false) (f true)))⟩).false e

private def coreflectedCocone (R : X ⟶ D') : J ⟶ C :=
  (functionSpaceVertexEquiv J C).symm
    ((R ≫ ι).app (op ⦋0⦌) (functionSpaceVertexEquiv J C nonColimitCocone))

/-- Main witness on the original colimit-cocone inclusion `ι : D' ↪ Fun(Δ[1]▹, spaces.{0})`:
1. `D'` is an accessible subcategory of `Fun(Δ[1]▹, spaces.{0})` (both `IsIndAccessibleSubcategory`
   and `IsAccessibleFullSubcategory`), with a common regular rank `τ` witnessing `τ`-accessibility
   of `Fun(Δ[1]▹, spaces.{0})` and `D'` and `τ`-continuity of `ι`.
2. Over the nonconstant diagram `movingBase` (`∅ ⟶ *`), `colimitCocone` lies in `D'` while
   `nonColimitCocone` does not.
3. The original inclusion `ι` admits a literal right adjoint `R` sending `nonColimitCocone` to a
   colimit cocone over the same nonconstant diagram `movingBase` whose apex is equivalent to `*`. -/
example :
    IsIndAccessibleSubcategory.{0} X P ∧
    IsAccessibleFullSubcategory.{0, 1} X P ∧
    (∃ τ : Cardinal.{0},
      IsIndKappaAccessible.{0} X τ ∧
      IsIndKappaAccessible.{0} D' τ ∧
      IsSmallKappaContinuous.{1, 0, 0} ι τ) ∧
    IsEmpty (HomotopyCategory.mk (movingBase.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ≅
      HomotopyCategory.mk (movingBase.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) ∧
    P (HomotopyCategory.mk (functionSpaceVertexEquiv J C colimitCocone)) ∧
    ¬ P (HomotopyCategory.mk (functionSpaceVertexEquiv J C nonColimitCocone)) ∧
    (∃ R : X ⟶ D',
      IsQuasicategoryLeftAdjoint ι R ∧
      simplicialJoinInl K (Δ[0] : SSet.{1}) ≫ coreflectedCocone R = movingBase ∧
      Nonempty (HomotopyCategory.mk
        ((coreflectedCocone R).app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
        HomotopyCategory.mk (spaces.ofKan (discreteKan PUnit)))) := by
  let : FunctorToTypes.Small.{0} (Δ[1] : SSet.{1}) := fun d ↦
    @Countable.toSmall _ (inferInstance : Finite ((Δ[1] : SSet.{1}).obj d)).to_countable
  have hColim : ∀ f : K ⟶ C, ∃ c : J ⟶ C,
      simplicialJoinInl K (Δ[0] : SSet.{1}) ≫ c = f ∧ IsColimitDiagram c :=
    fun f ↦ isIndAccessible_and_admitsSmallColimits_spaces.{0}.2 f
  refine ⟨isIndAccessible_spaces.{0}.isIndAccessibleSubcategory_colimitConeObjects_of_admitsSmallColimits
      (K := (Δ[1] : SSet.{1})) isIndAccessible_and_admitsSmallColimits_spaces.{0}.2,
    (isIndAccessible_iff.1 isIndAccessible_spaces.{0}).isAccessibleFullSubcategory_colimitConeObjects
      (K := (Δ[1] : SSet.{1})) hColim,
    isIndAccessible_spaces.{0}.exists_commonRank_colimitConeObjects (K := (Δ[1] : SSet.{1})) hColim,
    movingBase_nonconstant, ?_, ?_, ?_⟩
  · unfold P colimitConeObjects
    rw [show HomotopyCategory.objEquiv (HomotopyCategory.mk (functionSpaceVertexEquiv J C colimitCocone)) =
      functionSpaceVertexEquiv J C colimitCocone from Equiv.apply_symm_apply _ _,
      Equiv.symm_apply_apply]
    exact colimitCocone_isColimit
  · unfold P colimitConeObjects
    rw [show HomotopyCategory.objEquiv (HomotopyCategory.mk (functionSpaceVertexEquiv J C nonColimitCocone)) =
      functionSpaceVertexEquiv J C nonColimitCocone from Equiv.apply_symm_apply _ _,
      Equiv.symm_apply_apply]
    exact nonColimitCocone_not_colimit
  · obtain ⟨s, q, hq, hs, -, -, -, -, himage, hAdj⟩ :=
      exists_fixedShapeColimitCompletion (K := K) (C := C) hColim
    let start : X _⦋0⦌ := functionSpaceVertexEquiv J C nonColimitCocone
    let v : X _⦋0⦌ := s.app (op ⦋0⦌) (r.app (op ⦋0⦌) start)
    let result : J ⟶ C := (functionSpaceVertexEquiv J C).symm v
    have hResult : coreflectedCocone (r ≫ q) = result := by
      unfold coreflectedCocone
      rw [Category.assoc, hq]
      rfl
    have hv : r.app (op ⦋0⦌) v = r.app (op ⦋0⦌) start :=
      congrArg (fun f : Y ⟶ Y ↦ f.app (op ⦋0⦌) (r.app (op ⦋0⦌) start)) hs
    have hBaseRes : simplicialJoinInl K (Δ[0] : SSet.{1}) ≫ result = movingBase := by
      apply (functionSpaceVertexEquiv K C).injective
      rw [← functionSpaceVertexEquiv_pre (simplicialJoinInl K (Δ[0] : SSet.{1})) result]
      change r.app (op ⦋0⦌) (functionSpaceVertexEquiv J C result) =
        functionSpaceVertexEquiv K C movingBase
      rw [show functionSpaceVertexEquiv J C result = v from Equiv.apply_symm_apply _ _, hv]
      exact (functionSpaceVertexEquiv_pre (simplicialJoinInl K (Δ[0] : SSet.{1})) nonColimitCocone).trans
        (congrArg (functionSpaceVertexEquiv K C) (coconeOf_base unitToBool))
    have hP : P (HomotopyCategory.mk v) := by
      change colimitConeObjects K C (HomotopyCategory.mk v)
      rw [← himage]
      exact ⟨HomotopyCategory.mk (r.app (op ⦋0⦌) start), ⟨Iso.refl _⟩⟩
    have hColimRes : IsColimitDiagram result := by
      change IsColimitDiagram ((functionSpaceVertexEquiv J C).symm
        (HomotopyCategory.objEquiv (HomotopyCategory.mk v))) at hP
      rwa [show HomotopyCategory.objEquiv (HomotopyCategory.mk v) = v from
        Equiv.apply_symm_apply _ _] at hP
    refine ⟨r ≫ q, hAdj, ?_, ?_⟩
    · rwa [hResult]
    · rw [hResult]
      exact apex_iso_of_isColimitDiagram hBaseRes hColimRes

/-- Arbitrary small shapes also apply: binary coproduct cocones (`K = ∂Δ[1]`) in `spaces.{0}`
form an accessible subcategory of `Fun(∂Δ[1]▹, spaces.{0})`. -/
example :
    letI : FunctorToTypes.Small.{0} (∂Δ[1] : SSet.{1}) := fun d ↦
      @Countable.toSmall _ (inferInstance : Finite ((∂Δ[1] : SSet.{1}).obj d)).to_countable
    IsIndAccessibleSubcategory.{0}
      ((ihom (simplicialRightCone (∂Δ[1] : SSet.{1}))).obj spaces.{0})
      (colimitConeObjects (∂Δ[1] : SSet.{1}) spaces.{0}) := by
  let : FunctorToTypes.Small.{0} (∂Δ[1] : SSet.{1}) := fun d ↦
    @Countable.toSmall _ (inferInstance : Finite ((∂Δ[1] : SSet.{1}).obj d)).to_countable
  exact isIndAccessible_spaces.{0}.isIndAccessibleSubcategory_colimitConeObjects_of_admitsSmallColimits
    isIndAccessible_and_admitsSmallColimits_spaces.{0}.2

end

end HigherToposTheory.Examples.AccessibleColimitConeSubcategories
