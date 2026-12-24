module

public import HigherToposTheory.Chapter2.CartesianRightMappingSquare
public import HigherToposTheory.Chapter2.CoherentNerveEdge
public import HigherToposTheory.Chapter1.SimplicialNerveFibrations
import all HigherToposTheory.Chapter1.EnrichedOrdinalTail
import all HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter2.RightMappingQuillenEquivalence
import all HigherToposTheory.Chapter2.OrdinalStraightening
import LeanFormalizations.Quasicategories.RightMappingTranspose
import Mathlib.CategoryTheory.Adjunction.Limits
import LeanFormalizations.Quasicategories.KanPullbackCospans

/-!
# Cartesian edges in coherent nerves of simplicial categories

[HTT Proposition 2.4.1.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=137)
(April 9, 2017, printed pp. 119–120) compares Cartesian edges in the coherent
nerve with the homotopy Cartesian squares defined by enriched composition.
-/

public section

open CategoryTheory EnrichedCategory Limits Opposite SSet MonoidalCategory HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

local notation "N" => simplicialNerveFunctor
local notation "T" => cosimplicialThickening
local notation "J" => simplicialJoinBifunctor

/-! ### Ordered joins and their two endpoint faces -/

private abbrev join₀ (n : ℕ) := simplicialJoinStdIso.{u} n 0
private abbrev join₁ (n : ℕ) := simplicialJoinStdIso.{u} n 1

private abbrev inR₀ (n : ℕ) := AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌
private abbrev inR₁ (n : ℕ) := AugmentedSimplexCategory.inr' ⦋n⦌ ⦋1⦌
private abbrev inL₀ (n : ℕ) := AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌
private abbrev inL₁ (n : ℕ) := AugmentedSimplexCategory.inl' ⦋n⦌ ⦋1⦌

private theorem inL_val (A B : SimplexCategory) (i : Fin (A.len + 1)) :
    ((AugmentedSimplexCategory.inl' A B).toOrderHom i).val = i.val :=
  congrArg Fin.val (AugmentedSimplexCategory.inl'_eval A B i)

private theorem inR_val (A B : SimplexCategory) (i : Fin (B.len + 1)) :
    ((AugmentedSimplexCategory.inr' A B).toOrderHom i).val = A.len + 1 + i.val :=
  congrArg Fin.val (AugmentedSimplexCategory.inr'_eval A B i)

private theorem inR₀_last (n : ℕ) : (inR₀ n).toOrderHom (0 : Fin 1) = Fin.last (n + 1) := by
  apply Fin.ext
  rw [inR_val]
  rfl

private theorem inR₁_last (n : ℕ) : (inR₁ n).toOrderHom (1 : Fin 2) = Fin.last (n + 2) := by
  apply Fin.ext
  rw [inR_val]
  simp only [SimplexCategory.len_mk, Fin.val_one, Fin.val_last]

private theorem map_inR₀_obj (n : ℕ) :
    (cosimplicialThickening.{u}.map (inR₀ n)).obj (enrichedOrdinalLast 0) =
      enrichedOrdinalLast (n + 1) :=
  enrichedOrdinalMap_obj_last _ (inR₀_last n)

private theorem map_inR₁_obj_source (n : ℕ) :
    (cosimplicialThickening.{u}.map (inR₁ n)).obj coherentIntervalSource =
      enrichedOrdinalPenultimate (n + 1) := by
  apply congrArg SimplicialThickening.mk
  apply congrArg ULift.up
  apply Fin.ext
  rw [inR_val]
  change n + 1 + 0 = _
  simp [enrichedOrdinalTailFace, SimplexCategory.δ]

private theorem map_inR₁_obj_target (n : ℕ) :
    (cosimplicialThickening.{u}.map (inR₁ n)).obj coherentIntervalTarget =
      enrichedOrdinalLast (n + 2) :=
  enrichedOrdinalMap_obj_last _ (inR₁_last n)

private theorem inL₀_comp_tailFace (n : ℕ) :
    inL₀ n ≫ enrichedOrdinalTailFace (n + 1) = inL₁ n := by
  ext i : 3
  apply Fin.ext
  change ((Fin.last (n + 2)).succAbove ((inL₀ n).toOrderHom i)).val = ((inL₁ n).toOrderHom i).val
  rw [Fin.succAbove_last_apply, Fin.val_castSucc, inL_val, inL_val]

private theorem inR₀_comp_tailFace (n : ℕ) :
    inR₀ n ≫ enrichedOrdinalTailFace (n + 1) = SimplexCategory.δ 1 ≫ inR₁ n := by
  ext i : 3
  fin_cases i
  apply Fin.ext
  change ((Fin.last (n + 2)).succAbove ((inR₀ n).toOrderHom (0 : Fin 1))).val =
    ((inR₁ n).toOrderHom (0 : Fin 2)).val
  rw [Fin.succAbove_last_apply, Fin.val_castSucc, inR_val, inR_val]
  rfl

private theorem inL₁_comp_collapse (n : ℕ) :
    inL₁ n ≫ enrichedOrdinalTailCollapse (n + 1) = inL₀ n := by
  rw [← inL₀_comp_tailFace, Category.assoc, enrichedOrdinalTailFace_comp_collapse]
  exact Category.comp_id (inL₀ n)

private theorem inL_comp_tensor {A A' B B' : SimplexCategory} (a : A ⟶ A') (b : B ⟶ B') :
    AugmentedSimplexCategory.inl' A B ≫ AugmentedSimplexCategory.tensorHomOf a b =
      a ≫ AugmentedSimplexCategory.inl' A' B' :=
  congrArg WithInitial.down (AugmentedSimplexCategory.inl_comp_tensorHom
    (AugmentedSimplexCategory.inclusion.map a) (AugmentedSimplexCategory.inclusion.map b))

private theorem inR_comp_tensor {A A' B B' : SimplexCategory} (a : A ⟶ A') (b : B ⟶ B') :
    AugmentedSimplexCategory.inr' A B ≫ AugmentedSimplexCategory.tensorHomOf a b =
      b ≫ AugmentedSimplexCategory.inr' A' B' :=
  congrArg WithInitial.down (AugmentedSimplexCategory.inr_comp_tensorHom
    (AugmentedSimplexCategory.inclusion.map a) (AugmentedSimplexCategory.inclusion.map b))

private theorem firstFace_eq_tailFace (n : ℕ) :
    AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋n⦌) (SimplexCategory.δ (1 : Fin 2)) =
      enrichedOrdinalTailFace (n + 1) := by
  open AugmentedSimplexCategory in
  refine tensorObj_hom_ext (x := .of ⦋n⦌) (y := .of ⦋0⦌) (z := .of ⦋n + 2⦌) _ _ ?_ ?_
  · change inL₀ n ≫ _ = inL₀ n ≫ _
    rw [inL_comp_tensor, Category.id_comp]
    exact (inL₀_comp_tailFace n).symm
  · change inR₀ n ≫ _ = inR₀ n ≫ _
    rw [inR_comp_tensor]
    exact (inR₀_comp_tailFace n).symm

private theorem secondFace_comp_collapse (n : ℕ) :
    AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋n⦌) (SimplexCategory.δ (0 : Fin 2)) ≫
      enrichedOrdinalTailCollapse (n + 1) = 𝟙 _ := by
  open AugmentedSimplexCategory in
  refine tensorObj_hom_ext (x := .of ⦋n⦌) (y := .of ⦋0⦌) (z := .of ⦋n + 1⦌) _ _ ?_ ?_
  · change inL₀ n ≫ (_ ≫ _) = inL₀ n ≫ _
    rw [← Category.assoc, inL_comp_tensor, Category.id_comp, inL₁_comp_collapse]
    exact (Category.comp_id (inL₀ n)).symm
  · change inR₀ n ≫ (_ ≫ _) = inR₀ n ≫ _
    rw [← Category.assoc, inR_comp_tensor, Category.assoc]
    rw [show inR₀ n ≫ 𝟙 _ = inR₀ n from Category.comp_id _]
    ext i : 3
    fin_cases i
    change (enrichedOrdinalTailCollapse (n + 1)).toOrderHom ((inR₁ n).toOrderHom (1 : Fin 2)) =
      (inR₀ n).toOrderHom (0 : Fin 1)
    rw [inR₁_last, enrichedOrdinalTailCollapse_last, inR₀_last]

private theorem tensorHomOf_id_last {n m k : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) :
    (AugmentedSimplexCategory.tensorHomOf a (𝟙 ⦋k⦌)).toOrderHom (Fin.last (m + k + 1)) =
      Fin.last (n + k + 1) := by
  have h := congrArg WithInitial.down (AugmentedSimplexCategory.inr_comp_tensorHom
    (AugmentedSimplexCategory.inclusion.map a) (𝟙 (WithInitial.of ⦋k⦌)))
  change AugmentedSimplexCategory.inr' ⦋m⦌ ⦋k⦌ ≫
    AugmentedSimplexCategory.tensorHomOf a (𝟙 ⦋k⦌) =
      𝟙 _ ≫ AugmentedSimplexCategory.inr' ⦋n⦌ ⦋k⦌ at h
  rw [Category.id_comp] at h
  have hi (r : ℕ) :
      (AugmentedSimplexCategory.inr' ⦋r⦌ ⦋k⦌).toOrderHom (Fin.last k) = Fin.last (r + k + 1) := by
    apply Fin.ext
    rw [inR_val]
    simp only [SimplexCategory.len_mk, Fin.val_last]
    omega
  have e := congrArg (fun t ↦ SimplexCategory.Hom.toOrderHom t (Fin.last k)) h
  change (AugmentedSimplexCategory.tensorHomOf a (𝟙 ⦋k⦌)).toOrderHom
    ((AugmentedSimplexCategory.inr' ⦋m⦌ ⦋k⦌).toOrderHom (Fin.last k)) = _ at e
  rw [hi, hi] at e
  exact e

private theorem extendedTailMap_eq {n m : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) :
    enrichedOrdinalTailMap (enrichedOrdinalTailMap a) =
      AugmentedSimplexCategory.tensorHomOf a (𝟙 ⦋1⦌) := by
  open AugmentedSimplexCategory in
  refine tensorObj_hom_ext (x := .of ⦋m⦌) (y := .of ⦋1⦌) (z := .of ⦋n + 2⦌) _ _ ?_ ?_
  · change inL₁ m ≫ _ = inL₁ m ≫ _
    rw [inL_comp_tensor]
    ext i : 3
    have h₁ : (inL₁ m).toOrderHom i = i.castSucc.castSucc := Fin.ext (inL_val _ _ _)
    have h₂ : (inL₁ n).toOrderHom (a.toOrderHom i) = (a.toOrderHom i).castSucc.castSucc :=
      Fin.ext (inL_val _ _ _)
    change (enrichedOrdinalTailMap (enrichedOrdinalTailMap a)).toOrderHom ((inL₁ m).toOrderHom i) =
      (inL₁ n).toOrderHom (a.toOrderHom i)
    rw [h₁, h₂, enrichedOrdinalTailMap_castSucc, enrichedOrdinalTailMap_castSucc]
  · change inR₁ m ≫ _ = inR₁ m ≫ _
    rw [inR_comp_tensor, Category.id_comp]
    ext i : 3
    fin_cases i
    · have h₁ : (inR₁ m).toOrderHom (0 : Fin 2) = (Fin.last (m + 1)).castSucc :=
        Fin.ext (by rw [inR_val]; rfl)
      have h₂ : (inR₁ n).toOrderHom (0 : Fin 2) = (Fin.last (n + 1)).castSucc :=
        Fin.ext (by rw [inR_val]; rfl)
      change (enrichedOrdinalTailMap (enrichedOrdinalTailMap a)).toOrderHom
        ((inR₁ m).toOrderHom (0 : Fin 2)) = (inR₁ n).toOrderHom (0 : Fin 2)
      rw [h₁, h₂, enrichedOrdinalTailMap_castSucc, enrichedOrdinalTailMap_last]
    · change (enrichedOrdinalTailMap (enrichedOrdinalTailMap a)).toOrderHom
        ((inR₁ m).toOrderHom (1 : Fin 2)) = (inR₁ n).toOrderHom (1 : Fin 2)
      rw [inR₁_last, inR₁_last, enrichedOrdinalTailMap_last]

variable {C D : SmallSimplicialCategory.{u}}

private abbrev nerveVertex (b : C) : ((N).obj C) _⦋0⦌ :=
  (coherentNerveVertexEquiv C).symm b

/-- The edge of the actual nerve corresponding to a given enriched point. -/
def coherentNerveEdgeOfPoint {b c : C} (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :
    CoherentNerveEdge b c :=
  (coherentNerveEdgeEquiv b c).symm (SSet.unitHomEquiv _ u)

theorem coherentNerveEdgeOfPoint_eq {b c : C}
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :
    coherentNerveEdgeOfPoint u =
      (coherentNerveEdgeEquiv b c).symm (SSet.unitHomEquiv _ u) := by
  unfold coherentNerveEdgeOfPoint
  rfl

theorem coherentNerveEdgeOfPoint_map (F : C ⟶ D) {b c : C}
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :
    (coherentNerveEdgeOfPoint u).map F = coherentNerveEdgeOfPoint (u ≫ F.map b c) := by
  apply (coherentNerveEdgeEquiv (F.obj b) (F.obj c)).injective
  rw [coherentNerveEdgeEquiv_naturality]
  simp only [coherentNerveEdgeOfPoint, Equiv.apply_symm_apply]
  rfl

private theorem coherentNerveEdgeOfPoint_source {b c : C}
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :
    stdSimplex.δ (1 : Fin 2) ≫ (coherentNerveEdgeOfPoint u).val =
      SSet.const (nerveVertex b) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  exact (coherentNerveVertexEquiv C).injective (by
    rw [Equiv.apply_symm_apply]
    exact (coherentNerveEdgeOfPoint u).property.1)

private theorem coherentNerveEdgeOfPoint_target {b c : C}
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :
    stdSimplex.δ (0 : Fin 2) ≫ (coherentNerveEdgeOfPoint u).val =
      SSet.const (nerveVertex c) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  exact (coherentNerveVertexEquiv C).injective (by
    rw [Equiv.apply_symm_apply]
    exact (coherentNerveEdgeOfPoint u).property.2)

/-- The source of the nerve edge of an enriched arrow. -/
theorem stdSimplex_δ_one_coherentNerveEdgeOfPoint {b c : C}
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :
    stdSimplex.δ (1 : Fin 2) ≫ (coherentNerveEdgeOfPoint u).val =
      SSet.const ((coherentNerveVertexEquiv C).symm b) :=
  coherentNerveEdgeOfPoint_source u

/-- The target of the nerve edge of an enriched arrow. -/
theorem stdSimplex_δ_zero_coherentNerveEdgeOfPoint {b c : C}
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :
    stdSimplex.δ (0 : Fin 2) ≫ (coherentNerveEdgeOfPoint u).val =
      SSet.const ((coherentNerveVertexEquiv C).symm c) :=
  coherentNerveEdgeOfPoint_target u

/-! ### Extending a right mapping-space probe along the enriched arrow -/

private abbrev coneProbe {n : ℕ} (a b : C)
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace (nerveVertex a) (nerveVertex b)) :=
  HigherToposTheory.rightMappingSpaceHomEquiv _ (nerveVertex a) (nerveVertex b) f

private abbrev coneNerveSimplex {n : ℕ} (a b : C)
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace (nerveVertex a) (nerveVertex b)) :
    (Δ[n + 1] : SSet.{u}) ⟶ (N).obj C :=
  (join₀ n).inv ≫ (coneProbe a b f).val

private abbrev coneFunctor {n : ℕ} (a b : C)
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace (nerveVertex a) (nerveVertex b)) :
    (T).obj ⦋n + 1⦌ ⟶ C :=
  SSet.yonedaEquiv (coneNerveSimplex a b f)

private theorem nerveYoneda_pre {m n : SimplexCategory} (k : m ⟶ n)
    (f : stdSimplex.{u}.obj n ⟶ (N).obj C) :
    SSet.yonedaEquiv (stdSimplex.map k ≫ f) =
      (T).map k ≫ (SSet.yonedaEquiv f : (T).obj n ⟶ C) := by
  rw [← SSet.yonedaEquiv_naturality]
  rfl

private theorem coneNerveSimplex_right {n : ℕ} (a b : C)
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace (nerveVertex a) (nerveVertex b)) :
    stdSimplex.map (inR₀ n) ≫ coneNerveSimplex a b f = SSet.const (nerveVertex b) := by
  have h : stdSimplex.map (inR₀ n) ≫ (join₀ n).inv =
      simplicialJoinInr (Δ[n] : SSet.{u}) Δ[0] := by
    rw [← HigherToposTheory.simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change stdSimplex.map _ ≫ (join₀ n).inv ≫ (coneProbe a b f).val = _
  rw [← Category.assoc, h]
  exact (coneProbe a b f).property.2

set_option backward.isDefEq.respectTransparency false in
private theorem coneFunctor_last {n : ℕ} (a b : C)
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace (nerveVertex a) (nerveVertex b)) :
    (coneFunctor a b f).obj (enrichedOrdinalLast (n + 1)) = b := by
  have h := congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ (N).obj C ↦
    coherentNerveVertexEquiv C (SSet.yonedaEquiv g)) (coneNerveSimplex_right a b f)
  rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply, nerveYoneda_pre,
    coherentNerveVertexEquiv_eval] at h
  change (coneFunctor a b f).obj
    (((T).map (inR₀ n)).obj (enrichedOrdinalLast 0)) = b at h
  rwa [map_inR₀_obj] at h

private abbrev appendConeFunctor {n : ℕ} (a : C) {b c : C}
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c))
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace (nerveVertex a) (nerveVertex b)) :
    (T).obj ⦋n + 2⦌ ⟶ C :=
  appendEnrichedOrdinalArrow (coneFunctor a b f)
    (eqToHom (congrArg (ForgetEnrichment.of SSet.{u}) (coneFunctor_last a b f)) ≫
      ForgetEnrichment.homOf SSet.{u} u)

private abbrev appendConeNerveSimplex {n : ℕ} (a : C) {b c : C}
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c))
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace (nerveVertex a) (nerveVertex b)) :
    (Δ[n + 2] : SSet.{u}) ⟶ (N).obj C :=
  SSet.yonedaEquiv.symm (appendConeFunctor a u f)

set_option backward.isDefEq.respectTransparency false in
private theorem appendConeNerveSimplex_firstFace {n : ℕ} (a : C) {b c : C}
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c))
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace (nerveVertex a) (nerveVertex b)) :
    stdSimplex.map (enrichedOrdinalTailFace (n + 1)) ≫ appendConeNerveSimplex a u f =
      coneNerveSimplex a b f := by
  apply SSet.yonedaEquiv.injective
  rw [nerveYoneda_pre]
  simp only [appendConeNerveSimplex, Equiv.apply_symm_apply, appendEnrichedOrdinalArrow_face]

private theorem appendConeNerveSimplex_left {n : ℕ} (a : C) {b c : C}
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c))
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace (nerveVertex a) (nerveVertex b)) :
    stdSimplex.map (inL₁ n) ≫ appendConeNerveSimplex a u f = SSet.const (nerveVertex a) := by
  rw [← inL₀_comp_tailFace, Functor.map_comp, Category.assoc, appendConeNerveSimplex_firstFace]
  have h : stdSimplex.map (inL₀ n) ≫ (join₀ n).inv =
      simplicialJoinInl (Δ[n] : SSet.{u}) Δ[0] := by
    rw [← HigherToposTheory.simplicialJoinStdIso_inl, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change stdSimplex.map _ ≫ (join₀ n).inv ≫ (coneProbe a b f).val = _
  rw [← Category.assoc, h]
  exact (coneProbe a b f).property.1

private abbrev coneArrow {n : ℕ} (a : C) {b c : C}
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c))
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace (nerveVertex a) (nerveVertex b)) :
    ForgetEnrichment.of SSet.{u} ((coneFunctor a b f).obj (enrichedOrdinalLast (n + 1))) ⟶
      ForgetEnrichment.of SSet.{u} c :=
  eqToHom (congrArg (ForgetEnrichment.of SSet.{u}) (coneFunctor_last a b f)) ≫
    ForgetEnrichment.homOf SSet.{u} u

private theorem appendConeFunctor_penultimate {n : ℕ} (a : C) {b c : C}
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c))
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace (nerveVertex a) (nerveVertex b)) :
    (appendConeFunctor a u f).obj (enrichedOrdinalPenultimate (n + 1)) = b := by
  have hv := congrArg (fun G : (T).obj ⦋n + 1⦌ ⟶ C ↦ G.obj (enrichedOrdinalLast (n + 1)))
    (appendEnrichedOrdinalArrow_face (coneFunctor a b f) (coneArrow a u f))
  exact hv.trans (coneFunctor_last a b f)

private theorem pathVertex_map_inR₁ (n : ℕ) :
    coherentIntervalPathIso.{u}.hom ≫
      homMap ((T).map (inR₁ n)) (map_inR₁_obj_source n) (map_inR₁_obj_target n) =
    SimplicialThickening.pathVertex (enrichedOrdinalPenultimate_le_last (n + 1)) := by
  let i := enrichedOrdinalPenultimate.{u} (n + 1)
  let j := enrichedOrdinalLast.{u} (n + 2)
  have hi : i.as.down.val = n + 1 := by
    change ((Fin.last (n + 2)).succAbove (Fin.last (n + 1))).val = _
    rw [Fin.succAbove_last_apply]
    rfl
  have hj : j.as.down.val = n + 2 := rfl
  have : Subsingleton (SimplicialThickening.Path i.as j.as) :=
    SimplicialThickening.Path.subsingleton_of_forall_not_lt (fun k hk₀ hk₁ ↦ by
      change i.as.down.val < k.down.val at hk₀
      change k.down.val < j.as.down.val at hk₁
      omega)
  exact SimplicialThickening.hom_ext_of_subsingleton (i := i) (j := j) _ _

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem appendOrdinalTail_point {n : ℕ} (G : (T).obj ⦋n⦌ ⟶ C) {b c : C}
    (h : G.obj (enrichedOrdinalLast n) = b)
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c))
    (e : ForgetEnrichment.of SSet.{u} (G.obj (enrichedOrdinalLast n)) ⟶
      ForgetEnrichment.of SSet.{u} c)
    (he : e = eqToHom (congrArg (ForgetEnrichment.of SSet.{u}) h) ≫
      ForgetEnrichment.homOf SSet.{u} u)
    (ha : (appendEnrichedOrdinalArrow G e).obj (enrichedOrdinalPenultimate n) = b)
    (hb : (appendEnrichedOrdinalArrow G e).obj (enrichedOrdinalLast (n + 1)) = c) :
    SimplicialThickening.pathVertex (enrichedOrdinalPenultimate_le_last n) ≫
      homMap (appendEnrichedOrdinalArrow G e) ha hb = u := by
  subst b
  have hu : e = ForgetEnrichment.homOf SSet.{u} u := by simpa only [eqToHom_refl, Category.id_comp] using he
  clear he
  subst e
  exact appendEnrichedOrdinalArrow_last_edge G (ForgetEnrichment.homOf SSet.{u} u)

set_option backward.isDefEq.respectTransparency false in
private theorem appendConeNerveSimplex_right {n : ℕ} (a : C) {b c : C}
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c))
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace (nerveVertex a) (nerveVertex b)) :
    stdSimplex.map (inR₁ n) ≫ appendConeNerveSimplex a u f = (coherentNerveEdgeOfPoint u).val := by
  let k := stdSimplex.{u}.map (inR₁ n) ≫ appendConeNerveSimplex a u f
  let A := appendConeFunctor a u f
  have hA : SSet.yonedaEquiv k = (T).map (inR₁ n) ≫ A := by
    dsimp only [k]
    rw [nerveYoneda_pre]
    simp only [appendConeNerveSimplex, Equiv.apply_symm_apply, A]
  have ha := appendConeFunctor_penultimate a u f
  have hb := appendEnrichedOrdinalArrow_last (coneFunctor a b f) (coneArrow a u f)
  let edge : CoherentNerveEdge b c := ⟨k, by
    rw [coherentNerveEdge_source, coherentNerveEdge_target, hA]
    change A.obj (((T).map (inR₁ n)).obj coherentIntervalSource) = b ∧
      A.obj (((T).map (inR₁ n)).obj coherentIntervalTarget) = c
    rw [map_inR₁_obj_source, map_inR₁_obj_target]
    exact ⟨ha, hb⟩⟩
  change edge.val = _
  apply congrArg Subtype.val
  apply (coherentNerveEdgeEquiv b c).injective
  rw [coherentNerveEdgeEquiv_apply]
  change _ = coherentNerveEdgeEquiv b c ((coherentNerveEdgeEquiv b c).symm _)
  rw [Equiv.apply_symm_apply]
  apply congrArg (SSet.unitHomEquiv _)
  have hcomp := homMap_comp (F := (T).map (inR₁ n)) (G := A)
    (H := SSet.yonedaEquiv edge.val) hA.symm (map_inR₁_obj_source n) (map_inR₁_obj_target n)
    ha hb ((coherentNerveEdge_source edge.val).symm.trans edge.property.1)
    ((coherentNerveEdge_target edge.val).symm.trans edge.property.2)
  rw [← hcomp, ← Category.assoc, pathVertex_map_inR₁]
  exact appendOrdinalTail_point (coneFunctor a b f) (coneFunctor_last a b f) u
    (coneArrow a u f) rfl ha hb

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem coneNerveSimplex_pre {m n : ℕ} (a b : C) (k : ⦋m⦌ ⟶ ⦋n⦌)
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace (nerveVertex a) (nerveVertex b)) :
    coneNerveSimplex a b (stdSimplex.map k ≫ f) =
      stdSimplex.map (enrichedOrdinalTailMap k) ≫ coneNerveSimplex a b f := by
  have h := HigherToposTheory.simplicialJoinStdIso_naturality.{u} k (𝟙 ⦋0⦌)
  rw [CategoryTheory.Functor.map_id] at h
  have hn : (join₀ m).inv ≫ (J).map (stdSimplex.map k ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
      stdSimplex.map (enrichedOrdinalTailMap k) ≫ (join₀ n).inv := by
    apply (cancel_mono (join₀ n).hom).1
    rw [Category.assoc, h, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change (join₀ m).inv ≫ (coneProbe a b (stdSimplex.map k ≫ f)).val = _
  rw [HigherToposTheory.rightMappingSpaceHomEquiv_naturality, ← Category.assoc, hn]
  rfl

private theorem appendConeFunctor_pre {m n : ℕ} (a : C) {b c : C} (k : ⦋m⦌ ⟶ ⦋n⦌)
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c))
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace (nerveVertex a) (nerveVertex b)) :
    appendConeFunctor a u (stdSimplex.map k ≫ f) =
      (T).map (AugmentedSimplexCategory.tensorHomOf k (𝟙 ⦋1⦌)) ≫ appendConeFunctor a u f := by
  let hLast := enrichedOrdinalMap_obj_last (enrichedOrdinalTailMap k) (tensorHomOf_id_last k)
  let e := coneArrow a u f
  have hF : (T).map (enrichedOrdinalTailMap k) ≫ coneFunctor a b f =
      coneFunctor a b (stdSimplex.map k ≫ f) := by
    change _ = SSet.yonedaEquiv (coneNerveSimplex a b (stdSimplex.map k ≫ f))
    rw [coneNerveSimplex_pre, nerveYoneda_pre]
  rw [← extendedTailMap_eq, appendConeFunctor,
    appendEnrichedOrdinalArrow_naturality (enrichedOrdinalTailMap k) (tensorHomOf_id_last k)]
  change appendEnrichedOrdinalArrow _ _ = appendEnrichedOrdinalArrow _ _
  have hGen {G H : (T).obj ⦋m + 1⦌ ⟶ C} (h : G = H)
      (hb : G.obj (enrichedOrdinalLast (m + 1)) = b)
      (hb' : H.obj (enrichedOrdinalLast (m + 1)) = b) :
      appendEnrichedOrdinalArrow G
          (eqToHom (congrArg (ForgetEnrichment.of SSet.{u}) hb) ≫ ForgetEnrichment.homOf _ u) =
        appendEnrichedOrdinalArrow H
          (eqToHom (congrArg (ForgetEnrichment.of SSet.{u}) hb') ≫ ForgetEnrichment.homOf _ u) := by
    subst H
    rfl
  have hCompose : eqToHom (congrArg (fun i ↦ ForgetEnrichment.of SSet.{u} ((coneFunctor a b f).obj i))
        hLast) ≫ e =
      eqToHom (congrArg (ForgetEnrichment.of SSet.{u})
        ((congrArg (coneFunctor a b f).obj hLast).trans (coneFunctor_last a b f))) ≫
        ForgetEnrichment.homOf _ u := by
    dsimp only [e, coneArrow]
    rw [eqToHom_trans_assoc]
  erw [hCompose]
  exact (hGen hF ((congrArg (coneFunctor a b f).obj hLast).trans (coneFunctor_last a b f))
    (coneFunctor_last a b (stdSimplex.map k ≫ f))).symm

set_option backward.isDefEq.respectTransparency false in
private theorem appendConeNerveSimplex_pre {m n : ℕ} (a : C) {b c : C}
    (k : ⦋m⦌ ⟶ ⦋n⦌)
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c))
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace (nerveVertex a) (nerveVertex b)) :
    appendConeNerveSimplex a u (stdSimplex.map k ≫ f) =
      stdSimplex.map (AugmentedSimplexCategory.tensorHomOf k (𝟙 ⦋1⦌)) ≫
        appendConeNerveSimplex a u f := by
  apply SSet.yonedaEquiv.injective
  rw [nerveYoneda_pre]
  simp only [appendConeNerveSimplex, Equiv.apply_symm_apply, appendConeFunctor_pre]

private def augmentedConeProbe {n : ℕ} (a : C) {b c : C}
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c))
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace (nerveVertex a) (nerveVertex b)) :
    { g : simplicialJoin (Δ[n] : SSet.{u}) Δ[1] ⟶ (N).obj C //
        simplicialJoinInl _ _ ≫ g = stdSimplex.isTerminalObj₀.from _ ≫ (SSet.const (nerveVertex a) :
          (Δ[0] : SSet.{u}) ⟶ (N).obj C) ∧
        simplicialJoinInr _ _ ≫ g = (coherentNerveEdgeOfPoint u).val } := by
  refine ⟨(join₁ n).hom ≫ appendConeNerveSimplex a u f, ?_, ?_⟩
  · rw [← Category.assoc, HigherToposTheory.simplicialJoinStdIso_inl, appendConeNerveSimplex_left,
      SSet.comp_const]
  · rw [← Category.assoc, HigherToposTheory.simplicialJoinStdIso_inr, appendConeNerveSimplex_right]

private abbrev coneSectionProbe {n : ℕ} (a : C) {b c : C}
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c))
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace (nerveVertex a) (nerveVertex b)) :
    Δ[n] ⟶ simplicialOvercategoryFiber (coherentNerveEdgeOfPoint u).val (SSet.const (nerveVertex a)) :=
  (simplicialOvercategoryFiberHomEquiv _ _ _).symm (augmentedConeProbe a u f)

private theorem coneSectionProbe_pre {m n : ℕ} (a : C) {b c : C}
    (k : ⦋m⦌ ⟶ ⦋n⦌)
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c))
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace (nerveVertex a) (nerveVertex b)) :
    coneSectionProbe a u (stdSimplex.map k ≫ f) = stdSimplex.map k ≫ coneSectionProbe a u f := by
  apply (simplicialOvercategoryFiberHomEquiv _ _ _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryFiberHomEquiv_naturality]
  simp only [coneSectionProbe, Equiv.apply_symm_apply]
  have h := HigherToposTheory.simplicialJoinStdIso_naturality.{u} k (𝟙 ⦋1⦌)
  rw [CategoryTheory.Functor.map_id] at h
  change (join₁ m).hom ≫ appendConeNerveSimplex a u (stdSimplex.map k ≫ f) =
    (J).map (stdSimplex.map k ×ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ (join₁ n).hom ≫ appendConeNerveSimplex a u f
  rw [← Category.assoc, h, Category.assoc, appendConeNerveSimplex_pre]

private def coneSection {b c : C} (a : C) (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :
    HigherToposTheory.rightMappingSpace (nerveVertex a) (nerveVertex b) ⟶
      simplicialOvercategoryFiber (coherentNerveEdgeOfPoint u).val (SSet.const (nerveVertex a)) where
  app d := ↾fun z ↦ SSet.yonedaEquiv (coneSectionProbe a u (SSet.yonedaEquiv.symm z))
  naturality := by
    intro d e k
    apply ConcreteCategory.hom_ext
    intro z
    change SSet.yonedaEquiv (coneSectionProbe a u (SSet.yonedaEquiv.symm ((_ : SSet.{u}).map k z))) =
      (_ : SSet.{u}).map k (SSet.yonedaEquiv (coneSectionProbe a u (SSet.yonedaEquiv.symm z)))
    let α := k.unop
    change SSet.yonedaEquiv (coneSectionProbe a u (SSet.yonedaEquiv.symm
      ((HigherToposTheory.rightMappingSpace (nerveVertex a) (nerveVertex b)).map α.op z))) =
      (simplicialOvercategoryFiber (coherentNerveEdgeOfPoint u).val (SSet.const (nerveVertex a))).map α.op
        (SSet.yonedaEquiv (coneSectionProbe a u (SSet.yonedaEquiv.symm z)))
    have h := SSet.yonedaEquiv_naturality α (SSet.yonedaEquiv.symm z)
    rw [Equiv.apply_symm_apply] at h
    rw [h, Equiv.symm_apply_apply, coneSectionProbe_pre, ← SSet.yonedaEquiv_naturality]

/-- Postcomposition of the original simplicially enriched Hom by a native point. -/
def enrichedHomPostcompose (a : C) {b c : C}
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) : (a ⟶[SSet.{u}] b) ⟶ (a ⟶[SSet.{u}] c) :=
  eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} a)
    (ForgetEnrichment.homOf SSet.{u} u)

theorem enrichedHomPostcompose_formula (a : C) {b c : C}
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :
    enrichedHomPostcompose a u = (ρ_ (a ⟶[SSet.{u}] b)).inv ≫ _ ◁ u ≫ eComp SSet.{u} a b c := by
  unfold enrichedHomPostcompose
  rfl

/-- An enriched functor carries the actual postcomposition maps to one another. -/
theorem enrichedHomPostcompose_commSq (F : C ⟶ D) (a : C) {b c : C}
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :
    CommSq (enrichedHomPostcompose a u) (F.map a b) (F.map a c)
      (enrichedHomPostcompose (F.obj a) (u ≫ F.map b c)) := by
  refine ⟨?_⟩
  simp only [enrichedHomPostcompose_formula, Category.assoc, EnrichedFunctor.map_comp]
  rw [rightUnitor_inv_naturality_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp_assoc]
  simp only [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.tensorHom_id,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    Category.id_comp, Category.comp_id]

private abbrev QSing := rightMappingSingular coherentRealizationObjectsIso.{u}

private theorem isIso_kanClass_QSing_map_iff {A B : SSet.{u}} [A.KanComplex] [B.KanComplex]
    (f : A ⟶ B) :
    IsIso (toKanHomotopyCategory.map ((QSing).map f)) ↔
      IsIso (toKanHomotopyCategory.map f) := by
  have h (X : SSet.{u}) [X.KanComplex] :
      IsIso (toKanHomotopyCategory.map (coherentRightMappingAdjunction.counit.app X)) :=
    isIso_map_rightMappingRealizationCounit coherentRealizationObjectsIso
      coherentRealizationStdSimplexIso coherentRightMapping_preserves X
  let := h A
  let := h B
  have e := congrArg (toKanHomotopyCategory.map) (coherentRightMappingAdjunction.counit.naturality f)
  simp only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.comp_map,
    CategoryTheory.Functor.id_map] at e
  rw [← isIso_map_rightMappingRealization_iff coherentRealizationObjectsIso
    coherentRealizationStdSimplexIso coherentRightMapping_preserves ((QSing).map f)]
  rw [← isIso_comp_right_iff (toKanHomotopyCategory.map
    (rightMappingRealization.map ((QSing).map f))) (toKanHomotopyCategory.map
    (coherentRightMappingAdjunction.counit.app B)), e, isIso_comp_left_iff]

private theorem isHomotopyCartesian_QSing_iff {P A B Z : SSet.{u}}
    [P.KanComplex] [A.KanComplex] [B.KanComplex] [Z.KanComplex]
    {top : P ⟶ A} {left : P ⟶ B} {right : A ⟶ Z} {bottom : B ⟶ Z} [Fibration right]
    (sq : CommSq top left right bottom) :
    IsHomotopyCartesian ((QSing).map top) ((QSing).map left) ((QSing).map right)
      ((QSing).map bottom) ↔ IsHomotopyCartesian top left right bottom := by
  let := coherentRightMappingAdjunction.isRightAdjoint
  let := kanComplex_rightMappingSingular_obj P
  let := kanComplex_rightMappingSingular_obj A
  let := kanComplex_rightMappingSingular_obj B
  let := kanComplex_rightMappingSingular_obj Z
  let := fibration_rightMappingSingular_map right
  let g := pullback.lift top left sq.w
  let sq' := sq.map QSing
  let g' := pullback.lift _ _ sq'.w
  let pb := (IsPullback.of_hasPullback right bottom).map QSing
  have hg : g' = (QSing).map g ≫ pb.isoPullback.hom := by
    apply pullback.hom_ext
    · simp [g', g, ← CategoryTheory.Functor.map_comp]
    · simp [g', g, ← CategoryTheory.Functor.map_comp]
  have := kanFibration_pullback_snd right bottom
  have : (pullback right bottom).KanComplex := isFibrant_of_fibration (pullback.snd right bottom)
  have := kanFibration_pullback_snd ((QSing).map right) ((QSing).map bottom)
  have : (pullback ((QSing).map right) ((QSing).map bottom)).KanComplex :=
    isFibrant_of_fibration (pullback.snd ((QSing).map right) ((QSing).map bottom))
  rw [isHomotopyCartesian_iff_of_fibration sq', isHomotopyCartesian_iff_of_fibration sq]
  change HasSimplicialHomotopyInverse g' ↔ HasSimplicialHomotopyInverse g
  rw [hg, ← isIso_toKanHomotopyCategory_map_iff_of_kan, ← isIso_toKanHomotopyCategory_map_iff_of_kan,
    CategoryTheory.Functor.map_comp, isIso_comp_right_iff, isIso_kanClass_QSing_map_iff]

@[reassoc]
private theorem enrichedFunctor_map_transport (F : C ⟶ D) {a b a' b' : C}
    (ha : a = a') (hb : b = b') :
    eqToHom (congrArg₂ (fun i j : C ↦ (i ⟶[SSet.{u}] j)) ha hb) ≫ F.map a' b' =
      F.map a b ≫ eqToHom (congrArg₂ (fun i j : C ↦ (F.obj i ⟶[SSet.{u}] F.obj j)) ha hb) := by
  subst a' b'
  simp

@[reassoc]
private theorem eHomWhiskerLeft_enrichedFunctor (F : C ⟶ D) (a : C) {b c : C}
    (e : ForgetEnrichment.of SSet.{u} b ⟶ ForgetEnrichment.of SSet.{u} c) :
    eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} a) e ≫ F.map a c =
      F.map a b ≫ eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} (F.obj a)) (F.forget.map e) := by
  let u := ForgetEnrichment.homTo SSet.{u} e
  exact (enrichedHomPostcompose_commSq F a u).w

set_option backward.isDefEq.respectTransparency false in
private theorem tailFunctor_post {A : Type u} [EnrichedCategory SSet.{u} A]
    (G : EnrichedFunctor SSet.{u} A C) (last : A) (c : C)
    (e : ForgetEnrichment.of SSet.{u} (G.obj last) ⟶ ForgetEnrichment.of SSet.{u} c)
    (back : ∀ i, i ≠ last → IsInitial (last ⟶[SSet.{u}] i))
    [IsIso (eId SSet.{u} last)] (F : C ⟶ D) :
    (tailFunctor G last c e back).comp SSet.{u} F =
      tailFunctor (G.comp SSet.{u} F) last (F.obj c) (F.forget.map e) back := by
  let G' := G.comp SSet.{u} F
  let e' : ForgetEnrichment.of SSet.{u} (G'.obj last) ⟶
    ForgetEnrichment.of SSet.{u} (F.obj c) := F.forget.map e
  have hObj (x : A) : F.obj (tailObj G last c x) = tailObj G' last (F.obj c) x := by
    by_cases h : x = last
    · subst x
      rw [tailObj_last, tailObj_last]
    · rw [tailObj_eq G _ _ h, tailObj_eq G' _ _ h]
      rfl
  refine EnrichedFunctor.ext _ hObj ?_
  intro i j
  change (tailMap G last c e back i j ≫ F.map _ _) ≫ eqToHom _ =
    tailMap G' last (F.obj c) e' back i j
  by_cases hi : i = last
  · subst i
    by_cases hj : j = last
    · subst j
      apply (cancel_epi (eId SSet.{u} last)).1
      simp only [← Category.assoc, tailMap_id, F.map_id]
      exact eId_transport (hObj last)
    · exact (back j hj).hom_ext _ _
  · by_cases hj : j = last
    · subst j
      rw [tailMap_old_last G _ _ e back hi, tailMap_old_last G' _ _ e' back hi]
      simp only [Category.assoc]
      rw [enrichedFunctor_map_transport_assoc F (tailObj_eq G last c hi).symm
        (tailObj_last G last c).symm]
      unfold tailWhisker
      have hWhisker := eHomWhiskerLeft_enrichedFunctor F (G.obj i) e
      rw [reassoc_of% hWhisker, eqToHom_trans]
      rfl
    · rw [tailMap_old_old G _ _ e back hi hj, tailMap_old_old G' _ _ e' back hi hj]
      simp only [Category.assoc]
      rw [enrichedFunctor_map_transport_assoc F (tailObj_eq G last c hi).symm
        (tailObj_eq G last c hj).symm, eqToHom_trans]
      rfl

set_option backward.isDefEq.respectTransparency false in
private theorem appendEnrichedOrdinalArrow_post {n : ℕ}
    (G : (T).obj ⦋n⦌ ⟶ C) {c : C}
    (e : ForgetEnrichment.of SSet.{u} (G.obj (enrichedOrdinalLast n)) ⟶
      ForgetEnrichment.of SSet.{u} c) (F : C ⟶ D) :
    appendEnrichedOrdinalArrow G e ≫ F = appendEnrichedOrdinalArrow (G ≫ F) (F.forget.map e) := by
  let := isIso_eId_enrichedOrdinalLast.{u} (n + 1)
  change (tailFunctor _ _ _ _ _).comp SSet.{u} F = tailFunctor _ _ _ _ _
  rw [tailFunctor_post]
  have hBase : (enrichedOrdinalTailBase G).comp SSet.{u} F = enrichedOrdinalTailBase (G ≫ F) :=
    Category.assoc ((T).map (enrichedOrdinalTailCollapse n)) G F
  apply tailFunctor_congr _ _ _ _ _ hBase
  simp only [enrichedOrdinalTailArrow, CategoryTheory.Functor.map_comp,
    CategoryTheory.eqToHom_map, eqToHom_trans_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem comp_coneSection {n : ℕ} {b c : C} (a : C)
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c))
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace (nerveVertex a) (nerveVertex b)) :
    f ≫ coneSection a u = coneSectionProbe a u f := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  change SSet.yonedaEquiv (coneSectionProbe a u (SSet.yonedaEquiv.symm (SSet.yonedaEquiv f))) = _
  rw [Equiv.symm_apply_apply]

private theorem join_restrict {m : ℕ} (i : Fin 2) :
    (J).map (𝟙 (Δ[m] : SSet.{u}) ×ₘ stdSimplex.δ i) ≫ (join₁ m).hom =
      (join₀ m).hom ≫ stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋m⦌)
        (SimplexCategory.δ i)) := by
  have h := HigherToposTheory.simplicialJoinStdIso_naturality.{u} (𝟙 ⦋m⦌)
    (SimplexCategory.δ i)
  rw [CategoryTheory.Functor.map_id] at h
  exact h

private theorem join_restrict_first {m : ℕ} :
    (J).map (𝟙 (Δ[m] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ (join₁ m).hom =
      (join₀ m).hom ≫ stdSimplex.map (enrichedOrdinalTailFace (m + 1)) := by
  rw [join_restrict, firstFace_eq_tailFace]

private abbrev coneRestrictSource {b c : C} (a : C) (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :=
  simplicialOvercategoryFiberRestrict (stdSimplex.δ (1 : Fin 2))
    (coherentNerveEdgeOfPoint_source u) (SSet.const (nerveVertex a))

private abbrev coneRestrictTarget {b c : C} (a : C) (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :=
  simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2))
    (coherentNerveEdgeOfPoint_target u) (SSet.const (nerveVertex a))

set_option backward.isDefEq.respectTransparency false in
private theorem coneSection_comp_source {b c : C} (a : C) (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :
    coneSection a u ≫ coneRestrictSource a u = 𝟙 _ := by
  apply NatTrans.ext
  funext d
  rcases d with ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  let f : (Δ[n] : SSet.{u}) ⟶ _ := SSet.yonedaEquiv.symm z
  suffices hf : f ≫ coneSection a u ≫ coneRestrictSource a u = f by
    simpa only [SSet.yonedaEquiv_comp, f, Equiv.apply_symm_apply, NatTrans.id_app,
      CategoryTheory.types_id_apply] using congrArg SSet.yonedaEquiv hf
  rw [← Category.assoc, comp_coneSection]
  apply (simplicialOvercategoryFiberHomEquiv (SSet.const (nerveVertex b))
    (SSet.const (nerveVertex a)) _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryFiberHomEquiv_restrict]
  simp only [coneSectionProbe, Equiv.apply_symm_apply, augmentedConeProbe]
  rw [← rightMappingSpaceHomEquiv_val]
  change (J).map (𝟙 _ ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ (join₁ n).hom ≫
      appendConeNerveSimplex a u f = (coneProbe a b f).val
  rw [← Category.assoc, join_restrict_first, Category.assoc, appendConeNerveSimplex_firstFace,
    coneNerveSimplex, Iso.hom_inv_id_assoc]

/-! ### The mixed Hom of the marked cone -/

local notation "V" => coherentRealizationObjectsIso
local notation "R" => coherentRealization
local notation "adj" => coherentRealizationAdjunction

private abbrev markedFunctor {n : ℕ} (a b : C)
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace (nerveVertex a) (nerveVertex b)) :
    (R).obj (rightMappingWeight.obj ⦋n⦌) ⟶ C :=
  ((adj).homEquiv _ C).symm (HigherToposTheory.rightMappingMarkedMap _ _ f)

private theorem markedFunctor_source {n : ℕ} (a b : C)
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace (nerveVertex a) (nerveVertex b)) :
    (markedFunctor a b f).obj (RightMappingComparison.vertex R V (RightMappingComparison.source ⦋n⦌)) =
      a := by
  rw [markedFunctor, rightMappingAdjoint_vertex V adj _
    (HigherToposTheory.rightMappingMarkedMap_source _ _ f), ← coherentNerveVertexEquiv_apply,
    Equiv.apply_symm_apply]

private theorem markedFunctor_target {n : ℕ} (a b : C)
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace (nerveVertex a) (nerveVertex b)) :
    (markedFunctor a b f).obj (RightMappingComparison.vertex R V (RightMappingComparison.target ⦋n⦌)) =
      b := by
  rw [markedFunctor, rightMappingAdjoint_vertex V adj _
    (HigherToposTheory.rightMappingMarkedMap_target _ _ f), ← coherentNerveVertexEquiv_apply,
    Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem coherentNerveRightMappingIsoOfObjects_app {n : ℕ} (a b : C)
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace (nerveVertex a) (nerveVertex b)) :
    rightMappingSingularSimplexEquiv V (a ⟶[SSet.{u}] b) ⦋n⦌
      ((coherentNerveRightMappingIsoOfObjects a b).hom.app (op ⦋n⦌) (SSet.yonedaEquiv f)) =
      homMap (markedFunctor a b f) (markedFunctor_source a b f) (markedFunctor_target a b f) := by
  let x := nerveVertex a
  let y := nerveVertex b
  let X := coherentNerveVertexEquiv C x
  let Y := coherentNerveVertexEquiv C y
  let hX : X = a := Equiv.apply_symm_apply _ _
  let hY : Y = b := Equiv.apply_symm_apply _ _
  let t : (X ⟶[SSet.{u}] Y) ⟶ (a ⟶[SSet.{u}] b) := eqToHom (by rw [hX, hY])
  change rightMappingSingularSimplexEquiv V (X ⟶[SSet.{u}] Y) ⦋n⦌
    ((coherentNerveRightMappingIso x y).hom.app (op ⦋n⦌) (SSet.yonedaEquiv f)) ≫ t = _
  rw [coherentNerveRightMappingIso_hom, rightMappingAdjunction_homEquiv_app,
    Equiv.symm_apply_apply, coherentNerveRightMappingComposite_eq_homMap]
  rw [reassoc_of% (HigherToposTheory.rightMappingComparison_generator x y f)]
  unfold RightMappingComparison.realizedHomMap
  have hh := homMap_comp (F := (R).map (HigherToposTheory.rightMappingMarkedMap x y f))
    (G := (adj).counit.app C) (H := markedFunctor a b f)
    ((adj).homEquiv_symm_apply _ _ _).symm
    ((RightMappingComparison.vertex_map R V _ _).trans
      (congrArg (RightMappingComparison.vertex R V) (HigherToposTheory.rightMappingMarkedMap_source x y f)))
    ((RightMappingComparison.vertex_map R V _ _).trans
      (congrArg (RightMappingComparison.vertex R V) (HigherToposTheory.rightMappingMarkedMap_target x y f)))
    (coherentNerveVertexEquiv_apply x).symm (coherentNerveVertexEquiv_apply y).symm
    ((markedFunctor_source a b f).trans hX.symm) ((markedFunctor_target a b f).trans hY.symm)
  rw [hh, homMap, Category.assoc, eqToHom_trans]
  rfl

private abbrev ordinalZero (n : ℕ) : cosimplicialThickening.{u}.obj ⦋n⦌ := ⟨⟨0⟩⟩

private theorem map_inL₀_obj_zero (n : ℕ) :
    (cosimplicialThickening.{u}.map (inL₀ n)).obj (ordinalZero n) = ordinalZero (n + 1) := by
  apply congrArg SimplicialThickening.mk
  apply congrArg ULift.up
  apply Fin.ext
  exact inL_val _ _ 0

private theorem coneFunctor_zero {n : ℕ} (a b : C)
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace (nerveVertex a) (nerveVertex b)) :
    (coneFunctor a b f).obj (ordinalZero (n + 1)) = a := by
  have h : stdSimplex.map (inL₀ n) ≫ coneNerveSimplex a b f = SSet.const (nerveVertex a) := by
    have h' : stdSimplex.map (inL₀ n) ≫ (join₀ n).inv =
        simplicialJoinInl (Δ[n] : SSet.{u}) Δ[0] := by
      rw [← HigherToposTheory.simplicialJoinStdIso_inl, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    change stdSimplex.map _ ≫ (join₀ n).inv ≫ (coneProbe a b f).val = _
    rw [← Category.assoc, h']
    exact (coneProbe a b f).property.1
  let k := stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)
  have hh := congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ (N).obj C ↦
    coherentNerveVertexEquiv C (SSet.yonedaEquiv g)) (congrArg (k ≫ ·) h)
  rw [SSet.comp_const, SSet.yonedaEquiv_const, Equiv.apply_symm_apply,
    nerveYoneda_pre, nerveYoneda_pre] at hh
  have hEval := coherentNerveVertexEquiv_eval
    ((T).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0) ≫ (T).map (inL₀ n) ≫ coneFunctor a b f)
  have hFinal : (coneFunctor a b f).obj (((T).map (inL₀ n)).obj (ordinalZero n)) = a :=
    hEval.symm.trans hh
  rwa [map_inL₀_obj_zero] at hFinal

private abbrev weightZeroLeg (n : ℕ) :=
  homMap (RightMappingWeightPushout.coneLeg coherentRealizationStdSimplexIso.{u} n)
    (CoherentWeight.coneLeg_obj_pt V coherentRealizationStdSimplexIso (0 : Fin (n + 1)))
    (CoherentWeight.coneLeg_obj_tip V coherentRealizationStdSimplexIso n)

private theorem epi_weightZeroLeg (n : ℕ) : Epi (weightZeroLeg.{u} n) := by
  have h := rightMappingCoherentWeightIso_mixed V coherentRealizationStdSimplexIso
    coherentRightMapping_preserves (0 : Fin (n + 1))
  let q := (rightMappingCoherentWeightIso V coherentRealizationStdSimplexIso
    coherentRightMapping_preserves).hom.app ⦋n⦌
  have hq : weightZeroLeg n ≫ q = MixedPathQuotient.toQuotient (0 : Fin (n + 1)) := h
  have : Epi (weightZeroLeg n ≫ q) := hq.symm ▸
    (inferInstance : Epi (MixedPathQuotient.toQuotient (0 : Fin (n + 1))))
  have : IsIso q := by dsimp only [q]; infer_instance
  have e := Category.assoc (weightZeroLeg n) q (inv q)
  exact (e.trans ((congrArg (weightZeroLeg n ≫ ·) (IsIso.hom_inv_id q)).trans
    (Category.comp_id _))) ▸ epi_comp (weightZeroLeg n ≫ q) (inv q)

set_option backward.isDefEq.respectTransparency false in
private theorem markedFunctor_coneLeg {n : ℕ} (a b : C)
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace (nerveVertex a) (nerveVertex b)) :
    RightMappingWeightPushout.coneLeg coherentRealizationStdSimplexIso n ≫ markedFunctor a b f =
      coneFunctor a b f := by
  let M := HigherToposTheory.rightMappingMarkedMap (nerveVertex a) (nerveVertex b) f
  have hq : pushout.inl _ _ ≫ M = (coneProbe a b f).val := by
    unfold M HigherToposTheory.rightMappingMarkedMap LeanFormalizations.Quasicategories.rightMappingMarkedMap
    exact (rightMappingConeDescEquiv_inl _ _ _ _).trans (rightMappingSpaceIso_probe _ _ f)
  let F := markedFunctor a b f
  let k : (Δ[n + 1] : SSet.{u}) ⟶ rightMappingWeight.obj ⦋n⦌ :=
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso n 0).inv ≫ pushout.inl _ _
  have ht := coherentRealizationAdjunction_generator F k
  have hM : (adj).homEquiv _ C F = M := Equiv.apply_symm_apply _ _
  have hMap : k ≫ M = coneNerveSimplex a b f := by
    dsimp only [coneNerveSimplex, k]
    rw [Category.assoc, hq]
    change _ = (HigherToposTheory.simplicialJoinStdIso n 0).inv ≫ _
    unfold HigherToposTheory.simplicialJoinStdIso
    rfl
  rw [hM, ← SSet.yonedaEquiv_comp, hMap] at ht
  change coneFunctor a b f = coherentRealizationStdSimplexIso.inv.app ⦋n+1⦌ ≫ (R).map k ≫ F at ht
  simp only [k, CategoryTheory.Functor.map_comp, Category.assoc] at ht
  unfold RightMappingWeightPushout.coneLeg
  simp only [Category.assoc]
  exact ht.symm

private theorem coherentNerveRightMappingIsoOfObjects_coneFunctor {n : ℕ} (a b : C)
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace (nerveVertex a) (nerveVertex b)) :
    weightZeroLeg n ≫ rightMappingSingularSimplexEquiv V (a ⟶[SSet.{u}] b) ⦋n⦌
      ((coherentNerveRightMappingIsoOfObjects a b).hom.app (op ⦋n⦌) (SSet.yonedaEquiv f)) =
      homMap (coneFunctor a b f) (coneFunctor_zero a b f) (coneFunctor_last a b f) := by
  rw [coherentNerveRightMappingIsoOfObjects_app]
  exact homMap_comp (markedFunctor_coneLeg a b f) _ _ (markedFunctor_source a b f)
    (markedFunctor_target a b f) _ _

/-! ### Target restriction evaluates actual enriched postcomposition -/

private abbrev targetFace (n : ℕ) :=
  AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋n⦌) (SimplexCategory.δ (0 : Fin 2))

private theorem targetFace_last (n : ℕ) :
    (targetFace n).toOrderHom (Fin.last (n + 1)) = Fin.last (n + 2) := by
  rw [← inR₀_last]
  have e := congrArg (fun f : ⦋0⦌ ⟶ ⦋n+2⦌ ↦ f.toOrderHom 0)
    (inR_comp_tensor (𝟙 ⦋n⦌) (SimplexCategory.δ (0 : Fin 2)))
  change (targetFace n).toOrderHom ((inR₀ n).toOrderHom 0) = (inR₁ n).toOrderHom 1 at e
  exact e.trans (inR₁_last n)

private theorem targetFace_zero (n : ℕ) :
    ((T).map (targetFace n)).obj (ordinalZero (n + 1)) = ordinalZero (n + 2) := by
  apply congrArg SimplicialThickening.mk
  apply congrArg ULift.up
  have e := congrArg (fun f : ⦋n⦌ ⟶ ⦋n+2⦌ ↦ f.toOrderHom 0)
    (inL_comp_tensor (𝟙 ⦋n⦌) (SimplexCategory.δ (0 : Fin 2)))
  rw [Category.id_comp] at e
  change (targetFace n).toOrderHom ((inL₀ n).toOrderHom 0) = (inL₁ n).toOrderHom 0 at e
  have h₀ : (inL₀ n).toOrderHom 0 = 0 := Fin.ext (inL_val _ _ _)
  have h₁ : (inL₁ n).toOrderHom 0 = 0 := Fin.ext (inL_val _ _ _)
  rw [h₀, h₁] at e
  exact e

set_option backward.isDefEq.respectTransparency false in
private theorem coneFunctor_restrictTarget {n : ℕ} (a : C) {b c : C}
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c))
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace (nerveVertex a) (nerveVertex b)) :
    coneFunctor a c (f ≫ coneSection a u ≫ coneRestrictTarget a u) =
      (T).map (targetFace n) ≫ appendConeFunctor a u f := by
  rw [← Category.assoc, comp_coneSection]
  have h : (coneProbe a c (coneSectionProbe a u f ≫ coneRestrictTarget a u)).val =
      (J).map (𝟙 _ ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ (join₁ n).hom ≫
        appendConeNerveSimplex a u f := by
    rw [coneProbe, rightMappingSpaceHomEquiv_val, simplicialOvercategoryFiberHomEquiv_restrict]
    simp only [coneSectionProbe, Equiv.apply_symm_apply, augmentedConeProbe]
  change SSet.yonedaEquiv ((join₀ n).inv ≫ (coneProbe a c _).val) = _
  rw [h, ← Category.assoc ((J).map _) (join₁ n).hom, join_restrict,
    ← Category.assoc, Iso.inv_hom_id_assoc, nerveYoneda_pre]
  simp only [appendConeNerveSimplex, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem homMap_tailFunctor_last {A : SmallSimplicialCategory.{u}}
    (G : A ⟶ C) {i last : A} (hi : i ≠ last)
    {a b c : C} (ha : G.obj i = a) (hb : G.obj last = b)
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c))
    (back : ∀ j, j ≠ last → IsInitial (last ⟶[SSet.{u}] j))
    [IsIso (eId SSet.{u} last)]
    (e : ForgetEnrichment.of SSet.{u} (G.obj last) ⟶ ForgetEnrichment.of SSet.{u} c)
    (he : e = eqToHom (congrArg (ForgetEnrichment.of SSet.{u}) hb) ≫
      ForgetEnrichment.homOf SSet.{u} u)
    (h0 : (tailFunctor G last c e back).obj i = a)
    (h1 : (tailFunctor G last c e back).obj last = c) :
    homMap (tailFunctor G last c e back) h0 h1 =
      homMap G ha hb ≫ enrichedHomPostcompose a u := by
  subst a b
  simp only [eqToHom_refl, Category.id_comp] at he
  subst e
  change tailMap G last c _ back i last ≫ eqToHom _ = _
  rw [tailMap_old_last _ _ _ _ _ hi]
  simp only [Category.assoc, eqToHom_trans, homMap, eqToHom_refl, Category.comp_id]
  rfl

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem homMap_restrictTarget {n : ℕ} (a : C) {b c : C}
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c))
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace (nerveVertex a) (nerveVertex b)) :
    let g := f ≫ coneSection a u ≫ coneRestrictTarget a u
    homMap (coneFunctor a c g) (coneFunctor_zero a c g) (coneFunctor_last a c g) =
      homMap (coneFunctor a b f) (coneFunctor_zero a b f) (coneFunctor_last a b f) ≫
        enrichedHomPostcompose a u := by
  intro g
  let P := (T).map (targetFace n)
  let G := coneFunctor a b f
  let B := enrichedOrdinalTailBase G
  let A := appendConeFunctor a u f
  let p₀ : P.obj (ordinalZero (n + 1)) = ordinalZero (n + 2) := targetFace_zero n
  let p₁ : P.obj (enrichedOrdinalLast (n + 1)) = enrichedOrdinalLast (n + 2) :=
    enrichedOrdinalMap_obj_last _ (targetFace_last n)
  have hBase : P ≫ B = G := by
    dsimp only [P, B, enrichedOrdinalTailBase]
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, secondFace_comp_collapse,
      CategoryTheory.Functor.map_id, Category.id_comp]
  let ha : B.obj (ordinalZero (n + 2)) = a := (congrArg B.obj p₀).symm.trans
    ((congrArg (fun Y : (T).obj ⦋n+1⦌ ⟶ C ↦ Y.obj (ordinalZero (n+1))) hBase).trans
      (coneFunctor_zero a b f))
  let hb : B.obj (enrichedOrdinalLast (n + 2)) = b :=
    (congrArg G.obj (enrichedOrdinalTailCollapse_obj_last (n + 1))).trans (coneFunctor_last a b f)
  let hA0 : A.obj (ordinalZero (n + 2)) = a := by
    have hn : ordinalZero.{u} (n + 2) ≠ enrichedOrdinalLast (n + 2) := by
      intro e
      have hh := congrArg (fun j : (T).obj ⦋n+2⦌ ↦ j.as.down.val) e
      change 0 = n + 2 at hh
      omega
    exact (appendEnrichedOrdinalArrow_obj_of_ne_last G (coneArrow a u f) hn).trans ha
  let hA1 : A.obj (enrichedOrdinalLast (n + 2)) = c :=
    appendEnrichedOrdinalArrow_last G (coneArrow a u f)
  have h₁ : homMap P p₀ p₁ ≫ homMap A hA0 hA1 =
      homMap (coneFunctor a c g) (coneFunctor_zero a c g) (coneFunctor_last a c g) :=
    homMap_comp (coneFunctor_restrictTarget a u f).symm p₀ p₁ hA0 hA1 _ _
  have h₂ : homMap P p₀ p₁ ≫ homMap B ha hb =
      homMap G (coneFunctor_zero a b f) (coneFunctor_last a b f) :=
    homMap_comp hBase p₀ p₁ ha hb _ _
  have hn : ordinalZero.{u} (n + 2) ≠ enrichedOrdinalLast (n + 2) := by
    intro e
    have hh := congrArg (fun j : (T).obj ⦋n+2⦌ ↦ j.as.down.val) e
    change 0 = n + 2 at hh
    omega
  let := isIso_eId_enrichedOrdinalLast.{u} (n + 2)
  have h₃ : homMap A hA0 hA1 = homMap B ha hb ≫ enrichedHomPostcompose a u := by
    refine homMap_tailFunctor_last B hn ha hb u _ _ ?_ hA0 hA1
    simp only [enrichedOrdinalTailArrow, eqToHom_trans_assoc]
  rw [← h₁, h₃, ← Category.assoc, h₂]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem coneSectionPostcomp_compare (a : C) {b c : C}
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :
    (coneSection a u ≫ coneRestrictTarget a u) ≫
        (coherentNerveRightMappingIsoOfObjects a c).hom =
      (coherentNerveRightMappingIsoOfObjects a b).hom ≫
        (QSing).map (enrichedHomPostcompose a u) := by
  apply NatTrans.ext
  funext d
  rcases d with ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  let f : (Δ[n] : SSet.{u}) ⟶ _ := SSet.yonedaEquiv.symm z
  let g := f ≫ coneSection a u ≫ coneRestrictTarget a u
  have hf : SSet.yonedaEquiv f = z := Equiv.apply_symm_apply _ _
  have hg : SSet.yonedaEquiv g = ((coneSection a u ≫ coneRestrictTarget a u).app (op ⦋n⦌)) z := by
    rw [SSet.yonedaEquiv_comp, hf]
  apply (rightMappingSingularSimplexEquiv V (a ⟶[SSet.{u}] c) ⦋n⦌).injective
  let := epi_weightZeroLeg.{u} n
  apply (cancel_epi (weightZeroLeg n)).1
  change weightZeroLeg n ≫ rightMappingSingularSimplexEquiv V (a ⟶[SSet.{u}] c) ⦋n⦌
      ((coherentNerveRightMappingIsoOfObjects a c).hom.app (op ⦋n⦌)
        ((coneSection a u ≫ coneRestrictTarget a u).app (op ⦋n⦌) z)) =
    weightZeroLeg n ≫ rightMappingSingularSimplexEquiv V (a ⟶[SSet.{u}] b) ⦋n⦌
      ((coherentNerveRightMappingIsoOfObjects a b).hom.app (op ⦋n⦌) z) ≫
      enrichedHomPostcompose a u
  rw [← hg, ← hf]
  change weightZeroLeg n ≫ rightMappingSingularSimplexEquiv V (a ⟶[SSet.{u}] c) ⦋n⦌
      ((coherentNerveRightMappingIsoOfObjects a c).hom.app (op ⦋n⦌) (SSet.yonedaEquiv g)) =
    weightZeroLeg n ≫ rightMappingSingularSimplexEquiv V (a ⟶[SSet.{u}] b) ⦋n⦌
      ((coherentNerveRightMappingIsoOfObjects a b).hom.app (op ⦋n⦌) (SSet.yonedaEquiv f)) ≫
      enrichedHomPostcompose a u
  · rw [← Category.assoc, coherentNerveRightMappingIsoOfObjects_coneFunctor,
      coherentNerveRightMappingIsoOfObjects_coneFunctor]
    exact homMap_restrictTarget a u f

/-- **Postcomposition on right mapping spaces of a coherent nerve.** Let `u : b ⟶ c` be an arrow of
a simplicial category and let `a` be an object. The restriction of `N(C)_{/u} ×_{N(C)} {a}` to the
source of `u` has a section `s`. Under the identification of the right mapping spaces with singular
complexes of the enriched Homs, `s` followed by the restriction to the target of `u` is the
composition with `u`. -/
theorem exists_overcategoryFiber_section_postcompose (a : C) {b c : C}
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :
    ∃ s : HigherToposTheory.rightMappingSpace ((coherentNerveVertexEquiv C).symm a)
          ((coherentNerveVertexEquiv C).symm b) ⟶
        simplicialOvercategoryFiber (coherentNerveEdgeOfPoint u).val
          (SSet.const ((coherentNerveVertexEquiv C).symm a)),
      s ≫ simplicialOvercategoryFiberRestrict (stdSimplex.δ (1 : Fin 2))
        (stdSimplex_δ_one_coherentNerveEdgeOfPoint u) _ = 𝟙 _ ∧
      (s ≫ simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2))
        (stdSimplex_δ_zero_coherentNerveEdgeOfPoint u) _) ≫
          (coherentNerveRightMappingIsoOfObjects a c).hom =
        (coherentNerveRightMappingIsoOfObjects a b).hom ≫
          (rightMappingSingular coherentRealizationObjectsIso).map (enrichedHomPostcompose a u) :=
  ⟨coneSection a u, coneSection_comp_source a u, coneSectionPostcomp_compare a u⟩

/-! ### Ambient naturality of the cone section -/

private theorem nerveVertex_map (F : C ⟶ D) (a : C) :
    ((N).map F).app (op ⦋0⦌) (nerveVertex a) = nerveVertex (F.obj a) := by
  apply (coherentNerveVertexEquiv D).injective
  rw [coherentNerveVertexEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem nerveVertex_const_map (F : C ⟶ D) (a : C) :
    (SSet.const (X := (Δ[0] : SSet.{u})) (nerveVertex a)) ≫ (N).map F = SSet.const (nerveVertex (F.obj a)) := by
  rw [SSet.const_comp, nerveVertex_map]

private theorem pointEdge_ambient (F : C ⟶ D) {b c : C}
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :
    (coherentNerveEdgeOfPoint u).val ≫ (N).map F =
      (coherentNerveEdgeOfPoint (u ≫ F.map b c)).val :=
  congrArg Subtype.val (coherentNerveEdgeOfPoint_map F u)

private abbrev pointMappingMap (F : C ⟶ D) (a b : C) :
    HigherToposTheory.rightMappingSpace (nerveVertex a) (nerveVertex b) ⟶
      HigherToposTheory.rightMappingSpace (nerveVertex (F.obj a)) (nerveVertex (F.obj b)) :=
  simplicialOvercategoryFiberChange (SSet.const (nerveVertex b)) (𝟙 _) ((N).map F)
    (by rw [Category.id_comp, nerveVertex_const_map]) (SSet.const (nerveVertex a)) ≫
      (simplicialOvercategoryFiberCongr rfl (nerveVertex_const_map F a)).hom

private abbrev pointConeMap (F : C ⟶ D) (a : C) {b c : C}
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :
    simplicialOvercategoryFiber (coherentNerveEdgeOfPoint u).val (SSet.const (nerveVertex a)) ⟶
      simplicialOvercategoryFiber (coherentNerveEdgeOfPoint (u ≫ F.map b c)).val
        (SSet.const (nerveVertex (F.obj a))) :=
  simplicialOvercategoryFiberChange (coherentNerveEdgeOfPoint u).val (𝟙 _) ((N).map F)
    (by rw [Category.id_comp, pointEdge_ambient]) (SSet.const (nerveVertex a)) ≫
      (simplicialOvercategoryFiberCongr rfl (nerveVertex_const_map F a)).hom

set_option backward.isDefEq.respectTransparency false in
private theorem pointMappingMap_probe {n : ℕ} (F : C ⟶ D) (a b : C)
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace (nerveVertex a) (nerveVertex b)) :
    (coneProbe (F.obj a) (F.obj b) (f ≫ pointMappingMap F a b)).val =
      (coneProbe a b f).val ≫ (N).map F := by
  unfold coneProbe pointMappingMap
  rw [rightMappingSpaceHomEquiv_val, rightMappingSpaceHomEquiv_val, ← Category.assoc,
    simplicialOvercategoryFiberHomEquiv_congr_hom, simplicialOvercategoryFiberHomEquiv_change]
  simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem coneFunctor_map {n : ℕ} (F : C ⟶ D) (a b : C)
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace (nerveVertex a) (nerveVertex b)) :
    coneFunctor (F.obj a) (F.obj b) (f ≫ pointMappingMap F a b) = coneFunctor a b f ≫ F := by
  change SSet.yonedaEquiv ((join₀ n).inv ≫ (coneProbe _ _ _).val) = _
  rw [pointMappingMap_probe, ← Category.assoc, SSet.yonedaEquiv_comp]
  rfl

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem appendConeFunctor_map {n : ℕ} (F : C ⟶ D) (a : C) {b c : C}
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c))
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace (nerveVertex a) (nerveVertex b)) :
    appendConeFunctor (F.obj a) (u ≫ F.map b c) (f ≫ pointMappingMap F a b) =
      appendConeFunctor a u f ≫ F := by
  unfold appendConeFunctor
  rw [appendEnrichedOrdinalArrow_post]
  have he (G : (T).obj ⦋n+1⦌ ⟶ D) (H : G = coneFunctor a b f ≫ F)
      (h : G.obj (enrichedOrdinalLast (n+1)) = F.obj b) :
      appendEnrichedOrdinalArrow G
        (eqToHom (congrArg (ForgetEnrichment.of SSet.{u}) h) ≫
          ForgetEnrichment.homOf SSet.{u} (u ≫ F.map b c)) =
      appendEnrichedOrdinalArrow (coneFunctor a b f ≫ F) (F.forget.map (coneArrow a u f)) := by
    subst G
    simp only [coneArrow, CategoryTheory.Functor.map_comp, eqToHom_map]
    rfl
  exact he _ (coneFunctor_map F a b f) (coneFunctor_last _ _ _)

private theorem appendConeNerveSimplex_map {n : ℕ} (F : C ⟶ D) (a : C) {b c : C}
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c))
    (f : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace (nerveVertex a) (nerveVertex b)) :
    appendConeNerveSimplex (F.obj a) (u ≫ F.map b c) (f ≫ pointMappingMap F a b) =
      appendConeNerveSimplex a u f ≫ (N).map F := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  simp only [appendConeNerveSimplex, appendConeFunctor_map]
  rfl

private theorem simplicial_map_ext_std {A B : SSet.{u}} {f g : A ⟶ B}
    (h : ∀ (n : ℕ) (z : (Δ[n] : SSet.{u}) ⟶ A), z ≫ f = z ≫ g) : f = g := by
  apply NatTrans.ext
  funext d
  rcases d with ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  have hh := congrArg SSet.yonedaEquiv (h n (SSet.yonedaEquiv.symm x))
  simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using hh

set_option backward.isDefEq.respectTransparency false in
private theorem coneSection_map (F : C ⟶ D) (a : C) {b c : C}
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :
    coneSection a u ≫ pointConeMap F a u =
      pointMappingMap F a b ≫ coneSection (F.obj a) (u ≫ F.map b c) := by
  apply simplicial_map_ext_std
  intro n f
  rw [← Category.assoc f (coneSection a u), comp_coneSection,
    ← Category.assoc f (pointMappingMap F a b), comp_coneSection]
  apply (simplicialOvercategoryFiberHomEquiv _ _ _).injective
  apply Subtype.ext
  rw [pointConeMap, ← Category.assoc, simplicialOvercategoryFiberHomEquiv_congr_hom,
    simplicialOvercategoryFiberHomEquiv_change]
  simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, coneSectionProbe,
    Equiv.apply_symm_apply, augmentedConeProbe]
  rw [appendConeNerveSimplex_map, Category.assoc]

private theorem restriction_congr {X K L : SSet.{u}} (i : K ⟶ L)
    {r r' : L ⟶ X} {s s' : K ⟶ X}
    {x x' : (Δ[0] : SSet.{u}) ⟶ X} (hr : r = r') (hs : s = s') (hx : x = x')
    (h : i ≫ r = s) (h' : i ≫ r' = s') :
    (simplicialOvercategoryFiberCongr hr hx).hom ≫ simplicialOvercategoryFiberRestrict i h' x' =
      simplicialOvercategoryFiberRestrict i h x ≫ (simplicialOvercategoryFiberCongr hs hx).hom := by
  subst r' s' x'
  simp [simplicialOvercategoryFiberCongr]

set_option backward.isDefEq.respectTransparency false in
private theorem pointMappingMap_compare (F : C ⟶ D) (a b : C) :
    pointMappingMap F a b = HigherToposTheory.rightMappingSpaceMap ((N).map F)
      (nerveVertex a) (nerveVertex b) ≫ (simplicialOvercategoryFiberCongr
        (congrArg (SSet.const (X := (Δ[0] : SSet.{u}))) (nerveVertex_map F b))
        (congrArg (SSet.const (X := (Δ[0] : SSet.{u}))) (nerveVertex_map F a))).hom := by
  apply simplicial_map_ext_std
  intro n f
  apply (simplicialOvercategoryFiberHomEquiv _ _ _).injective
  apply Subtype.ext
  rw [← rightMappingSpaceHomEquiv_val, pointMappingMap_probe, ← Category.assoc,
    simplicialOvercategoryFiberHomEquiv_congr_hom, ← rightMappingSpaceHomEquiv_val,
    HigherToposTheory.rightMappingSpaceMap_homEquiv]

set_option backward.isDefEq.respectTransparency false in
private theorem coherentNerveRightMappingIso_congr {x x' y y' : ((N).obj C) _⦋0⦌}
    (hx : x = x') (hy : y = y') :
    (simplicialOvercategoryFiberCongr
      (congrArg (SSet.const (X := (Δ[0] : SSet.{u}))) hy)
      (congrArg (SSet.const (X := (Δ[0] : SSet.{u}))) hx)).hom ≫
        (coherentNerveRightMappingIso x' y').hom =
      (coherentNerveRightMappingIso x y).hom ≫ (QSing).map (eqToHom
        (congrArg₂ (fun a b : ((N).obj C) _⦋0⦌ ↦
          (coherentNerveVertexEquiv C a ⟶[SSet.{u}] coherentNerveVertexEquiv C b)) hx hy)) := by
  subst x' y'
  simp [simplicialOvercategoryFiberCongr]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem pointMappingIso_naturality (F : C ⟶ D) (a b : C) :
    pointMappingMap F a b ≫ (coherentNerveRightMappingIsoOfObjects (F.obj a) (F.obj b)).hom =
      (coherentNerveRightMappingIsoOfObjects a b).hom ≫ (QSing).map (F.map a b) := by
  let x := nerveVertex a
  let y := nerveVertex b
  let hX := Equiv.apply_symm_apply (coherentNerveVertexEquiv C) a
  let hY := Equiv.apply_symm_apply (coherentNerveVertexEquiv C) b
  let t : (coherentNerveVertexEquiv C x ⟶[SSet.{u}] coherentNerveVertexEquiv C y) ⟶
    (a ⟶[SSet.{u}] b) := eqToHom (congrArg₂ (fun i j : C ↦ (i ⟶[SSet.{u}] j)) hX hY)
  let hX' := Equiv.apply_symm_apply (coherentNerveVertexEquiv D) (F.obj a)
  let hY' := Equiv.apply_symm_apply (coherentNerveVertexEquiv D) (F.obj b)
  let t' : (coherentNerveVertexEquiv D (nerveVertex (F.obj a)) ⟶[SSet.{u}]
      coherentNerveVertexEquiv D (nerveVertex (F.obj b))) ⟶
    (F.obj a ⟶[SSet.{u}] F.obj b) :=
    eqToHom (congrArg₂ (fun i j : D ↦ (i ⟶[SSet.{u}] j)) hX' hY')
  rw [pointMappingMap_compare]
  change (_ ≫ _) ≫ (coherentNerveRightMappingIso _ _).hom ≫ (QSing).map t' =
    ((coherentNerveRightMappingIso x y).hom ≫ (QSing).map t) ≫ (QSing).map _
  simp only [Category.assoc]
  rw [reassoc_of% (coherentNerveRightMappingIso_congr (nerveVertex_map F a) (nerveVertex_map F b)),
    reassoc_of% (coherentNerveRightMappingIso_naturality x y F)]
  simp only [← CategoryTheory.Functor.map_comp]
  congr 2
  unfold homMap
  dsimp only [t, t']
  simp only [Category.assoc, eqToHom_trans]
  exact (enrichedFunctor_map_transport F hX hY).symm

set_option backward.isDefEq.respectTransparency false in
private theorem fiberChange_id_congr {X Y K : SSet.{u}} (p : X ⟶ Y)
    {r r' : K ⟶ X} {s s' : K ⟶ Y} {x x' : (Δ[0] : SSet.{u}) ⟶ X}
    {y y' : (Δ[0] : SSet.{u}) ⟶ Y}
    (hr : r = r') (hs : s = s') (hx : x = x') (hy : y = y')
    (h : 𝟙 K ≫ r ≫ p = s) (h' : 𝟙 K ≫ r' ≫ p = s')
    (q : x ≫ p = y) (q' : x' ≫ p = y') :
    (simplicialOvercategoryFiberCongr hr hx).hom ≫
        (simplicialOvercategoryFiberChange r' (𝟙 K) p h' x' ≫
          (simplicialOvercategoryFiberCongr rfl q').hom) =
      (simplicialOvercategoryFiberChange r (𝟙 K) p h x ≫
        (simplicialOvercategoryFiberCongr rfl q).hom) ≫
        (simplicialOvercategoryFiberCongr hs hy).hom := by
  subst r' s' x' y'
  simp [simplicialOvercategoryFiberCongr]

/-! ### The strict square at a nerve vertex -/

private abbrev nativeEdge (C : SmallSimplicialCategory.{u}) {b c : C}
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) := (coherentNerveEdgeOfPoint u).val

private abbrev nativeVertex (C : SmallSimplicialCategory.{u}) (a : C) :
    (Δ[0] : SSet.{u}) ⟶ (N).obj C := SSet.const (nerveVertex a)

private theorem nativeEdge_endpoint_image (F : C ⟶ D) (i : Fin 2) {b c d : C}
    {u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)}
    (h : stdSimplex.δ i ≫ nativeEdge C u = nativeVertex C d) :
    stdSimplex.δ i ≫ nativeEdge C u ≫ (N).map F = nativeVertex D (F.obj d) := by
  rw [← Category.assoc, h, nativeVertex, nerveVertex_const_map]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem pointMappingMap_raw (F : C ⟶ D) (a : C) (i : Fin 2) {b c d : C}
    {u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)}
    (h : stdSimplex.δ i ≫ nativeEdge C u = nativeVertex C d) :
    (simplicialOvercategoryFiberCongr h rfl).hom ≫ pointMappingMap F a d =
      restrictionFiberSquareRight (stdSimplex.δ i) ((N).map F) (nativeEdge C u) (nativeVertex C a) ≫
        (simplicialOvercategoryFiberCongr (nativeEdge_endpoint_image F i h)
          (nerveVertex_const_map F a)).hom := by
  simpa only [pointMappingMap, restrictionFiberSquareRight, simplicialOvercategoryFiberCongr,
    eqToIso_refl, Iso.refl_hom, Category.comp_id] using
    fiberChange_id_congr ((N).map F) h (nativeEdge_endpoint_image F i h) rfl
      (nerveVertex_const_map F a) (by rw [Category.id_comp, Category.assoc])
      (by rw [Category.id_comp, nerveVertex_const_map]) rfl (nerveVertex_const_map F a)

set_option backward.isDefEq.respectTransparency false in
private theorem pointConeMap_raw (F : C ⟶ D) (a : C) {b c : C}
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :
    pointConeMap F a u =
      restrictionFiberSquareLeft ((N).map F) (nativeEdge C u) (nativeVertex C a) ≫
        (simplicialOvercategoryFiberCongr (pointEdge_ambient F u) (nerveVertex_const_map F a)).hom := by
  simpa only [pointConeMap, restrictionFiberSquareLeft, simplicialOvercategoryFiberCongr,
    eqToIso_refl, Iso.refl_hom, Category.comp_id, Category.id_comp] using
    fiberChange_id_congr ((N).map F) rfl (pointEdge_ambient F u) rfl
      (nerveVertex_const_map F a) (Category.id_comp _)
      (by rw [Category.id_comp, pointEdge_ambient]) rfl (nerveVertex_const_map F a)

private abbrev upperSourceIso (a : C) {b c : C} (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :=
  simplicialOvercategoryFiberCongr (coherentNerveEdgeOfPoint_source u)
    (rfl : nativeVertex C a = nativeVertex C a)

private abbrev upperTargetIso (a : C) {b c : C} (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :=
  simplicialOvercategoryFiberCongr (coherentNerveEdgeOfPoint_target u)
    (rfl : nativeVertex C a = nativeVertex C a)

private abbrev lowerSourceIso (F : C ⟶ D) (a : C) {b c : C} (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :=
  simplicialOvercategoryFiberCongr
    (nativeEdge_endpoint_image F 1 (coherentNerveEdgeOfPoint_source u)) (nerveVertex_const_map F a)

private abbrev lowerTargetIso (F : C ⟶ D) (a : C) {b c : C} (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :=
  simplicialOvercategoryFiberCongr
    (nativeEdge_endpoint_image F 0 (coherentNerveEdgeOfPoint_target u)) (nerveVertex_const_map F a)

private abbrev lowerConeIso (F : C ⟶ D) (a : C) {b c : C} (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :=
  simplicialOvercategoryFiberCongr (pointEdge_ambient F u) (nerveVertex_const_map F a)

set_option backward.isDefEq.respectTransparency false in
private theorem upperRestriction_raw (a : C) (i : Fin 2) {b c d : C}
    {u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)}
    (h : stdSimplex.δ i ≫ nativeEdge C u = nativeVertex C d) :
    restrictionFiberSquareTop (stdSimplex.δ i) (nativeEdge C u) (nativeVertex C a) ≫
        (simplicialOvercategoryFiberCongr h rfl).hom =
      simplicialOvercategoryFiberRestrict (stdSimplex.δ i) h (nativeVertex C a) := by
  simpa only [restrictionFiberSquareTop, simplicialOvercategoryFiberCongr, eqToIso_refl,
    Iso.refl_hom, Category.id_comp] using
    (restriction_congr (stdSimplex.δ i) rfl h rfl rfl h).symm

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem lowerRestriction_raw (F : C ⟶ D) (a : C) (i : Fin 2) {b c d : C}
    {u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)}
    (h : stdSimplex.δ i ≫ nativeEdge C u = nativeVertex C d) :
    (lowerConeIso F a u).inv ≫
      (restrictionFiberSquareBottom (stdSimplex.δ i) ((N).map F) (nativeEdge C u) (nativeVertex C a) ≫
        (simplicialOvercategoryFiberCongr (nativeEdge_endpoint_image F i h)
          (nerveVertex_const_map F a)).hom) =
      simplicialOvercategoryFiberRestrict (stdSimplex.δ i)
        (show stdSimplex.δ i ≫ nativeEdge D (u ≫ F.map b c) = nativeVertex D (F.obj d) from
          (congrArg ((stdSimplex.δ i) ≫ ·) (pointEdge_ambient F u)).symm.trans
            (nativeEdge_endpoint_image F i h)) (nativeVertex D (F.obj a)) := by
  let ha := nativeEdge_endpoint_image F i h
  let hd := (congrArg ((stdSimplex.δ i) ≫ ·) (pointEdge_ambient F u)).symm.trans ha
  have H := restriction_congr (stdSimplex.δ i) (pointEdge_ambient F u) ha
    (nerveVertex_const_map F a) rfl hd
  change (lowerConeIso F a u).inv ≫ (_ ≫ _) = simplicialOvercategoryFiberRestrict _ hd _
  rw [← H, Iso.inv_hom_id_assoc]

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
private def nativeConeSections (F : C ⟶ D) (a : C) {b c : C}
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :
    CompatibleEdgeConeSections ((N).map F) (nativeEdge C u) (nativeVertex C a) where
  upper := (upperSourceIso a u).hom ≫ coneSection a u
  lower := (lowerSourceIso F a u).hom ≫ coneSection (F.obj a) (u ≫ F.map b c) ≫
    (lowerConeIso F a u).inv
  upper_section := by
    apply (cancel_mono (upperSourceIso a u).hom).1
    simp only [Category.assoc, Category.id_comp]
    rw [upperRestriction_raw]
    change (upperSourceIso a u).hom ≫ (coneSection a u ≫ coneRestrictSource a u) = _
    rw [coneSection_comp_source, Category.comp_id]
  lower_section := by
    apply (cancel_mono (lowerSourceIso F a u).hom).1
    simp only [Category.assoc, Category.id_comp]
    rw [lowerRestriction_raw F a 1 (coherentNerveEdgeOfPoint_source u)]
    change (lowerSourceIso F a u).hom ≫
      (coneSection (F.obj a) (u ≫ F.map b c) ≫ coneRestrictSource (F.obj a) (u ≫ F.map b c)) = _
    rw [coneSection_comp_source, Category.comp_id]
  naturality := by
    apply (cancel_mono (lowerConeIso F a u).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    change (upperSourceIso a u).hom ≫ coneSection a u ≫
        restrictionFiberSquareLeft ((N).map F) (nativeEdge C u) (nativeVertex C a) ≫
          (lowerConeIso F a u).hom =
      _ ≫ (lowerSourceIso F a u).hom ≫ coneSection (F.obj a) (u ≫ F.map b c)
    rw [← pointConeMap_raw F a u, coneSection_map F a u]
    have h := congrArg (· ≫ coneSection (F.obj a) (u ≫ F.map b c))
      (pointMappingMap_raw F a 1 (coherentNerveEdgeOfPoint_source u))
    simpa only [Category.assoc] using h

private theorem isHomotopyCartesian_iff_square_iso
    {P A B S P' A' B' S' : SSet.{u}}
    {top : P ⟶ A} {left : P ⟶ B} {right : A ⟶ S} {bottom : B ⟶ S}
    {top' : P' ⟶ A'} {left' : P' ⟶ B'} {right' : A' ⟶ S'} {bottom' : B' ⟶ S'}
    [P.KanComplex] [A.KanComplex] [B.KanComplex] [S.KanComplex]
    [P'.KanComplex] [A'.KanComplex] [B'.KanComplex] [S'.KanComplex] [Fibration right']
    (sq : CommSq top left right bottom) (sq' : CommSq top' left' right' bottom')
    (ip : P ≅ P') (ia : A ≅ A') (ib : B ≅ B') (iz : S ≅ S')
    (ht : top ≫ ia.hom = ip.hom ≫ top') (hl : left ≫ ib.hom = ip.hom ≫ left')
    (hr : right ≫ iz.hom = ia.hom ≫ right') (hb : bottom ≫ iz.hom = ib.hom ≫ bottom') :
    IsHomotopyCartesian top left right bottom ↔ IsHomotopyCartesian top' left' right' bottom' := by
  rw [isHomotopyCartesian_iff_of_kanCospan sq ia.hom ib.hom iz.hom hr.symm hb.symm
    (hasSimplicialHomotopyInverse_of_isIso _) (hasSimplicialHomotopyInverse_of_isIso _)
    (hasSimplicialHomotopyInverse_of_isIso _), isHomotopyCartesian_iff_of_fibration sq']
  let gap := pullback.lift top' left' sq'.w
  have hg : pullback.lift (f := right') (g := bottom') (top ≫ ia.hom) (left ≫ ib.hom)
      (by simp only [Category.assoc, ← hr, ← hb]; rw [← Category.assoc, sq.w, Category.assoc]) =
      ip.hom ≫ gap := by
    apply pullback.hom_ext
    · simpa [gap] using ht
    · simpa [gap] using hl
  rw [hg]
  have := kanFibration_pullback_snd right' bottom'
  have : (pullback right' bottom').KanComplex := isFibrant_of_fibration (pullback.snd right' bottom')
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan, ← isIso_toKanHomotopyCategory_map_iff_of_kan,
    CategoryTheory.Functor.map_comp, isIso_comp_left_iff]

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem nativeConeSquare_iff (F : C ⟶ D) (a : C) {b c : C}
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) [(a ⟶[SSet.{u}] b).KanComplex]
    [(a ⟶[SSet.{u}] c).KanComplex] [(F.obj a ⟶[SSet.{u}] F.obj b).KanComplex]
    [(F.obj a ⟶[SSet.{u}] F.obj c).KanComplex] [Fibration (F.map a c)]
    [((N).obj C).Quasicategory] [((N).obj D).Quasicategory] :
    let s := nativeConeSections F a u
    IsHomotopyCartesian s.upperPostcomp
      (restrictionFiberSquareRight (stdSimplex.δ 1) ((N).map F) (nativeEdge C u) (nativeVertex C a))
      (cartesianEdgeFiberSquareRight ((N).map F) (nativeEdge C u) (nativeVertex C a))
      s.lowerPostcomp ↔
    IsHomotopyCartesian (enrichedHomPostcompose a u) (F.map a b) (F.map a c)
      (enrichedHomPostcompose (F.obj a) (u ≫ F.map b c)) := by
  intro s
  let e00 := upperSourceIso a u ≪≫ coherentNerveRightMappingIsoOfObjects a b
  let e01 := upperTargetIso a u ≪≫ coherentNerveRightMappingIsoOfObjects a c
  let e10 := lowerSourceIso F a u ≪≫ coherentNerveRightMappingIsoOfObjects (F.obj a) (F.obj b)
  let e11 := lowerTargetIso F a u ≪≫ coherentNerveRightMappingIsoOfObjects (F.obj a) (F.obj c)
  have h00 := kanComplex_simplicialOvercategoryFiber (stdSimplex.δ 1 ≫ nativeEdge C u) (nativeVertex C a)
  have h01 := kanComplex_simplicialOvercategoryFiber (stdSimplex.δ 0 ≫ nativeEdge C u) (nativeVertex C a)
  have h10 := kanComplex_simplicialOvercategoryFiber
    (stdSimplex.δ 1 ≫ nativeEdge C u ≫ (N).map F) (nativeVertex C a ≫ (N).map F)
  have h11 := kanComplex_simplicialOvercategoryFiber
    (stdSimplex.δ 0 ≫ nativeEdge C u ≫ (N).map F) (nativeVertex C a ≫ (N).map F)
  have := kanComplex_rightMappingSingular_obj (a ⟶[SSet.{u}] b)
  have := kanComplex_rightMappingSingular_obj (a ⟶[SSet.{u}] c)
  have := kanComplex_rightMappingSingular_obj (F.obj a ⟶[SSet.{u}] F.obj b)
  have := kanComplex_rightMappingSingular_obj (F.obj a ⟶[SSet.{u}] F.obj c)
  have := fibration_rightMappingSingular_map (F.map a c)
  let sq := enrichedHomPostcompose_commSq F a u
  let qsq : CommSq ((QSing).map (enrichedHomPostcompose a u)) ((QSing).map (F.map a b))
      ((QSing).map (F.map a c)) ((QSing).map (enrichedHomPostcompose (F.obj a) (u ≫ F.map b c))) :=
    sq.map QSing
  refine (isHomotopyCartesian_iff_square_iso s.postcomp_commSq qsq e00 e01 e10 e11
    ?_ ?_ ?_ ?_).trans ?_
  · simp only [CompatibleEdgeConeSections.upperPostcomp, s, nativeConeSections, e00, e01,
      Iso.trans_hom, Category.assoc]
    change (upperSourceIso a u).hom ≫ coneSection a u ≫
        restrictionFiberSquareTop (stdSimplex.δ 0) (nativeEdge C u) (nativeVertex C a) ≫
          (upperTargetIso a u).hom ≫ _ = _
    rw [reassoc_of% (upperRestriction_raw a 0 (coherentNerveEdgeOfPoint_target u)),
      ← Category.assoc (coneSection a u), coneSectionPostcomp_compare]
  · simp only [e00, e10, Iso.trans_hom, Category.assoc]
    rw [← reassoc_of% (pointMappingMap_raw F a 1 (coherentNerveEdgeOfPoint_source u))]
    change (upperSourceIso a u).hom ≫
      (pointMappingMap F a b ≫ (coherentNerveRightMappingIsoOfObjects (F.obj a) (F.obj b)).hom) = _
    rw [pointMappingIso_naturality]
  · simp only [e01, e11, Iso.trans_hom, Category.assoc]
    change restrictionFiberSquareRight (stdSimplex.δ 0) ((N).map F) (nativeEdge C u) (nativeVertex C a) ≫
      (lowerTargetIso F a u).hom ≫ _ = _
    rw [← reassoc_of% (pointMappingMap_raw F a 0 (coherentNerveEdgeOfPoint_target u))]
    change (upperTargetIso a u).hom ≫
      (pointMappingMap F a c ≫ (coherentNerveRightMappingIsoOfObjects (F.obj a) (F.obj c)).hom) = _
    rw [pointMappingIso_naturality]
  · simp only [CompatibleEdgeConeSections.lowerPostcomp, s, nativeConeSections, e10, e11,
      Iso.trans_hom, Category.assoc]
    change (lowerSourceIso F a u).hom ≫ coneSection _ _ ≫ (lowerConeIso F a u).inv ≫
      restrictionFiberSquareBottom (stdSimplex.δ 0) ((N).map F) (nativeEdge C u) (nativeVertex C a) ≫
        (lowerTargetIso F a u).hom ≫ _ = _
    rw [reassoc_of% (lowerRestriction_raw F a 0 (coherentNerveEdgeOfPoint_target u)),
      ← Category.assoc (coneSection (F.obj a) (u ≫ F.map b c)), coneSectionPostcomp_compare]
  · exact isHomotopyCartesian_QSing_iff sq

/-! ### Cartesian edges and the native Hom square -/

private theorem nativeVertex_surjective (C : SmallSimplicialCategory.{u}) :
    Function.Surjective (nativeVertex C) := by
  intro x
  refine ⟨coherentNerveVertexEquiv C (SSet.yonedaEquiv x), SSet.yonedaEquiv.injective ?_⟩
  rw [nativeVertex, SSet.yonedaEquiv_const]
  exact (coherentNerveVertexEquiv C).symm_apply_apply _

/-- HTT Proposition 2.4.1.10 (1). A simplicial functor between locally Kan
simplicial categories that induces Kan fibrations on Homs gives an inner
fibration between quasicategories. -/
theorem simplicialNerveMap_innerFibration_between_quasicategories (F : C ⟶ D)
    (hC : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex)
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex)
    (hF : ∀ x y : C, Fibration (F.map x y)) :
    (simplicialNerveFunctor.obj C).Quasicategory ∧ (simplicialNerveFunctor.obj D).Quasicategory ∧
      SSet.InnerFibration (simplicialNerveFunctor.map F) :=
  ⟨@CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} C) _ _
      (fun x y ↦ hC (ForgetEnrichment.to SSet x) (ForgetEnrichment.to SSet y)),
    @CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} D) _ _
      (fun x y ↦ hD (ForgetEnrichment.to SSet x) (ForgetEnrichment.to SSet y)),
    simplicialNerveMap_innerFibration F hF⟩

/-- HTT Proposition 2.4.1.10 (2). The nerve edge of a given enriched arrow is
Cartesian exactly when its enriched postcomposition square is homotopy
Cartesian for every object of the source simplicial category. -/
theorem isPCartesianEdge_coherentNerveEdgeOfPoint_iff (F : C ⟶ D)
    (hC : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex)
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex)
    (hF : ∀ x y : C, Fibration (F.map x y))
    {b c : C} (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :
    @IsPCartesianEdge _ _ (simplicialNerveFunctor.map F) (simplicialNerveMap_innerFibration F hF)
      (coherentNerveEdgeOfPoint u).val ↔
      ∀ a : C, IsHomotopyCartesian (enrichedHomPostcompose a u) (F.map a b) (F.map a c)
        (enrichedHomPostcompose (F.obj a) (u ≫ F.map b c)) := by
  obtain ⟨hN, hN', hp⟩ := simplicialNerveMap_innerFibration_between_quasicategories F hC hD hF
  let := hN
  let := hN'
  let := hp
  rw [isPCartesianEdge_iff_isHomotopyCartesian_cartesianEdgeFiberSquare]
  have criterion (a : C) :
      IsHomotopyCartesian
        (cartesianEdgeFiberSquareTop (nativeEdge C u) (nativeVertex C a))
        (cartesianEdgeFiberSquareLeft ((N).map F) (nativeEdge C u) (nativeVertex C a))
        (cartesianEdgeFiberSquareRight ((N).map F) (nativeEdge C u) (nativeVertex C a))
        (cartesianEdgeFiberSquareBottom ((N).map F) (nativeEdge C u) (nativeVertex C a)) ↔
      IsHomotopyCartesian (enrichedHomPostcompose a u) (F.map a b) (F.map a c)
        (enrichedHomPostcompose (F.obj a) (u ≫ F.map b c)) := by
    let := hC a b
    let := hC a c
    let := hD (F.obj a) (F.obj b)
    let := hD (F.obj a) (F.obj c)
    let := hF a c
    exact (nativeConeSections F a u).isHomotopyCartesian_iff_edgeFiberSquare.symm.trans
      (nativeConeSquare_iff F a u)
  refine ⟨fun H a ↦ (criterion a).1 (H (nativeVertex C a)), ?_⟩
  intro H x
  obtain ⟨a, rfl⟩ := nativeVertex_surjective C x
  exact (criterion a).2 (H a)

end

end HigherToposTheory
