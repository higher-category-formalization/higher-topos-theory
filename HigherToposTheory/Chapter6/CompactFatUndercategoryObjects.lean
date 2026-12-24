module

public import HigherToposTheory.Chapter4.FatUndercategory
public import HigherToposTheory.Chapter5.AdjointCompactObjects
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.LeftFibrationColimitCones
import HigherToposTheory.Chapter4.FatSliceEndpointPullbacks
import all HigherToposTheory.Chapter4.FatSliceEndpointPullbacks
import HigherToposTheory.Chapter5.CompactDiagramObjectsRelative
import all HigherToposTheory.Chapter5.DiagonalCofinal
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter5.FilteredLeftFibrationSquares
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter6.RelativelyCompactFilteredApex

/-!
# Compact objects of fat undercategories

[HTT Lemma 5.4.5.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=459)
(April 9, 2017, printed p. 441) on the fat undercategory `C^{p/}` of HTT §4.2.1.

Let `C` have small `κ`-filtered colimits, let `K` be a `κ`-small simplicial set, and let
`p : K ⟶ C` have `κ`-compact values.

* `isKappaCompactObject_fatUndercategory`: an object of `C^{p/}` with `κ`-compact image in `C` is
  `κ`-compact.
* `exists_edge_from_stage_fatUndercategory`: if the image of an object `x` of `C^{p/}` is the apex
  of a small `κ`-filtered colimit cone `c` in `C`, then some leg of `c` lifts to an arrow of
  `C^{p/}` with target `x`. So the structure maps from `p` already exist at a stage of `c`.
* `HasSmallKappaFilteredColimits.of_isLeftFibration`: the source of a left fibration has the small
  `κ`-filtered colimits of its target.

The proof presents `C^{p/}` as the pullback of the restriction `C^(K × Δ¹) ⟶ C^(K ⨿ K)` to both ends
along `c ↦ (p, c)`, as in the printed argument. The constant right end, which is missing from the
printed square, is part of the pullback condition. For the second statement, the cylinder
`K × Δ¹ ⟶ C` given by `x` is an arrow in `C^K` from the compact object `p` to the constant diagram
at the apex of `c`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

variable {K C : SSet.{u}}

/-! ### Both ends of a cylinder as one restriction -/

private abbrev cylinderEnds (K : SSet.{u}) : K ⨿ K ⟶ K ⊗ Δ[1] :=
  coprod.desc SSet.ι₀ SSet.ι₁

private theorem diagramRestriction_hom_ext {T : SSet.{u}} {f g : T ⟶ (ihom (K ⨿ K)).obj C}
    (h₀ : f ≫ (pre coprod.inl).app C = g ≫ (pre coprod.inl).app C)
    (h₁ : f ≫ (pre coprod.inr).app C = g ≫ (pre coprod.inr).app C) : f = g := by
  let hL := isLimit_diagramCategories_of_isColimit (coprodIsCoprod K K) C
  apply hL.hom_ext
  rintro ⟨⟨⟨⟩⟩⟩
  · exact h₀
  · exact h₁

private theorem mono_cylinderEnds : Mono (cylinderEnds K) :=
  mono_coprod_desc_const_endpoints K Δ[1] fun h ↦ by
    simpa using stdSimplex.obj₀Equiv.symm.injective h

/-- The pair `(p, const_c)` as one diagram on `K ⨿ K`. -/
private def endValues (p : K ⟶ C) : C ⟶ (ihom (K ⨿ K)).obj C :=
  curry ((β_ (K ⨿ K) C).hom ≫ uncurry (coprod.desc (curry (snd C K ≫ p)) (curry (fst C K))))

private theorem endValues_inl (p : K ⟶ C) :
    endValues p ≫ (pre coprod.inl).app C = curry (fst K C ≫ p) := by
  apply uncurry_injective
  rw [uncurry_pre_app, endValues, uncurry_curry, uncurry_curry,
    BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left, coprod.inl_desc,
    uncurry_curry]
  simp

private theorem endValues_inr (p : K ⟶ C) :
    endValues p ≫ (pre coprod.inr).app C = curry (snd K C) := by
  apply uncurry_injective
  rw [uncurry_pre_app, endValues, uncurry_curry, uncurry_curry,
    BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left, coprod.inr_desc,
    uncurry_curry]
  simp

private theorem isPullback_cylinderEnds (p : K ⟶ C) :
    IsPullback (fatUndercategoryCylinder p) (fatUndercategoryProjection p)
      ((pre (cylinderEnds K)).app C) (endValues p) := by
  let sq := isPullback_fatUndercategoryEndpoints p
  let m : (ihom (K ⨿ K)).obj C ⟶ (ihom K).obj C ⊗ (ihom K).obj C :=
    lift ((pre coprod.inl).app C) ((pre coprod.inr).app C)
  have hp : (pre (cylinderEnds K)).app C ≫ m = fatSliceEndpointRestrictions K C := by
    dsimp only [m, fatSliceEndpointRestrictions]
    rw [CartesianMonoidalCategory.comp_lift, ← NatTrans.comp_app, ← NatTrans.comp_app,
      ← pre_map, ← pre_map, coprod.inl_desc, coprod.inr_desc]
  have hq : endValues p ≫ m = fatUndercategoryEndpointValues p := by
    dsimp only [m, fatUndercategoryEndpointValues]
    rw [CartesianMonoidalCategory.comp_lift, endValues_inl, endValues_inr]
  have hm : Mono m := ⟨fun f g h ↦ by
    apply diagramRestriction_hom_ext
    · simpa [m] using congrArg (· ≫ fst _ _) h
    · simpa [m] using congrArg (· ≫ snd _ _) h⟩
  rw [← hp, ← hq] at sq
  exact ⟨⟨(cancel_mono m).1 (by simpa only [Category.assoc] using sq.w.symm)⟩,
    ⟨PullbackCone.IsLimit.mk _ (fun s ↦ sq.lift s.snd s.fst (by
        rw [← Category.assoc, ← Category.assoc, s.condition]))
      (fun s ↦ sq.lift_snd _ _ _) (fun s ↦ sq.lift_fst _ _ _)
      (fun s l h₁ h₂ ↦ sq.hom_ext (by rw [sq.lift_fst, h₂]) (by rw [sq.lift_snd, h₁]))⟩⟩

private theorem cylinder_start (p : K ⟶ C) :
    fatUndercategoryCylinder p ≫ (pre SSet.ι₀).app C =
      fatUndercategoryProjection p ≫ curry (fst K C ≫ p) := by
  have h := congrArg (· ≫ fst _ _) (isPullback_fatUndercategoryEndpoints p).w
  simpa [fatSliceEndpointRestrictions, fatUndercategoryEndpointValues] using h.symm

private theorem cylinder_end (p : K ⟶ C) :
    fatUndercategoryCylinder p ≫ (pre SSet.ι₁).app C =
      fatUndercategoryProjection p ≫ curry (snd K C) := by
  have h := congrArg (· ≫ snd _ _) (isPullback_fatUndercategoryEndpoints p).w
  simpa [fatSliceEndpointRestrictions, fatUndercategoryEndpointValues] using h.symm

private theorem restriction_eval {A B : SSet.{u}} (i : A ⟶ B) (x : A _⦋0⦌) :
    (pre i).app C ≫ evalAtVertex x C = evalAtVertex (i.app _ x) C := by
  rw [comp_evalAtVertex, uncurry_pre, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight,
    SSet.const_comp]
  rfl

private theorem constantDiagram_eval (x : K _⦋0⦌) :
    curry (snd K C) ≫ evalAtVertex x C = 𝟙 C := by
  rw [comp_evalAtVertex, uncurry_curry, CartesianMonoidalCategory.lift_snd]

private theorem fixedDiagram_eval (p : K ⟶ C) (x : K _⦋0⦌) :
    curry (fst K C ≫ p) ≫ evalAtVertex x C = SSet.const (p.app _ x) := by
  rw [comp_evalAtVertex, uncurry_curry, CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp]

private theorem cylinder_vertex (z : (K ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
    (∃ x : K _⦋0⦌, SSet.ι₀.app _ x = z) ∨ ∃ x : K _⦋0⦌, SSet.ι₁.app _ x = z := by
  rcases z with ⟨x, t⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  fin_cases i
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr ⟨x, rfl⟩

/-- Constant diagrams preserve small filtered colimits. -/
private theorem isColimitDiagram_constantDiagram [C.Quasicategory] {L : SSet.{u}}
    (c : simplicialRightCone L ⟶ C) (hc : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ curry (snd K C)) := by
  have h (x : K _⦋0⦌) : (c ≫ curry (snd K C)) ≫ evalAtVertex x C = c := by
    rw [Category.assoc, constantDiagram_eval, Category.comp_id]
  have h' (x : K _⦋0⦌) : IsColimitDiagram ((c ≫ curry (snd K C)) ≫ evalAtVertex x C) :=
    (h x).symm ▸ hc
  exact (isColimitDiagram_functorSimplicialSet_iff _
    (fun x ↦ ⟨_, (Category.assoc _ _ _).symm, h' x⟩)).2 h'

private theorem isColimitDiagram_cylinder [C.Quasicategory] (p : K ⟶ C) {L : SSet.{u}}
    (hL : IsWeaklyContractible L) (c : simplicialRightCone L ⟶ fatUndercategory p)
    (hc : IsColimitDiagram (c ≫ fatUndercategoryProjection p)) :
    IsColimitDiagram (c ≫ fatUndercategoryCylinder p) := by
  have h (z : (K ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
      IsColimitDiagram ((c ≫ fatUndercategoryCylinder p) ≫ evalAtVertex z C) := by
    obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := cylinder_vertex z
    · have e : (c ≫ fatUndercategoryCylinder p) ≫ evalAtVertex (SSet.ι₀.app _ x) C =
          SSet.const (p.app _ x) := by
        rw [← restriction_eval, Category.assoc, ← Category.assoc (fatUndercategoryCylinder p),
          cylinder_start, Category.assoc, fixedDiagram_eval, SSet.comp_const, SSet.comp_const]
      exact e ▸ isColimitDiagram_const_of_isWeaklyContractible hL _
    · have e : (c ≫ fatUndercategoryCylinder p) ≫ evalAtVertex (SSet.ι₁.app _ x) C =
          c ≫ fatUndercategoryProjection p := by
        rw [← restriction_eval, Category.assoc, ← Category.assoc (fatUndercategoryCylinder p),
          cylinder_end, Category.assoc, constantDiagram_eval, Category.comp_id]
      exact e ▸ hc
  exact (isColimitDiagram_functorSimplicialSet_iff _
    (fun z ↦ ⟨_, (Category.assoc _ _ _).symm, h z⟩)).2 h

/-- A vertex of a functor quasicategory over a small shape is compact when its values are. -/
private theorem isKappaCompactObject_of_values {κ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) {B : SSet.{u}} (hB : HasCardinalLT B.N κ)
    (q : (Δ[0] : SSet.{u}) ⟶ (ihom B).obj C)
    (hq : ∀ x : B _⦋0⦌,
      IsKappaCompactObject.{u, v, w} κ (SSet.yonedaEquiv (q ≫ evalAtVertex x C))) :
    IsKappaCompactObject.{u, v, w} κ (SSet.yonedaEquiv q) := by
  let r : B ⟶ C := lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B) ≫ uncurry q
  have hr : diagramPoint r = q := by
    apply uncurry_injective
    rw [uncurry_curry, ← Category.assoc]
    have e : fst B (Δ[0] : SSet.{u}) ≫ lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B) = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [e, Category.id_comp]
  have hv (x : B _⦋0⦌) : SSet.yonedaEquiv (q ≫ evalAtVertex x C) = r.app (op ⦋0⦌) x := by
    rw [← hr, comp_evalAtVertex, uncurry_curry, CartesianMonoidalCategory.lift_fst_assoc,
      SSet.const_comp, SSet.yonedaEquiv_const]
  rw [← hr, diagramPoint_eq_functionSpaceDiagramPoint]
  exact isSmallKappaCompact_diagramPoint_of_vertexwise hC hB r fun x ↦ hv x ▸ hq x

/-- The source of a left fibration has the small filtered colimits of its target. -/
theorem HasSmallKappaFilteredColimits.of_isLeftFibration {E : SSet.{u}} {κ : Cardinal.{v}}
    {π : E ⟶ C} (hπ : IsLeftFibration π) (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) :
    HasSmallKappaFilteredColimits.{u, v, w} E κ := by
  let : C.Quasicategory := hC.quasicategory
  let : InnerFibration π := ⟨fun _ _ _ ⟨i, _, hi⟩ ↦ hπ _ i hi⟩
  refine ⟨quasicategory_of_innerFibration π, hC.isRegular, fun hL t ↦ ?_⟩
  obtain ⟨c, hct, hc⟩ := hC.exists_colimit hL (t ≫ π)
  obtain ⟨d, hd, _, hd'⟩ := exists_colimitDiagram_lift_of_isLeftFibration π hπ
    hL.isWeaklyContractible t c hct hc
  exact ⟨d, hd, hd'⟩

/-- **HTT Lemma 5.4.5.13** for the fat undercategory. Let `C` have small `κ`-filtered colimits, let
`K` be `κ`-small, and let `p : K ⟶ C` have `κ`-compact values. Then an object of `C^{p/}` whose
image in `C` is `κ`-compact is `κ`-compact. -/
theorem isKappaCompactObject_fatUndercategory {κ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) (hK : HasCardinalLT K.N κ) (p : K ⟶ C)
    (hp : ∀ k : K _⦋0⦌, IsKappaCompactObject.{u, v, w} κ (p.app (op ⦋0⦌) k))
    (x : (fatUndercategory p) _⦋0⦌)
    (hx : IsKappaCompactObject.{u, v, w} κ ((fatUndercategoryProjection p).app (op ⦋0⦌) x)) :
    IsKappaCompactObject.{u, v, w} κ x := by
  let : C.Quasicategory := hC.quasicategory
  have hπ := isLeftFibration_fatUndercategoryProjection p
  have hF : HasSmallKappaFilteredColimits.{u, v, w} (fatUndercategory p) κ :=
    hC.of_isLeftFibration hπ
  let : (fatUndercategory p).Quasicategory := hF.quasicategory
  let : ((ihom (K ⊗ Δ[1])).obj C).Quasicategory := quasicategory_ihom _ _
  let : ((ihom (K ⨿ K)).obj C).Quasicategory := quasicategory_ihom _ _
  let x' : (Δ[0] : SSet.{u}) ⟶ fatUndercategory p := SSet.yonedaEquiv.symm x
  have hx' : IsKappaCompactObject.{u, v, w} κ
      (SSet.yonedaEquiv (x' ≫ fatUndercategoryProjection p)) := by
    rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hcyl (z : (K ⊗ Δ[1] : SSet.{u}) _⦋0⦌) : IsKappaCompactObject.{u, v, w} κ
      (SSet.yonedaEquiv ((x' ≫ fatUndercategoryCylinder p) ≫ evalAtVertex z C)) := by
    obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := cylinder_vertex z
    · rw [← restriction_eval, Category.assoc, ← Category.assoc (fatUndercategoryCylinder p),
        cylinder_start, Category.assoc, fixedDiagram_eval, SSet.comp_const, SSet.comp_const,
        SSet.yonedaEquiv_const]
      exact hp k
    · rw [← restriction_eval, Category.assoc, ← Category.assoc (fatUndercategoryCylinder p),
        cylinder_end, Category.assoc, constantDiagram_eval, Category.comp_id]
      exact hx'
  have hends (z : (K ⨿ K : SSet.{u}) _⦋0⦌) : IsKappaCompactObject.{u, v, w} κ (SSet.yonedaEquiv
      (((x' ≫ fatUndercategoryCylinder p) ≫ (pre (cylinderEnds K)).app C) ≫ evalAtVertex z C)) := by
    rw [Category.assoc _ _ (evalAtVertex z C), restriction_eval]
    exact hcyl _
  have : Mono (cylinderEnds K) := mono_cylinderEnds
  rw [← Equiv.apply_symm_apply SSet.yonedaEquiv x]
  apply (isKappaCompactObject_iff_corepresentingSpaces hF _).2
  intro L _ hL c hc
  apply (isColimitDiagram_corepresentingSpaces_iff _ _).2
  have hcπ : IsColimitDiagram (c ≫ fatUndercategoryProjection p) :=
    (isColimitDiagram_iff_comp_of_isLeftFibration _ hπ hL.isWeaklyContractible c).1 hc
  have hcA := isColimitDiagram_cylinder p hL.isWeaklyContractible c hcπ
  have hK₁ : HasCardinalLT (K ⊗ Δ[1] : SSet.{u}).N κ :=
    diagonalCofinal_hasCardinalLT_nonDegenerate_tensor hC.isRegular hK
      (hasCardinalLT_of_finite _ κ hC.isRegular.aleph0_le)
  have hK₂ : HasCardinalLT (K ⨿ K : SSet.{u}).N κ := IsKappaSmall.of_mono hK₁ (cylinderEnds K)
  have sq := isPullback_cylinderEnds p
  apply geometric_corepresenting_of_isPullback sq
    (categoricalFibrations_diagramRestriction (cylinderEnds K)) hL
  · exact (isColimitDiagram_corepresentingSpaces_iff _ _).1
      ((isKappaCompactObject_iff_corepresentingSpaces (hC.diagramCategory _) _).1
        (isKappaCompactObject_of_values hC hK₁ _ hcyl) hL _ hcA)
  · exact (isColimitDiagram_corepresentingSpaces_iff _ _).1
      ((isKappaCompactObject_iff_corepresentingSpaces hC _).1 hx' hL _ hcπ)
  · rw [Category.assoc, Category.assoc, ← sq.w, ← Category.assoc, ← Category.assoc]
    exact (isColimitDiagram_corepresentingSpaces_iff _ _).1
      ((isKappaCompactObject_iff_corepresentingSpaces (hC.diagramCategory _) _).1
        (isKappaCompactObject_of_values hC hK₂ _ hends) hL _
        (isColimitDiagram_diagramRestriction (cylinderEnds K) _ hcA fun f ↦ hC.exists_colimit hL f))

/-! ### Factorization through a stage -/

/-- Transpose a cylinder in a functor quasicategory. -/
private def cylinderTransposition {S : SSet.{u}} (M : Δ[1] ⊗ S ⟶ (ihom K).obj C) :
    S ⟶ (ihom (K ⊗ Δ[1])).obj C :=
  curry ((α_ K Δ[1] S).hom ≫ uncurry M)

private theorem comp_cylinderTransposition {S T : SSet.{u}} (f : T ⟶ S)
    (M : Δ[1] ⊗ S ⟶ (ihom K).obj C) :
    f ≫ cylinderTransposition M = cylinderTransposition (Δ[1] ◁ f ≫ M) := by
  apply uncurry_injective
  rw [cylinderTransposition, cylinderTransposition, uncurry_natural_left, uncurry_curry,
    uncurry_curry, uncurry_natural_left]
  simp

private theorem cylinderTransposition_surjective {S : SSet.{u}}
    (f : S ⟶ (ihom (K ⊗ Δ[1])).obj C) : ∃ M, cylinderTransposition M = f :=
  ⟨curry ((α_ K Δ[1] S).inv ≫ uncurry f), by
    rw [cylinderTransposition, uncurry_curry, Iso.hom_inv_id_assoc, curry_uncurry]⟩

private theorem cylinderTransposition_restrict {S : SSet.{u}} (M : Δ[1] ⊗ S ⟶ (ihom K).obj C)
    (t : (Δ[1] : SSet.{u}) _⦋0⦌) :
    cylinderTransposition M ≫ (pre (lift (𝟙 K) (SSet.const t))).app C =
      lift (SSet.const t) (𝟙 S) ≫ M := by
  apply uncurry_injective
  rw [uncurry_pre_app, cylinderTransposition, uncurry_curry, uncurry_natural_left,
    ← Category.assoc]
  congr 1

/-- The map `Δ¹ × Δ¹ ⟶ Δ²` collapsing the edge `{0} × Δ¹` to the initial vertex. -/
private def collapseSquare : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] where
  app d := TypeCat.ofHom fun x ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    { toFun i := if (stdSimplex.objEquiv x.1).toOrderHom i = 0 then 0 else
        ((stdSimplex.objEquiv x.2).toOrderHom i).succ
      monotone' i j h := by
        have h₁ := (stdSimplex.objEquiv x.1).toOrderHom.monotone h
        have h₂ := (stdSimplex.objEquiv x.2).toOrderHom.monotone h
        dsimp only
        split_ifs with hi hj
        · exact le_rfl
        · exact Fin.zero_le _
        · rename_i hj
          rw [hj] at h₁
          exact absurd (le_antisymm h₁ (Fin.zero_le _)) hi
        · exact Fin.succ_le_succ_iff.2 h₂ })
  naturality _ _ _ := rfl

private theorem collapseSquare_zero :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) ≫
      collapseSquare = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  ext i; fin_cases i <;> rfl

private theorem collapseSquare_one :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) ≫
      collapseSquare = stdSimplex.δ (0 : Fin 3) := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  ext i; fin_cases i <;> rfl

private theorem collapseSquare_end :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
      collapseSquare = stdSimplex.δ (1 : Fin 3) := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  ext i; fin_cases i <;> rfl

private theorem targetVertex_filteredConeLeg {L : SSet.{u}} (c : simplicialRightCone L ⟶ C)
    (l : L _⦋0⦌) : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv ≫
      simplicialRightConeFunctor.map (SSet.const l) ≫ c = simplicialRightConePoint.app L ≫ c := by
  have h₁ : SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
    apply (Iso.comp_inv_eq _).2
    rw [simplicialJoinStdIso_inr]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.objEquiv.injective
    ext i; fin_cases i; rfl
  have h₂ : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫
      simplicialRightConeFunctor.map (SSet.const l) = simplicialRightConePoint.app L :=
    (simplicialJoinInr_naturality (SSet.const l) (𝟙 (Δ[0] : SSet.{u}))).trans
      (Category.id_comp _)
  rw [stdSimplex.δ_zero_eq_const, ← Category.assoc, h₁]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) h₂)

/-- Let `K` be `κ`-small, let `p : K ⟶ C` have `κ`-compact values, and let `c` be a small
`κ`-filtered colimit cone in `C`. For every object `x` of `C^{p/}` over the apex of `c` there are a
vertex `l` of the shape of `c` and an arrow of `C^{p/}` with target `x` over the leg of `c` at
`l`. -/
theorem exists_edge_from_stage_fatUndercategory {κ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) (hK : HasCardinalLT K.N κ) (p : K ⟶ C)
    (hp : ∀ k : K _⦋0⦌, IsKappaCompactObject.{u, v, w} κ (p.app (op ⦋0⦌) k))
    {L : SSet.{u}} [FunctorToTypes.Small.{w} L] (hL : IsKappaFiltered L κ)
    (c : simplicialRightCone L ⟶ C) (hc : IsColimitDiagram c)
    (x : (Δ[0] : SSet.{u}) ⟶ fatUndercategory p)
    (hx : x ≫ fatUndercategoryProjection p = simplicialRightConePoint.app L ≫ c) :
    ∃ (l : L _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ fatUndercategory p),
      stdSimplex.δ (0 : Fin 2) ≫ e = x ∧
      e ≫ fatUndercategoryProjection p =
        (simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const l) ≫ c := by
  let : C.Quasicategory := hC.quasicategory
  let X := (ihom K).obj C
  let : X.Quasicategory := quasicategory_ihom _ _
  let const : C ⟶ X := curry (snd K C)
  let c' : simplicialRightCone L ⟶ X := c ≫ const
  obtain ⟨M, hM⟩ := cylinderTransposition_surjective (x ≫ fatUndercategoryCylinder p)
  let t : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  let G : (Δ[1] : SSet.{u}) ⟶ X := lift (𝟙 _) t ≫ M
  have hG (i : Fin 2) (v : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (hv : v = SSet.const (stdSimplex.obj₀Equiv.symm i)) :
      v ≫ G = (x ≫ fatUndercategoryCylinder p) ≫
        (pre (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)))).app C := by
    rw [← hM, cylinderTransposition_restrict, ← hv, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hG₀ : stdSimplex.δ (1 : Fin 2) ≫ G = diagramPoint p := by
    rw [hG 0 _ stdSimplex.δ_one_eq_const, Category.assoc]
    refine (congrArg (x ≫ ·) (cylinder_start p)).trans ?_
    rw [← Category.assoc]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry]
    simp
  have hG₁ : stdSimplex.δ (0 : Fin 2) ≫ G = simplicialRightConePoint.app L ≫ c' := by
    rw [hG 1 _ stdSimplex.δ_zero_eq_const, Category.assoc]
    refine (congrArg (x ≫ ·) (cylinder_end p)).trans ?_
    rw [← Category.assoc, hx, Category.assoc]
  let y : X _⦋0⦌ := SSet.yonedaEquiv (simplicialRightConePoint.app L ≫ c')
  have hy : simplicialRightConePoint.app L ≫ c' = SSet.const y :=
    (Equiv.symm_apply_apply _ _).symm.trans (SSet.yonedaEquiv_symm_zero y)
  let g : X.Edge (SSet.yonedaEquiv (diagramPoint p)) y := Edge.mk (SSet.yonedaEquiv G)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hG₀]) (by rw [← stdSimplex.yonedaEquiv_δ_comp, hG₁])
  have hpX : IsKappaCompactObject.{u, v, w} κ (SSet.yonedaEquiv (diagramPoint p)) := by
    rw [diagramPoint_eq_functionSpaceDiagramPoint]
    exact isSmallKappaCompact_diagramPoint_of_vertexwise hC hK p hp
  obtain ⟨l, T, hT₀, hT₁⟩ := hpX.exists_triangle_along_filteredConeLeg hL c'
    (isColimitDiagram_constantDiagram c hc) hy g
  have hT₁' : stdSimplex.δ (1 : Fin 3) ≫ T = G := hT₁.trans (Equiv.symm_apply_apply _ _)
  let leg : (Δ[1] : SSet.{u}) ⟶ C :=
    (simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const l) ≫ c
  let E := cylinderTransposition (collapseSquare ≫ T)
  have hT₀' : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) : (Δ[1] : SSet.{u}) ⟶ _) ≫ T =
      t ≫ diagramPoint p := by
    rw [← hG₀, ← hT₁', ← Category.assoc, ← Category.assoc]
    congr 1
  have hE₀ : E ≫ (pre SSet.ι₀).app C = leg ≫ curry (fst K C ≫ p) := by
    refine (cylinderTransposition_restrict _ _).trans ?_
    rw [← Category.assoc, collapseSquare_zero, hT₀']
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry]
    simp
  have hE₁ : E ≫ (pre SSet.ι₁).app C = leg ≫ curry (snd K C) := by
    refine (cylinderTransposition_restrict _ _).trans ?_
    rw [← Category.assoc, collapseSquare_one, hT₀]
    exact congrArg (_ ≫ ·) (Category.assoc _ _ _).symm
  have sq := isPullback_fatUndercategoryEndpoints p
  have w : leg ≫ fatUndercategoryEndpointValues p = E ≫ fatSliceEndpointRestrictions K C := by
    dsimp only [fatUndercategoryEndpointValues, fatSliceEndpointRestrictions]
    rw [CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.comp_lift, hE₀, hE₁]
  refine ⟨l, sq.lift leg E w, ?_, sq.lift_fst _ _ _⟩
  apply sq.hom_ext
  · rw [Category.assoc, sq.lift_fst, hx]
    exact targetVertex_filteredConeLeg c l
  · rw [Category.assoc, sq.lift_snd, comp_cylinderTransposition, ← hM]
    congr 1
    have e₁ : (Δ[1] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 2) =
        fst _ _ ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · rw [CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc,
          CartesianMonoidalCategory.lift_snd, SSet.comp_const, stdSimplex.δ_zero_eq_const,
          SSet.comp_const]
    have e₂ : fst (Δ[1] : SSet.{u}) Δ[0] ≫ lift (𝟙 _) t = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [e₁, Category.assoc, ← Category.assoc (lift _ _), collapseSquare_end, hT₁',
      ← Category.assoc, e₂, Category.id_comp]

end

end HigherToposTheory
