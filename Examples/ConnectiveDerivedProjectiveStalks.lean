module

import HigherToposTheory.Chapter5.ConnectiveDerivedProjectiveStalks
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Data.ZMod.Basic

/-!
# Examples for connective derived projective stalks and reduced-sphere receivers

Discriminating witnesses and negative controls for
`HigherToposTheory.Chapter5.ConnectiveDerivedProjectiveStalks` (toward HTT Example 5.5.8.21,
Hub #4077 / #4688):

1. **Moving `Δ[1]` parameter faces** (`testFace`, `distinctTestFaces`, adapted from `@Yonoha`
   [Hub #4077#issuecomment-8031675361](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4077#issuecomment-8031675361)):
   on the standard 1-simplex `Δ[1]` in `Type 0`, `constantStalkFromDegree` reconstructs
   `testEdgeFamily`, whose two vertex restrictions along `SimplexCategory.const ⦋0⦌ ⦋1⦌ 0` and
   `1` evaluate to distinct indices `0 ≠ 1`.
2. **Moving circle degeneracy tags & module-level splitting** (`circleDegTag_ne`,
   `circleDegTag_image`, adapted from `@Yonoha`
   [Hub #4077#issuecomment-8044182406](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4077#issuecomment-8044182406)):
   the two degree-two degeneracy tags `σ₀`, `σ₁` of the circle (`n = 1`) are distinct, the
   central element `3` in `B ℤ 1 1` is nonzero, and both `ReducedSphereModule.combinedDeg_split`
   and `reducedSphereJointDeg_isSplitEpi` split degreewise above degree `1`.
3. **Locally Kan `Γ(ℤ[1])` & collapse quasi-isomorphism**:
   `reducedSphereCopower 1 (AddCommGrpCat.of ℤ)` is naturally isomorphic to `Γ(ℤ[1])`
   (`reducedSphereCopowerIsoDoldKanGamma`), `mapping (const ℤ) (reducedSphereCopower 1 ℤ)` is a
   `SSet.KanComplex` isomorphic to `degreeHom ℤ (reducedSphereCopower 1 ℤ)` (`stalkMappingIso`),
   and `collapse Δ[1] _` / `vertexSection ⦋1⦌ 0 _` are normalized quasi-isomorphisms.
4. **Unconditional `Ext¹` positive & negative controls** (adapted from `@Yonoha`
   [Hub #4077#issuecomment-8037977066](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4077#issuecomment-8037977066)
   §3):
   - For the projective group `ℤ`, `subsingleton_ext_succ_of_projective` gives
     `Subsingleton (Abelian.Ext.{0} (AddCommGrpCat.of ℤ) (AddCommGrpCat.of (ZMod 2)) 1)` and
     `quasiIso_normalizedMooreComplex_preadditiveCoyoneda_map` preserves normalized
     quasi-isomorphisms.
   - For the non-split short exact sequence `0 → ℤ/2 → ℤ/4 → ℤ/2 → 0`, its `extClass` is
     nonzero (`zmodTwoExtension_extClass_ne_zero`), yielding
     `¬ Subsingleton (Abelian.Ext.{0} (AddCommGrpCat.of (ZMod 2)) (AddCommGrpCat.of (ZMod 2)) 1)`
     and `¬ Projective (AddCommGrpCat.of (ZMod 2))` via
     `projective_iff_forall_subsingleton_ext_one_standard`.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicTopology
open HigherToposTheory.ConnectiveDerivedProjectiveStalks
open scoped Simplicial

namespace HigherToposTheory.Examples.ConnectiveDerivedProjectiveStalks

/-! ### 1. Moving `Δ[1]` parameter faces -/

/-- The identity 1-simplex of `Δ[1]` viewed as a morphism `PUnit ⟶ Δ[1]_1`. -/
noncomputable def testEdge : PUnit ⟶ (SSet.stdSimplex.{0}.obj ⦋1⦌).obj (op ⦋1⦌) :=
  ↾fun _ => SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)

/-- The reconstructed family `tensor Δ[1] (const PUnit) ⟶ Δ[1]`. -/
noncomputable def testEdgeFamily :
    tensor (SSet.stdSimplex.{0}.obj ⦋1⦌) ((Functor.const SimplexCategoryᵒᵖ).obj PUnit) ⟶
      SSet.stdSimplex.{0}.obj ⦋1⦌ :=
  constantStalkFromDegree PUnit _ ⦋1⦌ testEdge

theorem testEdge_eval :
    constantStalkEval.{1, 0, 0} PUnit _ ⦋1⦌ testEdgeFamily = testEdge :=
  constantStalkEval_from PUnit _ _ _

theorem testFace (i : Fin 2) :
    constantStalkEval.{1, 0, 0} PUnit (SSet.stdSimplex.obj ⦋1⦌) ⦋0⦌
      (parameter (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)) testEdgeFamily)
      PUnit.unit 0 = i := by
  rw [parameter, constantStalkEval_parameter, testEdge_eval]
  rfl

/-- The two vertex restrictions of `testEdgeFamily` along `0` and `1` are distinct. -/
theorem distinctTestFaces :
    parameter (SSet.stdSimplex.{0}.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) testEdgeFamily ≠
    parameter (SSet.stdSimplex.{0}.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) testEdgeFamily := by
  intro h
  have he := congrArg (fun f => constantStalkEval.{1, 0, 0} PUnit
    (SSet.stdSimplex.obj ⦋1⦌) ⦋0⦌ f PUnit.unit 0) h
  change _ = _ at he
  rw [testFace 0, testFace 1] at he
  exact (by decide : (0 : Fin 2) ≠ 1) he

/-! ### 2. Moving circle degeneracy tags and reduced-sphere splitting -/

/-- The two degree-two degeneracy tags of the circle (`n = 1`). -/
def circleDegTag (i : Fin 2) : Label 1 2 := ⟨SimplexCategory.σ i, inferInstance⟩

theorem circleDegTag_ne : circleDegTag 0 ≠ circleDegTag 1 := by
  intro e
  have hs : SimplexCategory.σ (0 : Fin 2) = SimplexCategory.σ (1 : Fin 2) :=
    congrArg Subtype.val e
  exact (by decide : (0 : Fin 2) ≠ 1) (SimplexCategory.σ_injective hs)

theorem circleDegTag_image (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]
    (i : Fin 2) (x : M) :
    ReducedSphereModule.restrict R M (SimplexCategory.σ i) (Finsupp.single (idLabel 1) x) =
      Finsupp.single (circleDegTag i) x := by
  rw [ReducedSphereModule.restrict_single_of_epi R M _ (idLabel 1) inferInstance]
  congr 1

/-- Nonzero central element `3` in `B ℤ 1 1`. -/
example : (Finsupp.single (idLabel 1) (3 : ℤ) : ReducedSphereModule.B ℤ 1 1) ≠ 0 := by
  intro h
  have hh := congrArg (fun x : ReducedSphereModule.B ℤ 1 1 => x (idLabel 1)) h
  simp at hh

/-- Degreewise splitting of the module-level joint degeneracy map in degree `2` of the circle. -/
example :
    (ReducedSphereModule.combinedDeg ℤ ℤ 1 1).comp
        (Finsupp.lmapDomain ℤ ℤ (degenTagSection (n := 1) (m := 1) (by decide))) =
      LinearMap.id :=
  ReducedSphereModule.combinedDeg_split ℤ ℤ (by decide)

/-- Degreewise split-epimorphism witness in `AddCommGrpCat.{0}` for the circle copower `B(ℤ, 1)`. -/
example : IsSplitEpi (reducedSphereJointDeg 1 1 (AddCommGrpCat.of ℤ)) :=
  reducedSphereJointDeg_isSplitEpi (by decide) (AddCommGrpCat.of ℤ)

/-! ### 3. Locally Kan `Γ(ℤ[1])` and collapse quasi-isomorphism -/

/-- `reducedSphereCopower 1 ℤ` identifies with Mathlib's Dold–Kan `Γ(ℤ[1])`. -/
noncomputable example :
    reducedSphereCopower 1 (AddCommGrpCat.of ℤ) ≅
      (Abelian.DoldKan.Γ (A := AddCommGrpCat.{0})).obj
        ((HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.down ℕ) 1).obj
          (AddCommGrpCat.of ℤ)) :=
  reducedSphereCopowerIsoDoldKanGamma 1 (AddCommGrpCat.of ℤ)

/-- The stalk mapping simplicial set into `reducedSphereCopower 1 ℤ` is a Kan complex and
identifies with `degreeHom`. -/
example :
    (mapping.{1, 0, 0} ((Functor.const SimplexCategoryᵒᵖ).obj (AddCommGrpCat.of ℤ))
      (reducedSphereCopower 1 (AddCommGrpCat.of ℤ))).KanComplex :=
  mapping_kanComplex _ _

noncomputable example :
    mapping.{1, 0, 0} ((Functor.const SimplexCategoryᵒᵖ).obj (AddCommGrpCat.of ℤ))
        (reducedSphereCopower 1 (AddCommGrpCat.of ℤ)) ≅
      degreeHom (AddCommGrpCat.of ℤ) (reducedSphereCopower 1 (AddCommGrpCat.of ℤ)) :=
  stalkMappingIso (AddCommGrpCat.of ℤ) (reducedSphereCopower 1 (AddCommGrpCat.of ℤ))

/-- The collapse and vertex-0 section of `tensor Δ[1] (reducedSphereCopower 1 ℤ)` are normalized
quasi-isomorphisms. -/
example :
    QuasiIso ((normalizedMooreComplex AddCommGrpCat.{0}).map
      (collapse (SSet.stdSimplex.{0}.obj ⦋1⦌) (reducedSphereCopower 1 (AddCommGrpCat.of ℤ)))) :=
  quasiIso_normalizedMooreComplex_collapse ⦋1⦌ (reducedSphereCopower 1 (AddCommGrpCat.of ℤ))

example :
    QuasiIso ((normalizedMooreComplex AddCommGrpCat.{0}).map
      (vertexSection.{1, 0, 0} ⦋1⦌ 0 (reducedSphereCopower 1 (AddCommGrpCat.of ℤ)))) :=
  quasiIso_normalizedMooreComplex_vertexSection ⦋1⦌ (reducedSphereCopower 1 (AddCommGrpCat.of ℤ))

/-! ### 4. Projective `ℤ` vs non-projective `ℤ/2` (`0 → ℤ/2 → ℤ/4 → ℤ/2 → 0`) controls -/

/-- `ℤ` is projective in `AddCommGrpCat.{0}`. -/
instance projective_int : Projective (AddCommGrpCat.of ℤ) where
  factors {E X} f e _ := by
    obtain ⟨b, hb⟩ := (AddCommGrpCat.epi_iff_surjective e).1 inferInstance (f.hom 1)
    refine ⟨AddCommGrpCat.ofHom (zmultiplesHom E b), ?_⟩
    ext
    simpa [zmultiplesHom] using hb

/-- Positive control: `preadditiveCoyoneda.obj (op ℤ)` preserves the normalized quasi-isomorphism
`collapse Δ[1] (reducedSphereCopower 1 ℤ)`. -/
example :
    QuasiIso ((normalizedMooreComplex AddCommGrpCat.{0}).map
      (((SimplicialObject.whiskering AddCommGrpCat.{0} AddCommGrpCat.{0}).obj
        (preadditiveCoyoneda.obj (op (AddCommGrpCat.of ℤ)))).map
          (collapse (SSet.stdSimplex.{0}.obj ⦋1⦌)
            (reducedSphereCopower 1 (AddCommGrpCat.of ℤ))))) := by
  have : QuasiIso ((normalizedMooreComplex AddCommGrpCat.{0}).map
      (collapse (SSet.stdSimplex.{0}.obj ⦋1⦌) (reducedSphereCopower 1 (AddCommGrpCat.of ℤ)))) :=
    quasiIso_normalizedMooreComplex_collapse ⦋1⦌ _
  exact quasiIso_normalizedMooreComplex_preadditiveCoyoneda_map (AddCommGrpCat.of ℤ) _

/-- Multiplication by `2` from `ℤ/2` to `ℤ/4`. -/
def mulTwoZMod : AddCommGrpCat.of (ZMod 2) ⟶ AddCommGrpCat.of (ZMod 4) :=
  AddCommGrpCat.ofHom
    { toFun := fun x => if x = 0 then 0 else 2
      map_zero' := rfl
      map_add' := fun x y => by fin_cases x <;> fin_cases y <;> decide }

/-- Reduction modulo `2` from `ℤ/4` to `ℤ/2`. -/
def modTwoZMod : AddCommGrpCat.of (ZMod 4) ⟶ AddCommGrpCat.of (ZMod 2) :=
  AddCommGrpCat.ofHom (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))

/-- The short complex `0 → ℤ/2 → ℤ/4 → ℤ/2 → 0`. -/
abbrev zmodTwoExtension : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk mulTwoZMod modTwoZMod (by
    ext x
    fin_cases x <;> decide)

theorem zmodTwoExtension_shortExact : zmodTwoExtension.ShortExact := by
  have hmono : Mono mulTwoZMod :=
    (AddCommGrpCat.mono_iff_injective mulTwoZMod).2 fun (x y : ZMod 2) h => by
      change (if x = 0 then (0 : ZMod 4) else 2) = (if y = 0 then 0 else 2) at h
      by_cases hx : x = 0 <;> by_cases hy : y = 0
      · exact hx.trans hy.symm
      · simp only [hx, hy, ite_true, ite_false] at h
        exact absurd h (by decide)
      · simp only [hx, hy, ite_true, ite_false] at h
        exact absurd h (by decide)
      · have hx1 : x = 1 := by
          apply ZMod.val_injective 2
          have hlt : x.val < 2 := ZMod.val_lt x
          have hne : x.val ≠ 0 := fun hv => hx ((ZMod.val_eq_zero x).1 hv)
          rw [ZMod.val_one]
          omega
        have hy1 : y = 1 := by
          apply ZMod.val_injective 2
          have hlt : y.val < 2 := ZMod.val_lt y
          have hne : y.val ≠ 0 := fun hv => hy ((ZMod.val_eq_zero y).1 hv)
          rw [ZMod.val_one]
          omega
        exact hx1.trans hy1.symm
  have hepi : Epi modTwoZMod :=
    (AddCommGrpCat.epi_iff_surjective modTwoZMod).2 fun y => by
      fin_cases y
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hex : zmodTwoExtension.Exact := by
    rw [ShortComplex.ab_exact_iff]
    intro x hx
    fin_cases x
    · exact ⟨0, rfl⟩
    · exfalso; revert hx; decide
    · exact ⟨1, rfl⟩
    · exfalso; revert hx; decide
  exact ShortComplex.ShortExact.mk' hex hmono hepi

section StandardExtControls

local instance : HasExt.{1} AddCommGrpCat.{0} := HasExt.standard AddCommGrpCat.{0}

/-- Positive `Ext¹` control: `Ext¹(ℤ, ℤ/2)` vanishes. -/
example :
    Subsingleton (Abelian.Ext.{1} (AddCommGrpCat.of ℤ) (AddCommGrpCat.of (ZMod 2)) 1) :=
  subsingleton_ext_succ_of_projective (AddCommGrpCat.of ℤ) (AddCommGrpCat.of (ZMod 2)) 0

/-- Negative control: the extension `0 → ℤ/2 → ℤ/4 → ℤ/2 → 0` has a nonzero `Ext¹` class,
because `modTwoZMod : ℤ/4 ↠ ℤ/2` admits no section. -/
theorem zmodTwoExtension_extClass_ne_zero :
    zmodTwoExtension_shortExact.extClass ≠ 0 := by
  intro hzero
  have hcomp : (Abelian.Ext.mk₀ (𝟙 (AddCommGrpCat.of (ZMod 2)))).comp
      zmodTwoExtension_shortExact.extClass (zero_add 1) = 0 := by
    rw [hzero, Abelian.Ext.comp_zero]
  obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ (AddCommGrpCat.of (ZMod 2))
    zmodTwoExtension_shortExact (Abelian.Ext.mk₀ (𝟙 _)) (zero_add 1) hcomp
  let s : AddCommGrpCat.of (ZMod 2) ⟶ AddCommGrpCat.of (ZMod 4) := Abelian.Ext.homEquiv₀ x₂
  have hs : s ≫ modTwoZMod = 𝟙 (AddCommGrpCat.of (ZMod 2)) := by
    apply (Abelian.Ext.mk₀_bijective (AddCommGrpCat.of (ZMod 2)) (AddCommGrpCat.of (ZMod 2))).1
    rw [← Abelian.Ext.mk₀_comp_mk₀]
    dsimp only [s]
    rw [Abelian.Ext.mk₀_homEquiv₀_apply]
    exact hx₂
  have h1 : modTwoZMod.hom (s.hom 1) = 1 :=
    congrArg (fun φ : AddCommGrpCat.of (ZMod 2) ⟶ AddCommGrpCat.of (ZMod 2) => φ.hom 1) hs
  have h2 : s.hom 1 + s.hom 1 = 0 := by
    rw [← map_add]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11, map_zero]
  generalize s.hom 1 = y at h1 h2
  fin_cases y <;> revert h1 h2 <;> decide

/-- Negative control: `Ext¹(ℤ/2, ℤ/2)` is not a subsingleton. -/
theorem not_subsingleton_ext_one_zmod_two :
    ¬ Subsingleton (Abelian.Ext.{1} (AddCommGrpCat.of (ZMod 2)) (AddCommGrpCat.of (ZMod 2)) 1) := by
  intro hsub
  exact zmodTwoExtension_extClass_ne_zero (hsub.elim _ 0)

/-- Consequently `ℤ/2` is not projective, detected by `projective_iff_forall_subsingleton_ext_one_standard`. -/
example : ¬ Projective (AddCommGrpCat.of (ZMod 2)) := by
  intro hP
  have hall := (projective_iff_forall_subsingleton_ext_one_standard (AddCommGrpCat.of (ZMod 2))).1 hP
  exact not_subsingleton_ext_one_zmod_two (hall (AddCommGrpCat.of (ZMod 2)))

end StandardExtControls

end HigherToposTheory.Examples.ConnectiveDerivedProjectiveStalks
