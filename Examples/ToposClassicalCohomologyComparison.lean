module

import HigherToposTheory.Chapter7.ToposClassicalCohomologyComparison
import HigherToposTheory.Chapter7.ClassicalSheafCohomologyComplete
import HigherToposTheory.Chapter7.AbelianSheafCohomology
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.Data.ZMod.Basic

/-!
# Examples for HTT Remark 7.2.2.17 (`ToposClassicalCohomologyComparison`)

Independent narrow-import witnesses exercising the exported ∞-topos-to-classical sheaf cohomology
comparison theorems of `HigherToposTheory.Chapter7.ToposClassicalCohomologyComparison`:

1. **Terminal-free non-trivial positive witness on `(BC2, ⊥)`**:
   Invokes `siteSheafToposCohomologyEquiv` and `siteSheafToposCohomologyCokernelEquiv` on the
   terminal-free site `B(C₂)` (`not_hasTerminal_BC2`) with the constant `ℤ/2`-sheaf `bc2ConstZMod2`
   to establish `Nontrivial (abelianCohomologySet (isInfinityTopos_siteSheafTopos _) t 1 A_Z2)` and
   witness the literal Clause (3) cokernel formula.
2. **Negative control on abelian cohomological dimension**:
   Invokes `hasAbelianCohomologicalDimensionLE_siteSheafTopos_iff` and `bc2_H1_nontrivial` to prove
   `¬ HasAbelianCohomologicalDimensionLE (siteSheafTopos (⊥ : GrothendieckTopology BC2)) ... t 0`.
3. **Positive cohomological-dimension-0 witness on `(Discrete PUnit.{u + 1}, ⊥)` (symbolic universe `u`)**:
   Shows that on the punctual site `(Discrete PUnit.{u + 1}, ⊥)`, `arbitrarySiteGlobalSectionsFunctor ⊥` is
   exact (via equivalence with `AddCommGrpCat.{u}`), and invokes
   `hasAbelianCohomologicalDimensionLE_siteSheafTopos_iff` to deduce
   `HasAbelianCohomologicalDimensionLE (siteSheafTopos (⊥ : GrothendieckTopology (Discrete PUnit.{u + 1}))) ... t 0`.
4. **Symbolic-universe `{u}` usability check**:
   Instantiates `siteSheafToposCohomologyIsoClassical_canonical`, `siteSheafToposCohomologyMulEquiv`,
   and `doldKanResolutionTargetIso` on an arbitrary small site `(C : Type u)` at symbolic universe `u`.
-/

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra
open HigherToposTheory
open HigherToposTheory.LocalModelStructure
open HigherToposTheory.AbelianSheafCohomology
open HigherToposTheory.ClassicalSheafCohomologyComplete
open HigherToposTheory.SheafCohomologyInjectiveComparison
open HigherToposTheory.ToposClassicalCohomologyComparison
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial ZeroObject

namespace Examples.ToposClassicalCohomologyComparison

noncomputable section

/-! ### 1. Terminal-free non-trivial witness on `(BC2, ⊥)` -/

/-- Canonical final object of `Shv(N(B C₂))`. -/
def bc2FinalVertex :
    {t : (siteSheafTopos (⊥ : GrothendieckTopology BC2)) _⦋0⦌ //
      IsFinal (siteSheafTopos (⊥ : GrothendieckTopology BC2)) t} :=
  let h := exists_injectivePresheafModel BC2
  ⟨siteTerminalVertex (⊥ : GrothendieckTopology BC2) h.choose h.choose_spec.1 h.choose_spec.2,
    isFinal_siteTerminalVertex (⊥ : GrothendieckTopology BC2) h.choose h.choose_spec.1 h.choose_spec.2⟩

/-- The constant `ℤ/2`-sheaf on `B(C₂)` viewed as an object of `CommGrp(Disc(Shv(N(B C₂))))`. -/
def bc2ConstZMod2CommGrp :
    letI := siteSheafToposDiscreteCartesianMonoidal (⊥ : GrothendieckTopology BC2)
    letI := siteSheafToposDiscreteBraided (⊥ : GrothendieckTopology BC2)
    CommGrp (discreteObjectsCategory (siteSheafTopos (⊥ : GrothendieckTopology BC2))) :=
  letI := siteSheafToposDiscreteCartesianMonoidal (⊥ : GrothendieckTopology BC2)
  letI := siteSheafToposDiscreteBraided (⊥ : GrothendieckTopology BC2)
  (commGrpDiscSiteEquivSheafAddCommGrp (⊥ : GrothendieckTopology BC2)).inverse.obj bc2ConstZMod2

/-- **Positive witness (terminal-free site `B(C₂)`):**
∞-topos cohomology `H¹(Shv(N(B C₂)); ℤ/2)` is genuinely nontrivial, established by invoking
`siteSheafToposCohomologyEquiv` on the terminal-free site `BC2` (`not_hasTerminal_BC2`). -/
theorem bc2_topos_H1_nontrivial :
    letI := siteSheafToposDiscreteCartesianMonoidal (⊥ : GrothendieckTopology BC2)
    letI := siteSheafToposDiscreteBraided (⊥ : GrothendieckTopology BC2)
    ¬ HasTerminal BC2 ∧
      Nontrivial (abelianCohomologySet
        (isInfinityTopos_siteSheafTopos (⊥ : GrothendieckTopology BC2))
        bc2FinalVertex.1 1 bc2ConstZMod2CommGrp) := by
  let := siteSheafToposDiscreteCartesianMonoidal (⊥ : GrothendieckTopology BC2)
  let := siteSheafToposDiscreteBraided (⊥ : GrothendieckTopology BC2)
  refine ⟨not_hasTerminal_BC2, ?_⟩
  let e := commGrpDiscSiteEquivSheafAddCommGrp (⊥ : GrothendieckTopology BC2)
  have : Nontrivial (Sheaf.H (e.functor.obj bc2ConstZMod2CommGrp) 1) :=
    (((forget AddCommGrpCat.{0}).mapIso ((Sheaf.functorH (⊥ : GrothendieckTopology BC2) 1).mapIso
      (e.counitIso.app bc2ConstZMod2))).toEquiv.nontrivial_congr).2 bc2_H1_nontrivial
  have : Nontrivial (ULift.{1} (Sheaf.H (e.functor.obj bc2ConstZMod2CommGrp) 1)) :=
    Equiv.ulift.nontrivial
  exact (siteSheafToposCohomologyEquiv (⊥ : GrothendieckTopology BC2)
    bc2FinalVertex.2 1 bc2ConstZMod2CommGrp).nontrivial

/-- **Clause (3) cokernel witness on `(BC2, ⊥)`:**
Invokes `siteSheafToposCohomologyCokernelEquiv` on a length-1 truncated injective resolution of
`bc2ConstZMod2` to exhibit `H¹(Shv(N(B C₂)); ℤ/2) ≃ ULift (cokernel (Γ_1(I⁰ ⟶ J')))`. -/
def bc2_topos_H1_cokernelEquiv :
    letI := siteSheafToposDiscreteCartesianMonoidal (⊥ : GrothendieckTopology BC2)
    letI := siteSheafToposDiscreteBraided (⊥ : GrothendieckTopology BC2)
    let R := InjectiveResolution.of
      ((commGrpDiscSiteEquivSheafAddCommGrp (⊥ : GrothendieckTopology BC2)).functor.obj
        bc2ConstZMod2CommGrp)
    let T := TruncatedInjectiveResolution.ofInjectiveResolution R 0
    abelianCohomologySet (isInfinityTopos_siteSheafTopos (⊥ : GrothendieckTopology BC2))
      bc2FinalVertex.1 1 bc2ConstZMod2CommGrp ≃
      ULift.{1} (Limits.cokernel ((arbitrarySiteGlobalSectionsFunctor
        (⊥ : GrothendieckTopology BC2)).map T.lastMap) : AddCommGrpCat.{0}) := by
  letI := siteSheafToposDiscreteCartesianMonoidal (⊥ : GrothendieckTopology BC2)
  letI := siteSheafToposDiscreteBraided (⊥ : GrothendieckTopology BC2)
  let R := InjectiveResolution.of
    ((commGrpDiscSiteEquivSheafAddCommGrp (⊥ : GrothendieckTopology BC2)).functor.obj
      bc2ConstZMod2CommGrp)
  let T := TruncatedInjectiveResolution.ofInjectiveResolution R 0
  exact siteSheafToposCohomologyCokernelEquiv (⊥ : GrothendieckTopology BC2)
    bc2FinalVertex.2 bc2ConstZMod2CommGrp T

/-! ### 2. Negative control: `Shv(N(B C₂))` does NOT have abelian cohomological dimension `≤ 0` -/

/-- **Negative control:** Because `H¹(B(C₂); ℤ/2)` is nontrivial, the ∞-topos `Shv(N(B C₂))` does
not have abelian cohomological dimension `≤ 0`. -/
theorem bc2_not_hasAbelianCohomologicalDimensionLE_zero :
    letI := siteSheafToposDiscreteCartesianMonoidal (⊥ : GrothendieckTopology BC2)
    letI := siteSheafToposDiscreteBraided (⊥ : GrothendieckTopology BC2)
    ¬ HasAbelianCohomologicalDimensionLE
        (siteSheafTopos (⊥ : GrothendieckTopology BC2))
        (isInfinityTopos_siteSheafTopos (⊥ : GrothendieckTopology BC2))
        bc2FinalVertex.1 0 := by
  let := siteSheafToposDiscreteCartesianMonoidal (⊥ : GrothendieckTopology BC2)
  let := siteSheafToposDiscreteBraided (⊥ : GrothendieckTopology BC2)
  rw [hasAbelianCohomologicalDimensionLE_siteSheafTopos_iff _ bc2FinalVertex.2 0]
  intro h
  have hSub : Subsingleton (Sheaf.H bc2ConstZMod2 1) := h 1 (by decide) bc2ConstZMod2
  exact not_subsingleton_iff_nontrivial.2 bc2_H1_nontrivial hSub

/-! ### 3. Positive cohomological-dimension-0 witness on `(Discrete PUnit.{u + 1}, ⊥)` at symbolic universe `u` -/

universe u

/-- Evaluation at the unique object of `Discrete PUnit.{u + 1}` gives an equivalence
`Sheaf (⊥ : GrothendieckTopology (Discrete PUnit.{u + 1})) AddCommGrpCat.{u} ≌ AddCommGrpCat.{u}`. -/
private def punitSheafEquivAddCommGrp :
    CategoryTheory.Sheaf (⊥ : GrothendieckTopology (Discrete PUnit.{u + 1})) AddCommGrpCat.{u} ≌
      AddCommGrpCat.{u} where
  functor := sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op ⟨PUnit.unit⟩)
  inverse :=
    { obj := fun G ↦
        ⟨(Functor.const _).obj G, Presheaf.isSheaf_bot _⟩
      map := fun f ↦ ⟨(Functor.const _).map f⟩ }
  unitIso := NatIso.ofComponents
    (fun F ↦
      let eP : F.obj ≅ (Functor.const _).obj (F.obj.obj (op ⟨PUnit.unit⟩)) :=
        NatIso.ofComponents
          (fun U ↦ by rcases U with ⟨⟨⟨⟩⟩⟩; exact Iso.refl _)
          (fun {U V} f ↦ by
            rcases U with ⟨⟨⟨⟩⟩⟩; rcases V with ⟨⟨⟨⟩⟩⟩
            have hf : f = 𝟙 _ := Subsingleton.elim _ _
            subst hf; simp)
      { hom := ⟨eP.hom⟩
        inv := ⟨eP.inv⟩
        hom_inv_id := by apply Sheaf.hom_ext; exact eP.hom_inv_id
        inv_hom_id := by apply Sheaf.hom_ext; exact eP.inv_hom_id })
    (fun _ ↦ by
      apply Sheaf.hom_ext; ext U
      rcases U with ⟨⟨⟨⟩⟩⟩; simp)
  counitIso := Iso.refl _

/-- On `(Discrete PUnit.{u + 1}, ⊥)`, `arbitrarySiteGlobalSectionsFunctor ⊥` is naturally isomorphic
to the equivalence `punitSheafEquivAddCommGrp.functor`. -/
private def punitGlobalSectionsIsoEquiv :
    arbitrarySiteGlobalSectionsFunctor (⊥ : GrothendieckTopology (Discrete PUnit.{u + 1})) ≅
      punitSheafEquivAddCommGrp.{u}.functor :=
  NatIso.ofComponents
    (fun F ↦ AddEquiv.toAddCommGrpIso
      { toFun := fun s ↦ s.app (op ⟨PUnit.unit⟩) PUnit.unit
        invFun := fun x ↦
          { app := fun U _ ↦ by rcases U with ⟨⟨⟨⟩⟩⟩; exact x
            naturality := fun {U V} f _ ↦ by
              rcases U with ⟨⟨⟨⟩⟩⟩; rcases V with ⟨⟨⟨⟩⟩⟩
              have hf : f = 𝟙 _ := Subsingleton.elim _ _
              subst hf
              simp; rfl }
        left_inv := fun s ↦ by
          apply DiscretePresheafSection.ext; funext U u
          rcases U with ⟨⟨⟨⟩⟩⟩; rcases u with ⟨⟩; rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl })
    (fun _ ↦ by ext s; rfl)

/-- **Positive cohomological-dimension-0 witness at symbolic universe `u`:**
On the punctual site `(Discrete PUnit.{u + 1}, ⊥)`, classical sheaf cohomology vanishes in all
positive degrees, so by `hasAbelianCohomologicalDimensionLE_siteSheafTopos_iff`,
`Shv(N(Discrete PUnit))` has abelian cohomological dimension `≤ 0`. -/
theorem punit_hasAbelianCohomologicalDimensionLE_zero
    {t : (siteSheafTopos (⊥ : GrothendieckTopology (Discrete PUnit.{u + 1}))) _⦋0⦌}
    (ht : IsFinal (siteSheafTopos (⊥ : GrothendieckTopology (Discrete PUnit.{u + 1}))) t) :
    letI := siteSheafToposDiscreteCartesianMonoidal
      (⊥ : GrothendieckTopology (Discrete PUnit.{u + 1}))
    letI := siteSheafToposDiscreteBraided
      (⊥ : GrothendieckTopology (Discrete PUnit.{u + 1}))
    HasAbelianCohomologicalDimensionLE
      (siteSheafTopos (⊥ : GrothendieckTopology (Discrete PUnit.{u + 1})))
      (isInfinityTopos_siteSheafTopos (⊥ : GrothendieckTopology (Discrete PUnit.{u + 1})))
      t 0 := by
  let := siteSheafToposDiscreteCartesianMonoidal
    (⊥ : GrothendieckTopology (Discrete PUnit.{u + 1}))
  let := siteSheafToposDiscreteBraided
    (⊥ : GrothendieckTopology (Discrete PUnit.{u + 1}))
  rw [hasAbelianCohomologicalDimensionLE_siteSheafTopos_iff _ ht 0]
  intro k hk A
  cases k with
  | zero => exact (lt_irrefl (0 : WithBot ℕ) hk).elim
  | succ m =>
    let := arbitrarySiteGlobalSectionsFunctor_additive
      (⊥ : GrothendieckTopology (Discrete PUnit.{u + 1}))
    let Γ₁ := arbitrarySiteGlobalSectionsFunctor
      (⊥ : GrothendieckTopology (Discrete PUnit.{u + 1}))
    have : Γ₁.IsEquivalence :=
      Functor.isEquivalence_of_iso punitGlobalSectionsIsoEquiv.{u}.symm
    have : PreservesFiniteLimits Γ₁ := inferInstance
    have : PreservesFiniteColimits Γ₁ := inferInstance
    let R : InjectiveResolution A := InjectiveResolution.of A
    have hExact' : (((Γ₁.mapHomologicalComplex _).obj R.cocomplex).sc' m (m + 1) (m + 2)).Exact :=
      (R.exact_succ m).map Γ₁
    have hExact : (((Γ₁.mapHomologicalComplex _).obj R.cocomplex).sc (m + 1)).Exact :=
      ShortComplex.exact_of_iso
        ((((Γ₁.mapHomologicalComplex _).obj R.cocomplex).isoSc' m (m + 1) (m + 2)
          (by simp) (by simp)).symm)
        hExact'
    have hZeroH : IsZero ((((Γ₁.mapHomologicalComplex _).obj R.cocomplex)).homology (m + 1)) :=
      (ShortComplex.exact_iff_isZero_homology _).1 hExact
    have hZeroR : IsZero ((Γ₁.rightDerived (m + 1)).obj A) :=
      IsZero.of_iso hZeroH (R.isoRightDerivedObj Γ₁ (m + 1))
    have hZeroSh : IsZero ((Sheaf.functorH
        (⊥ : GrothendieckTopology (Discrete PUnit.{u + 1})) (m + 1)).obj A) :=
      IsZero.of_iso hZeroR
        ((sheafCohomologyIsoRightDerived_arbitrarySite
          (⊥ : GrothendieckTopology (Discrete PUnit.{u + 1})) (m + 1)).app A)
    have hid := (Limits.IsZero.iff_id_eq_zero _).1 hZeroSh
    refine ⟨fun x y ↦ ?_⟩
    have hx : x = 0 := ConcreteCategory.congr_hom hid x
    have hy : y = 0 := ConcreteCategory.congr_hom hid y
    exact hx.trans hy.symm

/-! ### 4. Symbolic-universe `{u}` usability check on an arbitrary small site `(C, J)` -/

/-- Symbolic-universe usability witness for the zero-parameter canonical-product comparison
`siteSheafToposCohomologyIsoClassical_canonical` on any small site `(C, J)`. -/
def arbitrarySite_canonical_cohomology_iso {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    {t : (siteSheafTopos J) _⦋0⦌} (ht : IsFinal (siteSheafTopos J) t) (n : ℕ) :
    letI := siteSheafToposDiscreteCartesianMonoidal J
    letI := siteSheafToposDiscreteBraided J
    abelianCohomologyCommGrpFunctor (isInfinityTopos_siteSheafTopos J) t n ≅
      (commGrpDiscSiteEquivSheafAddCommGrp J).functor ⋙
        Sheaf.functorH J n ⋙
        AddCommGrpCat.toCommGrp ⋙
        CommGrpCat.uliftFunctor.{u + 1, u} :=
  siteSheafToposCohomologyIsoClassical_canonical J ht n

/-- Symbolic-universe usability witness for the pointwise group isomorphism
`siteSheafToposCohomologyMulEquiv` on any small site `(C, J)`. -/
def arbitrarySite_cohomology_mulEquiv {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    {t : (siteSheafTopos J) _⦋0⦌} (ht : IsFinal (siteSheafTopos J) t) (n : ℕ)
    (A : letI := siteSheafToposDiscreteCartesianMonoidal J
      letI := siteSheafToposDiscreteBraided J
      CommGrp (discreteObjectsCategory (siteSheafTopos J))) :
    letI := siteSheafToposDiscreteCartesianMonoidal J
    letI := siteSheafToposDiscreteBraided J
    letI := abelianCohomologyCommGroup (isInfinityTopos_siteSheafTopos J) t n A
    abelianCohomologySet (isInfinityTopos_siteSheafTopos J) t n A ≃*
      ULift.{u + 1} (Multiplicative (Sheaf.H
        ((commGrpDiscSiteEquivSheafAddCommGrp J).functor.obj A) n)) :=
  letI := siteSheafToposDiscreteCartesianMonoidal J
  letI := siteSheafToposDiscreteBraided J
  siteSheafToposCohomologyMulEquiv J ht n A

attribute [local instance] kanQuillenModelCategory

/-- Symbolic-universe usability witness for the Clause (2) homotopy-category identification
`doldKanResolutionTargetIso` on any small site `(C, J)`. -/
def arbitrarySite_doldKan_target_iso {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (A : letI := siteSheafToposDiscreteCartesianMonoidal J
      letI := siteSheafToposDiscreteBraided J
      CommGrp (discreteObjectsCategory (siteSheafTopos J)))
    (R : InjectiveResolution
      (letI := siteSheafToposDiscreteCartesianMonoidal J
       letI := siteSheafToposDiscreteBraided J
       (commGrpDiscSiteEquivSheafAddCommGrp J).functor.obj A))
    (n : ℕ) {Ff : Cᵒᵖ ⥤ SSet.{u}}
    (hFf : HigherToposTheory.LocalModelStructure.BifibrantFor I Ff)
    (j : doldKanResolutionPresheaf J R n ⟶ Ff)
    (hj : diagramWeakEquivalences Cᵒᵖ SSet.{u} j) :
    letI := siteSheafToposDiscreteCartesianMonoidal J
    letI := siteSheafToposDiscreteBraided J
    SSet.HomotopyCategory.mk
        (⟨(injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) (strictBifibrantVertex I Ff hFf),
          mem_siteSheafTopos_doldKanResolution_fibrantReplacement J I hIcof hIw R n hFf j hj⟩ :
          (siteSheafTopos J) _⦋0⦌) ≅
      SSet.HomotopyCategory.mk
        (abelianEMTarget (isInfinityTopos_siteSheafTopos J) n A) :=
  letI := siteSheafToposDiscreteCartesianMonoidal J
  letI := siteSheafToposDiscreteBraided J
  doldKanResolutionTargetIso J I hIcof hIw n A R hFf j hj

end

end Examples.ToposClassicalCohomologyComparison
