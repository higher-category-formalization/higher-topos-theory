module

public import HigherToposTheory.Chapter6.LocallySurjectiveSheafMaps
public import HigherToposTheory.Chapter6.LocalModelStructure.SieveComparison
public import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheavesComparison
public import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheavesTopologicalLocalization

import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.EffectiveEpimorphismCriteria
import HigherToposTheory.Chapter6.LocalizedOuterCones
import HigherToposTheory.Chapter6.PresheafConnectivity
import HigherToposTheory.Chapter6.RightFibrationLocalizations
import HigherToposTheory.Chapter6.TopologicalLocalizations.SheafCorrespondence
import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms
import HigherToposTheory.Chapter6.CechMonomorphism
import HigherToposTheory.Chapter6.InfinitySubobjects
import all HigherToposTheory.Chapter6.LocallySurjectiveSheafMaps
import all HigherToposTheory.Chapter6.PresheafConnectivity
import all HigherToposTheory.Chapter6.LocalModelStructure.SieveComparison

/-!
# Converse of HTT Lemma 6.2.4.5 and Kan fibration `0`-simplex lifts

Proves the converse of [HTT Lemma 6.2.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=616)
and compares local surjectivity in `Shv(N(C))` with local strict `0`-simplex lifts for injective
fibrations of simplicial presheaves.

## Main results

* `SiteSheaves.isLocallySurjective_of_isEffectiveEpimorphism`: every effective epimorphism in
  `sheavesOnSite J` is locally surjective.
* `SiteSheaves.isEffectiveEpimorphism_iff_isLocallySurjective`: a morphism in `sheavesOnSite J`
  is an effective epimorphism if and only if it is locally surjective.
* `LocalModelStructure.hasLocalZeroLifts_iff_isLocallySurjective`: for an injective fibration
  `q : X ⟶ Y` between injective-bifibrant simplicial presheaves, `q` has local strict lifts
  against `∂Δ[0] ↪ Δ[0]` if and only if its image under `θ = injectivePresheafComparison` is
  locally surjective for `nerveTopology J`.
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

set_option backward.isDefEq.respectTransparency false

namespace HigherToposTheory

noncomputable section

namespace SiteSheaves

variable {C : SSet.{u}} [C.Quasicategory] {J : InfinityGrothendieckTopology C}

private theorem δ_two_comp_simplicialJoinStdIso_one_zero_inv :
    stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso.{u} 1 0).inv =
      simplicialJoinInl (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) := by
  rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
  rw [show AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ = SimplexCategory.δ (2 : Fin 3) from by decide]
  rfl

private theorem δ_face_comp_simplicialJoinStdIso_one_zero_inv (i : Fin 2) :
    stdSimplex.δ i.castSucc ≫ (simplicialJoinStdIso.{u} 1 0).inv =
      (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
  rw [Iso.comp_inv_eq, Category.assoc]
  have hnat := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ i) (𝟙 ⦋0⦌)
  have hδ : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌) =
      SimplexCategory.δ i.castSucc := by
    fin_cases i <;> decide
  rw [hδ, CategoryTheory.Functor.map_id] at hnat
  change stdSimplex.δ i.castSucc = (simplicialJoinStdIso.{u} 0 0).inv ≫
    (simplicialJoinBifunctor.map (SSet.stdSimplex.map (SimplexCategory.δ i) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (simplicialJoinStdIso.{u} 1 0).hom)
  rw [hnat, Iso.inv_hom_id_assoc]
  rfl

private theorem δ_zero_comp_simplicialJoinStdIso_one_zero_inv :
    stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso.{u} 1 0).inv =
      (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) :=
  δ_face_comp_simplicialJoinStdIso_one_zero_inv 0

private theorem δ_one_comp_simplicialJoinStdIso_one_zero_inv :
    stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso.{u} 1 0).inv =
      (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) :=
  δ_face_comp_simplicialJoinStdIso_one_zero_inv 1

/-- In a right cone `p : K ⋆ Δ[0] ⟶ D`, any edge `e : x ⟶ y` in `K` makes `joinConeLeg p x`
factor through `joinConeLeg p y` in `Ho(D)`. -/
private theorem joinConeLeg_comp_of_edge {K D : SSet.{u}} [D.Quasicategory]
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ D) {x y : K _⦋0⦌} (e : K.Edge x y) :
    homMk (e.map (simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ p)) ≫ homMk (joinConeLeg p y) =
      homMk (joinConeLeg p x) := by
  let σ : (Δ[2] : SSet.{u}) ⟶ D :=
    (simplicialJoinStdIso 1 0).inv ≫
      simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm e.edge ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ p
  have h2 : stdSimplex.δ (2 : Fin 3) ≫ σ =
      SSet.yonedaEquiv.symm e.edge ≫ simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ p := by
    dsimp only [σ]
    rw [← Category.assoc, ← Category.assoc, δ_two_comp_simplicialJoinStdIso_one_zero_inv,
      simplicialJoinInl_naturality, Category.assoc]
  have h0 : stdSimplex.δ (0 : Fin 3) ≫ σ = joinConeLegMap y ≫ p := by
    dsimp only [σ, joinConeLegMap]
    rw [← Category.assoc, ← Category.assoc,
      δ_zero_comp_simplicialJoinStdIso_one_zero_inv,
      Category.assoc, Category.assoc, ← Functor.map_comp_assoc, prod_comp, Category.id_comp,
      e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, Category.assoc]
  have h1 : stdSimplex.δ (1 : Fin 3) ≫ σ = joinConeLegMap x ≫ p := by
    dsimp only [σ, joinConeLegMap]
    rw [← Category.assoc, ← Category.assoc,
      δ_one_comp_simplicialJoinStdIso_one_zero_inv,
      Category.assoc, Category.assoc, ← Functor.map_comp_assoc, prod_comp, Category.id_comp,
      e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, Category.assoc]
  have cs : (e.map (simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ p)).CompStruct
      (joinConeLeg p y) (joinConeLeg p x) :=
    Edge.CompStruct.mk (SSet.yonedaEquiv σ)
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, h2, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, h0]; rfl)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, h1]; rfl)
  exact HomotopyCategory.homMk_comp_homMk cs

/-- An effective epimorphism of presheaves is pointwise surjective on `π₀`. -/
private theorem surjective_mapπ₀_of_isEffectiveEpimorphism_presheaves {C : SSet.{u}}
    {A B : (presheaves C) _⦋0⦌} (e : (presheaves C).Edge A B) (he : IsEffectiveEpimorphism e)
    (d : C _⦋0⦌) : Function.Surjective (mapπ₀ (presheaves.kanValueMap e d).hom) := by
  have hd : IsEffectiveEpimorphism (e.map (presheaves.evaluation d)) :=
    (presheaves.isEffectiveEpimorphism_iff e).1 he d
  have hEff : IsEffectiveEpimorphism (presheaves.valueEdge e d) := by
    have key : ∀ {a b a' b' : spaces.{u} _⦋0⦌} (e₁ : spaces.{u}.Edge a b)
        (e₂ : spaces.{u}.Edge a' b'), e₁.edge = e₂.edge →
        IsEffectiveEpimorphism e₂ → IsEffectiveEpimorphism e₁ := by
      intro a b a' b' e₁ e₂ h h'
      obtain rfl : a = a' := e₁.src_eq.symm.trans (h ▸ e₂.src_eq)
      obtain rfl : b = b' := e₁.tgt_eq.symm.trans (h ▸ e₂.tgt_eq)
      rwa [Edge.ext h]
    exact key (presheaves.valueEdge e d) (e.map (presheaves.evaluation d)) rfl hd
  exact (isEffectiveEpimorphism_spaces_iff_surjective_mapπ₀ (presheaves.valueEdge e d)).1 hEff

/-- **Converse of HTT Lemma 6.2.4.5.** Every effective epimorphism in `sheavesOnSite J` is locally
surjective. -/
theorem isLocallySurjective_of_isEffectiveEpimorphism
    {F' F : (sheavesOnSite J : SSet.{u + 1}) _⦋0⦌}
    (p : (sheavesOnSite J : SSet.{u + 1}).Edge F' F) (hp : IsEffectiveEpimorphism p) :
    IsLocallySurjective J (p.map (sheavesOnSite J).ι) := by
  let P := IsSheafObj J
  let ι := (sheavesOnSite J).ι
  let : (sheavesOnSite J : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory P
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let Dop := (simplexCategoryNerve.{u + 1}).op
  have : FunctorToTypes.Small.{u} Dop := small_simplexCategoryNerve_op.{u}
  obtain ⟨V, hV, hres⟩ := hp
  have hle := isLeftExact_sheavesOnSite_ι J
  have hW : IsCechNerveOf (V ≫ ι) (p.map ι) := ⟨isCechNerve_comp_of_isLeftExactAt hV.1
    (hle.isLeftExactAt _) (hle.isLeftExactAt _), congrArg (ι.app (op ⦋1⦌)) hV.2⟩
  let N := augmentedSimplicialObjectConeEquiv (presheaves C) (V ≫ ι)
  have hN : N = augmentedSimplicialObjectConeEquiv _ V ≫ ι := by
    dsimp only [N]
    rw [augmentedSimplicialObjectConeEquiv_apply, augmentedSimplicialObjectConeEquiv_apply,
      Category.assoc]
  obtain ⟨ψ, hψN, hψ⟩ : ∃ ψ : simplicialJoin Dop (Δ[0] : SSet.{u + 1}) ⟶ presheaves C,
      simplicialJoinInl _ _ ≫ ψ = simplicialJoinInl _ _ ≫ N ∧ IsColimitDiagram ψ :=
    exists_colimitDiagram_functorSpaces (K := Dop) _
  obtain ⟨Φ, hΦin, hΦout⟩ := CechTruncation.exists_of_isColimitDiagram hψ N hψN.symm
  have hΦ : IsColimitDiagram (simplicialJoinInl _ Δ[0] ≫ Φ) := hΦin ▸ hψ
  obtain ⟨htr, hiff⟩ := CechTruncation.isTruncation_of_isCechNerveOf
    (C := presheaves C) (presheaves_universal Dop)
    (fun d ↦ presheaves_exists_colimit d) hW hΦ hΦout
  obtain ⟨hd, hbase⟩ := CechTruncation.base_degreeVertex_zero_eq_overcategoryVertex_of_isCechNerveOf
    (C := presheaves C) hW hΦout
  let p₀ := (CechTruncation.apexEdgeToTarget Φ).ofEq rfl hd.symm
  have hp₀ : IsMonomorphism p₀ :=
    (isMonomorphism_congr (e := SSet.Edge.mk' (SSet.yonedaEquiv (CechTruncation.apexEdge Φ)))
      (e' := p₀) rfl).1 ((CechTruncation.isTruncatedObject_apex_iff Φ).1 htr)
  -- Step 1: Obtain the left exact sheafification left adjoint L : P(C) ⟶ siteSheaves J
  obtain ⟨L, hL, hTop⟩ := isTopologicalReflectiveSubcategory_siteSheaves J
  let : (siteSheaves J : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have hEqShv : siteSheaves J = sheavesOnSite J := siteSheaves_eq_sheavesOnSite J
  -- Step 2: Show apexEdge Φ ∈ invertedArrows L (using hres : V is a colimit in sheavesOnSite J)
  have hapexL : CechTruncation.apexEdge Φ ∈ invertedArrows L := by
    have hInnerL : IsColimitDiagram (simplicialJoinInl _ Δ[0] ≫ (Φ ≫ L)) := by
      rw [← Category.assoc]
      exact hL.isColimitDiagram_comp _ hΦ
    have hOuterL : IsColimitDiagram
        (simplicialJoinBifunctor.map (simplicialJoinInl Dop Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
          (Φ ≫ L)) := by
      rw [← Category.assoc, hΦout, hN]
      have hVcol : ∀ (S : (presheaves C).Subcomplex) (hS : S = siteSheaves J)
          (r : simplicialJoin Dop (Δ[0] : SSet.{u + 1}) ⟶ (S : SSet.{u + 1})),
          IsColimitDiagram r → IsColimitDiagram (r ≫ S.ι ≫ L) := by
        rintro _ rfl r hr
        have hhom := (hL.areHomotopic_counit (isFullyFaithful_fullSubcategory_ι _)).comp_left r
        rw [Category.comp_id] at hhom
        exact (isColimitDiagram_iff_of_areHomotopic hhom).2 hr
      have hres' : IsColimitDiagram (augmentedSimplicialObjectConeEquiv _ V) := hres
      simpa only [Category.assoc] using hVcol (sheavesOnSite J) hEqShv.symm _ hres'
    have heq := (CechTruncation.isColimitDiagram_outer_iff_isEquivalenceEdge_apexEdge hInnerL).1
      hOuterL
    have heq' : IsEquivalenceEdge (CechTruncation.apexEdge Φ ≫ L) := by
      simpa only [CechTruncation.apexEdge, Category.assoc] using heq
    exact (isIso_homMk_iff_nonempty_invStruct _).1 heq'
  have hp₀_L : SSet.yonedaEquiv.symm p₀.edge ∈ invertedArrows L := by
    have : SSet.yonedaEquiv.symm p₀.edge = CechTruncation.apexEdge Φ :=
      Equiv.symm_apply_apply _ _
    rwa [this]
  -- Step 3: Show the factorization edge i : F'.val ⟶ apex is an effective epimorphism in P(C)
  let ψ' := simplicialJoinInl (simplicialJoin Dop (Δ[0] : SSet.{u + 1})) (Δ[0] : SSet.{u + 1}) ≫ Φ
  let x₀ := CechTruncation.degreeVertex.{u + 1} 0
  have hsrc₀ : (simplicialJoinInl Dop (Δ[0] : SSet.{u + 1}) ≫ ψ').app (op ⦋0⦌) x₀ = F'.val := by
    have hedge : (CechTruncation.baseEdgeToTarget Φ x₀).edge = (p.map ι).edge := by
      change SSet.yonedaEquiv (CechTruncation.baseEdge Φ x₀) = (p.map ι).edge
      rw [CechTruncation.baseEdge_degreeVertex_zero_eq_of_isCechNerveOf hW hΦout,
        Equiv.apply_symm_apply]
    have h1 := src_eq_of_edge_eq hedge
    have h2 : (presheaves C).δ 1 (SSet.yonedaEquiv (CechTruncation.baseEdge Φ x₀)) =
        (simplicialJoinInl Dop (Δ[0] : SSet.{u + 1}) ≫ ψ').app (op ⦋0⦌) x₀ := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, CechTruncation.baseEdge, ← Category.assoc,
        ← Category.assoc, CechTruncation.δ_one_comp_simplicialJoinStdIso_inv,
        simplicialJoinInl_naturality, Category.assoc, Category.assoc]
      change SSet.yonedaEquiv (SSet.const x₀ ≫ simplicialJoinInl Dop Δ[0] ≫ ψ') = _
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact h2.symm.trans h1
  have hmid : SSet.yonedaEquiv (simplicialJoinInr Dop (Δ[0] : SSet.{u + 1}) ≫ ψ') =
      (presheaves C).δ 1 (SSet.yonedaEquiv (CechTruncation.apexEdge Φ)) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, CechTruncation.apexEdge, ← Category.assoc,
      ← Category.assoc, CechTruncation.δ_one_comp_simplicialJoinStdIso_inv,
      ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality]
  let iEdge₀ : (presheaves C).Edge F'.val
      (SSet.yonedaEquiv (simplicialJoinInr Dop (Δ[0] : SSet.{u + 1}) ≫ ψ')) :=
    (joinConeLeg ψ' x₀).ofEq hsrc₀ rfl
  let iEdge : (presheaves C).Edge F'.val
      ((presheaves C).δ 1 (SSet.yonedaEquiv (CechTruncation.apexEdge Φ))) :=
    (joinConeLeg ψ' x₀).ofEq hsrc₀ hmid
  have hi₀_eff : IsEffectiveEpimorphism iEdge₀ := by
    refine isEffectiveEpimorphism_of_forall_joinConeLeg_factors
      (presheaves_universal Dop) (fun d ↦ presheaves_exists_colimit d)
      (presheaves_universal Dop) (fun d ↦ presheaves_exists_colimit d)
      hΦ (φ := iEdge₀) fun x ↦ ?_
    obtain ⟨ex⟩ := CechTruncation.nonempty_edge_degreeVertex_zero x
    refine ⟨homMk (ex.map (simplicialJoinInl Dop (Δ[0] : SSet.{u + 1}) ≫ ψ')) ≫
      eqToHom (congrArg HomotopyCategory.mk hsrc₀), ?_⟩
    rw [Category.assoc]
    have hof : ∀ {a a' b : (presheaves C) _⦋0⦌} (ha : a = a') (e : (presheaves C).Edge a b),
        eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk (e.ofEq ha rfl) = homMk e := by
      rintro _ _ _ rfl e; simp; rfl
    rw [hof hsrc₀ (joinConeLeg ψ' x₀)]
    exact joinConeLeg_comp_of_edge ψ' ex
  have hi_eff : IsEffectiveEpimorphism iEdge := by
    have key : ∀ {a b b' : (presheaves C) _⦋0⦌} (hb : b = b') (e : (presheaves C).Edge a b),
        IsEffectiveEpimorphism e → IsEffectiveEpimorphism (e.ofEq rfl hb) := by
      rintro _ _ _ rfl e he; exact he
    exact key hmid iEdge₀ hi₀_eff
  -- Prove homMk iEdge ≫ homMk p₀ = homMk (p.map ι) directly from the 2-simplex (x₀, apex, F) in Φ
  have hi_fac : homMk iEdge ≫ homMk p₀ = homMk (p.map ι) := by
    let σ : (Δ[2] : SSet.{u + 1}) ⟶ presheaves C :=
      (simplicialJoinStdIso 1 0).inv ≫
        simplicialJoinBifunctor.map (joinConeLegMap x₀ ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ Φ
    have h2 : stdSimplex.δ (2 : Fin 3) ≫ σ = joinConeLegMap x₀ ≫ ψ' := by
      dsimp only [σ, ψ']
      rw [← Category.assoc, ← Category.assoc, δ_two_comp_simplicialJoinStdIso_one_zero_inv,
        simplicialJoinInl_naturality, Category.assoc]
    have h0 : stdSimplex.δ (0 : Fin 3) ≫ σ = CechTruncation.apexEdge Φ := by
      have hfst : stdSimplex.δ (0 : Fin 2) ≫ joinConeLegMap x₀ = simplicialJoinInr Dop Δ[0] := by
        dsimp only [joinConeLegMap]
        rw [← Category.assoc, CechTruncation.δ_zero_comp_simplicialJoinStdIso_inv,
          simplicialJoinInr_naturality, Category.id_comp]
      dsimp only [σ, CechTruncation.apexEdge]
      rw [← Category.assoc, ← Category.assoc,
        δ_zero_comp_simplicialJoinStdIso_one_zero_inv,
        Category.assoc, Category.assoc, ← Functor.map_comp_assoc]
      change (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map ((stdSimplex.δ (0 : Fin 2) ≫ joinConeLegMap x₀) ×ₘ
            (𝟙 (Δ[0] : SSet.{u + 1}) ≫ 𝟙 Δ[0])) ≫ Φ = _
      rw [hfst, Category.id_comp]
    have h1 : stdSimplex.δ (1 : Fin 3) ≫ σ = CechTruncation.baseEdge Φ x₀ := by
      have hfst : stdSimplex.δ (1 : Fin 2) ≫ joinConeLegMap x₀ =
          SSet.const x₀ ≫ simplicialJoinInl Dop Δ[0] := by
        dsimp only [joinConeLegMap]
        rw [← Category.assoc, CechTruncation.δ_one_comp_simplicialJoinStdIso_inv,
          simplicialJoinInl_naturality]
      dsimp only [σ, CechTruncation.baseEdge]
      rw [← Category.assoc, ← Category.assoc,
        δ_one_comp_simplicialJoinStdIso_one_zero_inv,
        Category.assoc, Category.assoc, ← Functor.map_comp_assoc]
      change (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map ((stdSimplex.δ (1 : Fin 2) ≫ joinConeLegMap x₀) ×ₘ
            (𝟙 (Δ[0] : SSet.{u + 1}) ≫ 𝟙 Δ[0])) ≫ Φ = _
      rw [hfst, Category.id_comp]
    have cs : iEdge.CompStruct p₀ (p.map ι) :=
      Edge.CompStruct.mk (SSet.yonedaEquiv σ)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, h2]; rfl)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, h0]; rfl)
        (by
          rw [← stdSimplex.yonedaEquiv_δ_comp, h1,
            CechTruncation.baseEdge_degreeVertex_zero_eq_of_isCechNerveOf hW hΦout,
            Equiv.apply_symm_apply])
    exact HomotopyCategory.homMk_comp_homMk cs
  -- Step 4: Pull p₀ back along any η : j(c) ⟶ F.val, apply HTT 6.2.2.16, and lift along iEdge
  intro c η
  obtain ⟨G, hG⟩ := exists_isMonoPullbackSquare (presheaves_universal Dop).1 η p₀
  let m := pullbackEdge hG
  have hm_mono : IsMonomorphism m := isMonomorphism_pullbackEdge hG hp₀
  have hG_lim : IsLimitDiagram (arrowCoherentSquare G) := by
    rw [arrowCoherentSquare_eq_horn22LeftConeIsoSquare]
    exact (isCartesianEdge_arrowTarget_iff_isPullbackSquare G).1 hG.1
  have hm_L : SSet.yonedaEquiv.symm m.edge ∈ invertedArrows L := by
    have hpb := hTop.pullbackStable G hG_lim (by rw [hG.2.2]; exact hp₀_L)
    have hsrc_eq : arrowVertexEquiv (presheaves C) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ G)) =
        SSet.yonedaEquiv.symm m.edge := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact (pullbackEdge_edge hG).symm
    rwa [← hsrc_eq]
  let R := factorizationSieve m
  have hR : sieveEquivObjectSieve c R ∈ J.sieves c := by
    rw [← mem_invertedArrows_iff_mem_sieves J hL
      (w := SSet.yonedaEquiv.symm m.edge)
      ((isMonomorphism_congr (e := m) (Equiv.apply_symm_apply _ _).symm).1 hm_mono)
      (correspondsToSieve_factorizationSieve m)]
    exact hm_L
  refine ⟨R, hR, fun d g hg ↦ ?_⟩
  obtain ⟨u, hu⟩ := (factorizationSieve_homMk_iff m g).1 hg
  -- Push u forward along the top edge of the pullback square G to get a map j(d) ⟶ apex over η
  have hsq_G : homMk (pullbackSourceEdge hG) ≫ homMk p₀ = homMk m ≫ homMk η :=
    pullback_square hG
  have hlift_I : (u ≫ homMk (pullbackSourceEdge hG)) ≫ homMk p₀ = homMk (yonedaEdge g) ≫ homMk η := by
    rw [Category.assoc, hsq_G, ← Category.assoc, hu]
  -- Since iEdge is an effective epimorphism in P(C), it is surjective on π₀ at d
  have hi_surj : Function.Surjective (mapπ₀ (presheaves.kanValueMap iEdge d).hom) :=
    surjective_mapπ₀_of_isEffectiveEpimorphism_presheaves iEdge hi_eff d
  have hmem : presheaves.yonedaClass (u ≫ homMk (pullbackSourceEdge hG)) ∈
      Set.range (mapπ₀ (presheaves.kanValueMap iEdge d).hom) :=
    hi_surj _
  obtain ⟨k, hk⟩ := (presheaves.exists_comp_eq_iff_yonedaClass_mem_range iEdge _).2 hmem
  exact ⟨k, by rw [← hi_fac, ← Category.assoc, hk, hlift_I]⟩

/-- **HTT Lemma 6.2.4.5 (both directions).** A morphism in `sheavesOnSite J` is an effective
epimorphism if and only if it is locally surjective. -/
theorem isEffectiveEpimorphism_iff_isLocallySurjective
    {F' F : (sheavesOnSite J : SSet.{u + 1}) _⦋0⦌}
    (p : (sheavesOnSite J : SSet.{u + 1}).Edge F' F) :
    IsEffectiveEpimorphism p ↔ IsLocallySurjective J (p.map (sheavesOnSite J).ι) :=
  ⟨isLocallySurjective_of_isEffectiveEpimorphism p,
    isEffectiveEpimorphism_of_isLocallySurjective p⟩

end SiteSheaves

namespace LocalModelStructure

variable {C : Type u} [SmallCategory C]

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory

/-- A morphism of simplicial presheaves has local strict `0`-simplex lifts if every `0`-simplex
of the target lifts locally over a covering sieve. -/
def HasLocalZeroLifts (J : GrothendieckTopology C) {E D : Cᵒᵖ ⥤ SSet.{u}} (p : E ⟶ D) : Prop :=
  ∀ (c : C) (y : (D.obj (op c)) _⦋0⦌),
    { arrows := fun d g ↦ ∃ x : (E.obj (op d)) _⦋0⦌,
        (p.app (op d)).app (op ⦋0⦌) x = (D.map g.op).app (op ⦋0⦌) y
      downward_closed := fun {d e} {g} ⟨x, hx⟩ h ↦
        ⟨(E.map h.op).app (op ⦋0⦌) x, by
          have hnat := ConcreteCategory.congr_hom
            (NatTrans.congr_app (p.naturality h.op) (op ⦋0⦌)) x
          change (p.app (op e)).app (op ⦋0⦌) ((E.map h.op).app (op ⦋0⦌) x) =
            (D.map h.op).app (op ⦋0⦌) ((p.app (op d)).app (op ⦋0⦌) x) at hnat
          rw [hnat, hx]
          exact ConcreteCategory.congr_hom
            (NatTrans.congr_app (D.map_comp g.op h.op).symm (op ⦋0⦌)) y⟩ } ∈ J c

/-- `HasLocalZeroLifts` is equivalent to the `n = 0` clause of `HasLocalSimplicialLifts`. -/
theorem hasLocalZeroLifts_iff_strictLiftSieve_zero (J : GrothendieckTopology C)
    {E D : Cᵒᵖ ⥤ SSet.{u}} (p : E ⟶ D) :
    HasLocalZeroLifts J p ↔
      ∀ (c : C) (u : (∂Δ[0] : SSet.{u}) ⟶ E.obj (op c)) (v : (Δ[0] : SSet.{u}) ⟶ D.obj (op c)),
        (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι ≫ v = u ≫ p.app (op c) →
        strictLiftSieve p u v ∈ J c := by
  have hEmpty_absurd : ∀ {n : SimplexCategoryᵒᵖ} (x : (∂Δ[0] : SSet.{u}).obj n), False := fun x ↦ by
    obtain ⟨i, hi⟩ := (SSet.mem_boundary_iff_notMem_range x.1).1 x.2
    exact hi ⟨0, (Fin.eq_zero _).trans (Fin.eq_zero i).symm⟩
  have hEmpty : IsInitial (∂Δ[0] : SSet.{u}) :=
    IsInitial.ofUniqueHom
      (fun Y ↦
        { app := fun _ ↦ TypeCat.ofHom fun x ↦ (hEmpty_absurd x).elim
          naturality := fun _ _ _ ↦ by ext x; exact (hEmpty_absurd x).elim })
      (fun Y f ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        (hEmpty_absurd x).elim)
  constructor
  · intro h c u v _
    refine J.superset_covering ?_ (h c (SSet.yonedaEquiv v))
    rintro d g ⟨x, hx⟩
    refine ⟨SSet.yonedaEquiv.symm x, hEmpty.hom_ext _ _, ?_⟩
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hx
  · intro h c y
    let v : (Δ[0] : SSet.{u}) ⟶ D.obj (op c) := SSet.yonedaEquiv.symm y
    let u : (∂Δ[0] : SSet.{u}) ⟶ E.obj (op c) := hEmpty.to _
    refine J.superset_covering ?_ (h c u v (hEmpty.hom_ext _ _))
    rintro d g ⟨l, _, hl⟩
    refine ⟨SSet.yonedaEquiv l, ?_⟩
    have := congrArg SSet.yonedaEquiv hl
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at this
    simpa [v, SSet.yonedaEquiv_const] using this

private theorem exists_edge_of_sameComponent_kan {X : SSet.{u}} [X.KanComplex] {x x' : X _⦋0⦌}
    (h : π₀.mk x = π₀.mk x') : Nonempty (Edge x x') := by
  let : IsGroupoid X.HomotopyCategory := homotopyCategory_isGroupoid_of_kanComplex
  have hRel := (π₀.mk_eq_mk_iff x x').1 h
  clear h
  have hHom : Nonempty (SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk x') := by
    induction hRel with
    | rel _ _ he =>
      obtain ⟨e⟩ := he; exact ⟨homMk e⟩
    | refl _ => exact ⟨𝟙 _⟩
    | symm _ _ _ he =>
      obtain ⟨e⟩ := he; exact ⟨inv e⟩
    | trans _ _ _ _ _ h₁ h₂ =>
      obtain ⟨e⟩ := h₁; obtain ⟨f⟩ := h₂; exact ⟨e ≫ f⟩
  obtain ⟨f⟩ := hHom
  obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom f
  exact ⟨e⟩

private def nerveSieveOfSieve {c : C} (S : Sieve c) :
    Sieve (HomotopyCategory.mk (nerveObj c)) where
  arrows y f :=
    let d := (HomotopyCategory.objEquiv y).obj 0
    have hy : y = HomotopyCategory.mk (nerveObj d) := by
      rw [← nerveObj_eq_mk₀ (HomotopyCategory.objEquiv y)]
      exact (HomotopyCategory.objEquiv.symm_apply_apply y).symm
    S.arrows ((nerveHomotopyHomEquiv d c).symm (eqToHom hy.symm ≫ f))
  downward_closed {y z} {f} hf h := by
    let d := (HomotopyCategory.objEquiv y).obj 0
    let e := (HomotopyCategory.objEquiv z).obj 0
    have hy : y = HomotopyCategory.mk (nerveObj d) := by
      rw [← nerveObj_eq_mk₀ (HomotopyCategory.objEquiv y)]
      exact (HomotopyCategory.objEquiv.symm_apply_apply y).symm
    have hz : z = HomotopyCategory.mk (nerveObj e) := by
      rw [← nerveObj_eq_mk₀ (HomotopyCategory.objEquiv z)]
      exact (HomotopyCategory.objEquiv.symm_apply_apply z).symm
    have hcomp : (nerveHomotopyHomEquiv e c).symm (eqToHom hz.symm ≫ h ≫ f) =
        (nerveHomotopyHomEquiv e d).symm (eqToHom hz.symm ≫ h ≫ eqToHom hy) ≫
          (nerveHomotopyHomEquiv d c).symm (eqToHom hy.symm ≫ f) := by
      apply (nerveHomotopyHomEquiv e c).injective
      simp only [Equiv.apply_symm_apply]
      change _ = homMk (nerveArrowEdge ((nerveHomotopyHomEquiv e d).symm _ ≫
        (nerveHomotopyHomEquiv d c).symm _))
      have hhom : ∀ {a b b' : C} (g₁ : a ⟶ b) (g₂ : b ⟶ b'),
          homMk (nerveArrowEdge (g₁ ≫ g₂)) =
            homMk (nerveArrowEdge g₁) ≫ homMk (nerveArrowEdge g₂) := fun g₁ g₂ ↦
        (HomotopyCategory.homMk_comp_homMk
          (Edge.CompStruct.mk (ComposableArrows.mk₂ g₁ g₂)
            (nerve.δ₂_mk₂_eq g₁ g₂) (nerve.δ₀_mk₂_eq g₁ g₂) (nerve.δ₁_mk₂_eq g₁ g₂))).symm
      rw [hhom]
      change _ = (nerveHomotopyHomEquiv e d) ((nerveHomotopyHomEquiv e d).symm _) ≫
        (nerveHomotopyHomEquiv d c) ((nerveHomotopyHomEquiv d c).symm _)
      simp
    change S.arrows ((nerveHomotopyHomEquiv e c).symm (eqToHom hz.symm ≫ h ≫ f))
    rw [hcomp]
    exact S.downward_closed hf _

private theorem nerveSieveOfSieve_mem (J : GrothendieckTopology C) {c : C} {S : Sieve c}
    (hS : S ∈ J c) :
    sieveEquivObjectSieve (nerveObj c) (nerveSieveOfSieve S) ∈
      (nerveTopology J).sieves (nerveObj c) := by
  let eC := Cat.equivOfIso (asIso (nerveAdjunction.counit.app (Cat.of C)))
  change nerveSieveOfSieve S ∈
    (infinityGrothendieckTopologyEquivHomotopy (nerve C)) (nerveTopology J)
      (HomotopyCategory.mk (nerveObj c))
  have hEquiv : (infinityGrothendieckTopologyEquivHomotopy (nerve C)) (nerveTopology J) =
      (grothendieckTopologyEquivOfEquivalence eC).symm J := by
    unfold nerveTopology infinityGrothendieckTopologyNerveEquiv
    exact Equiv.apply_symm_apply _ _
  rw [hEquiv]
  have hc_eq : eC.functor.obj (HomotopyCategory.mk (nerveObj c)) = c := counit_obj_nerveObj c
  have hpull := J.pullback_stable (eqToHom hc_eq) hS
  refine J.superset_covering ?_ hpull
  intro d g hg
  change S.arrows (g ≫ eqToHom hc_eq) at hg
  change (nerveSieveOfSieve S).arrows
    (eC.inverse.map g ≫ eC.unitInv.app (HomotopyCategory.mk (nerveObj c)))
  let y : (nerve C).HomotopyCategory := eC.inverse.obj d
  let d' := (HomotopyCategory.objEquiv y).obj 0
  have hy : y = HomotopyCategory.mk (nerveObj d') := by
    rw [← nerveObj_eq_mk₀ (HomotopyCategory.objEquiv y)]
    exact (HomotopyCategory.objEquiv.symm_apply_apply y).symm
  have hval : (nerveHomotopyHomEquiv d' c).symm
      (eqToHom hy.symm ≫ eC.inverse.map g ≫ eC.unitInv.app (HomotopyCategory.mk (nerveObj c))) =
      (eqToHom (counit_obj_nerveObj d').symm ≫ eC.functor.map (eqToHom hy.symm) ≫
        eC.counit.app d) ≫ (g ≫ eqToHom hc_eq) := by
    dsimp only [nerveHomotopyHomEquiv, Equiv.coe_fn_symm_mk]
    simp only [Functor.map_comp, Category.assoc]
    congr 2
    have htri : eC.functor.map (eC.unitInv.app (HomotopyCategory.mk (nerveObj c))) =
        eC.counit.app (eC.functor.obj (HomotopyCategory.mk (nerveObj c))) := by
      apply (cancel_epi (eC.functor.map (eC.unit.app (HomotopyCategory.mk (nerveObj c))))).1
      rw [← Functor.map_comp, eC.unitIso.hom_inv_id_app]
      exact (CategoryTheory.Functor.map_id _ _).trans (eC.functor_unit_comp _).symm
    have hnat := eC.counit.naturality g
    calc eC.functor.map (eC.inverse.map g) ≫
          eC.functor.map (eC.unitInv.app (HomotopyCategory.mk (nerveObj c))) ≫ eqToHom hc_eq
        = ((eC.inverse ⋙ eC.functor).map g ≫
            eC.counit.app (eC.functor.obj (HomotopyCategory.mk (nerveObj c)))) ≫ eqToHom hc_eq := by
              rw [htri, Category.assoc]; rfl
      _ = eC.counit.app d ≫ g ≫ eqToHom hc_eq := by
            rw [hnat, Category.assoc]; rfl
  change S.arrows ((nerveHomotopyHomEquiv d' c).symm
    (eqToHom hy.symm ≫ eC.inverse.map g ≫ eC.unitInv.app (HomotopyCategory.mk (nerveObj c))))
  rw [hval]
  exact S.downward_closed hg _

private theorem sieveOfNerveSieve_mem (J : GrothendieckTopology C) {c : C}
    (R : Sieve (HomotopyCategory.mk (nerveObj c)))
    (hR : sieveEquivObjectSieve (nerveObj c) R ∈ (nerveTopology J).sieves (nerveObj c)) :
    { arrows := fun d g ↦ R.arrows (homMk (nerveArrowEdge g))
      downward_closed := fun {d e} {g} hg h ↦ by
        have hcomp : homMk (nerveArrowEdge (h ≫ g)) =
            homMk (nerveArrowEdge h) ≫ homMk (nerveArrowEdge g) :=
          (HomotopyCategory.homMk_comp_homMk
            (Edge.CompStruct.mk (ComposableArrows.mk₂ h g)
              (nerve.δ₂_mk₂_eq h g) (nerve.δ₀_mk₂_eq h g) (nerve.δ₁_mk₂_eq h g))).symm
        rw [hcomp]; exact R.downward_closed hg _ } ∈ J c := by
  let eC := Cat.equivOfIso (asIso (nerveAdjunction.counit.app (Cat.of C)))
  have hRHo : R ∈ (infinityGrothendieckTopologyEquivHomotopy (nerve C)) (nerveTopology J)
      (HomotopyCategory.mk (nerveObj c)) := hR
  have hEquiv : (infinityGrothendieckTopologyEquivHomotopy (nerve C)) (nerveTopology J) =
      (grothendieckTopologyEquivOfEquivalence eC).symm J := by
    unfold nerveTopology infinityGrothendieckTopologyNerveEquiv
    exact Equiv.apply_symm_apply _ _
  rw [hEquiv] at hRHo
  have hc_eq : eC.functor.obj (HomotopyCategory.mk (nerveObj c)) = c := counit_obj_nerveObj c
  have hpull := J.pullback_stable (eqToHom hc_eq.symm) hRHo
  refine J.superset_covering ?_ hpull
  intro d g hg
  change R.arrows (eC.inverse.map (g ≫ eqToHom hc_eq.symm) ≫
    eC.unitInv.app (HomotopyCategory.mk (nerveObj c))) at hg
  have hnat : eC.functor.map (homMk (nerveArrowEdge g)) =
      eqToHom (counit_obj_nerveObj d) ≫ g ≫ eqToHom hc_eq.symm := by
    have h1 := counit_map_nerveArrowEdge g
    calc eC.functor.map (homMk (nerveArrowEdge g))
        = eqToHom (counit_obj_nerveObj d) ≫
            (eqToHom (counit_obj_nerveObj d).symm ≫
              eC.functor.map (homMk (nerveArrowEdge g)) ≫ eqToHom hc_eq) ≫
            eqToHom hc_eq.symm := by simp
      _ = eqToHom (counit_obj_nerveObj d) ≫ g ≫ eqToHom hc_eq.symm := by
            rw [show eC.functor.map (homMk (nerveArrowEdge g)) =
              (nerveAdjunction.counit.app (Cat.of C)).toFunctor.map
                (homMk (nerveArrowEdge g)) from rfl, h1]
  have h2 := R.downward_closed hg
    (eC.unit.app (HomotopyCategory.mk (nerveObj d)) ≫
      eC.inverse.map (eqToHom (counit_obj_nerveObj d)))
  have h3 : (eC.unit.app (HomotopyCategory.mk (nerveObj d)) ≫
      eC.inverse.map (eqToHom (counit_obj_nerveObj d))) ≫
      (eC.inverse.map (g ≫ eqToHom hc_eq.symm) ≫
        eC.unitInv.app (HomotopyCategory.mk (nerveObj c))) =
      homMk (nerveArrowEdge g) := by
    apply eC.functor.map_injective
    simp [hnat, Functor.map_comp, Category.assoc]
  rwa [h3] at h2

/-- **Pointwise Kan fibration `0`-simplex local lifts ↔ `SiteSheaves.IsLocallySurjective`.** -/
theorem hasLocalZeroLifts_iff_isLocallySurjective
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (J : GrothendieckTopology C)
    (s : (Δ[1] : SSet.{u + 1}) ⟶ bifibrantNerve I)
    (hfib : ∀ c : C, Fibration ((edgePresheafMap I s).app (op c))) :
    HasLocalZeroLifts J (edgePresheafMap I s) ↔
      SiteSheaves.IsLocallySurjective (nerveTopology J)
        (edgeOfMap (s ≫ injectivePresheafComparison C I hIcof hIw)) := by
  let θ := injectivePresheafComparison C I hIcof hIw
  let p := edgePresheafMap I s
  let E := vertexPresheaf I (edgeSource s)
  let D := vertexPresheaf I (edgeTarget s)
  have hSrc : (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨0⟩⟩)).val = E :=
    (vertexPresheaf_edgeSource I s).symm
  have hTgt : (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨1⟩⟩)).val = D :=
    (vertexPresheaf_edgeTarget I s).symm
  rw [SiteSheaves.isLocallySurjective_iff_forall_π₀]
  -- Helper: relate mapπ₀ of kanValueMap / kanRestriction with p / D
  have hMap_eq : ∀ {c d : C} (g : d ⟶ c) (y : (D.obj (op c)) _⦋0⦌),
      (mapπ₀ (presheaves.kanRestriction (θ.app (op ⦋0⦌) (edgeTarget s)) (nerveArrowEdge g)).hom
          (π₀.mk ((eqToHom (kanValue_injectivePresheafComparison_obj I hIcof hIw
            (edgeTarget s) c).symm).app (op ⦋0⦌) y)) ∈
        Set.range (mapπ₀ (presheaves.kanValueMap (edgeOfMap (s ≫ θ)) (nerveObj d)).hom)) ↔
      (π₀.mk ((eqToHom (congrArg (fun Q : Cᵒᵖ ⥤ SSet.{u} ↦ Q.obj (op d)) hTgt.symm)).app (op ⦋0⦌)
          ((D.map g.op).app (op ⦋0⦌) y)) ∈
        Set.range (mapπ₀ (p.app (op d)))) := by
    intro c d g y
    have hVal := kanValueMap_injectivePresheafComparison_hom I hIcof hIw s d
    have hRes := kanRestriction_injectivePresheafComparison_hom I hIcof hIw (edgeTarget s) g
    have h1 : ∀ {X Y X' Y' Z : SSet.{u}}
        (hX : X = X') (hY : Y = Y') (hZ : Z = D.obj (op c)) (hYd : Y = D.obj (op d))
        (q : X' ⟶ Y') (y₀ : (D.obj (op c)) _⦋0⦌),
        (mapπ₀ (eqToHom hZ ≫ D.map g.op ≫ eqToHom hYd.symm)
            (π₀.mk ((eqToHom hZ.symm).app (op ⦋0⦌) y₀)) ∈
          Set.range (mapπ₀ (eqToHom hX ≫ q ≫ eqToHom hY.symm))) ↔
        (π₀.mk ((eqToHom (hYd.symm.trans hY)).app (op ⦋0⦌) ((D.map g.op).app (op ⦋0⦌) y₀)) ∈
          Set.range (mapπ₀ q)) := by
      rintro _ _ _ _ _ rfl rfl rfl rfl q y₀
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id, mapπ₀_mk]
      rfl
    have hres_s : (presheaves.kanRestriction (edgeTarget (s ≫ θ)) (nerveArrowEdge g)).hom =
        (presheaves.kanRestriction (θ.app (op ⦋0⦌) (edgeTarget s)) (nerveArrowEdge g)).hom := rfl
    rw [hVal, hRes]
    exact h1
      ((kanValue_injectivePresheafComparison_obj I hIcof hIw (edgeSource s) d).trans
        (congrArg (fun Q : Cᵒᵖ ⥤ SSet.{u} ↦ Q.obj (op d)) (vertexPresheaf_edgeSource I s)))
      ((kanValue_injectivePresheafComparison_obj I hIcof hIw (edgeTarget s) d).trans
        (congrArg (fun Q : Cᵒᵖ ⥤ SSet.{u} ↦ Q.obj (op d)) (vertexPresheaf_edgeTarget I s)))
      (kanValue_injectivePresheafComparison_obj I hIcof hIw (edgeTarget s) c)
      (kanValue_injectivePresheafComparison_obj I hIcof hIw (edgeTarget s) d)
      (p.app (op d)) y
  change HasLocalZeroLifts J p ↔
    ∀ (c₀ : (nerve C) _⦋0⦌) (σ : π₀ (presheaves.kanValue (θ.app (op ⦋0⦌) (edgeTarget s)) c₀).obj),
      ∃ R : Sieve (HomotopyCategory.mk c₀),
        (sieveEquivObjectSieve c₀) R ∈ (nerveTopology J).sieves c₀ ∧
          ∀ (d₀ : (nerve C) _⦋0⦌) (g : (nerve C).Edge d₀ c₀), R.arrows (homMk g) →
            mapπ₀ (presheaves.kanRestriction (θ.app (op ⦋0⦌) (edgeTarget s)) g).hom σ ∈
              Set.range (mapπ₀ (presheaves.kanValueMap (edgeOfMap (s ≫ θ)) d₀).hom)
  constructor
  · intro hZero c₀ σ
    obtain ⟨c, rfl⟩ : ∃ c : C, c₀ = nerveObj c := ⟨c₀.obj 0, nerveObj_eq_mk₀ c₀⟩
    obtain ⟨v₀, rfl⟩ := π₀.mk_surjective σ
    let yD : (D.obj (op c)) _⦋0⦌ :=
      (eqToHom (kanValue_injectivePresheafComparison_obj I hIcof hIw (edgeTarget s) c)).app (op ⦋0⦌) v₀
    let y : ((ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨1⟩⟩)).val.obj (op c)) _⦋0⦌ :=
      (eqToHom (congrArg (fun Q : Cᵒᵖ ⥤ SSet.{u} ↦ Q.obj (op c)) hTgt.symm)).app (op ⦋0⦌) yD
    have hS := hZero c y
    refine ⟨_, nerveSieveOfSieve_mem J hS, fun d₀ g hg ↦ ?_⟩
    obtain ⟨d, rfl⟩ : ∃ d : C, d₀ = nerveObj d := ⟨d₀.obj 0, nerveObj_eq_mk₀ d₀⟩
    obtain ⟨g', hg'⟩ : ∃ g' : d ⟶ c, homMk g = homMk (nerveArrowEdge g') :=
      ⟨(nerveHomotopyHomEquiv d c).symm (homMk g), ((nerveHomotopyHomEquiv d c).apply_symm_apply _).symm⟩
    have hgedge : g = nerveArrowEdge g' := by
      have h0' : g.edge.obj 0 = d := congrArg (fun x : ComposableArrows C 0 ↦ x.obj 0) g.src_eq
      have h1' : g.edge.obj 1 = c := congrArg (fun x : ComposableArrows C 0 ↦ x.obj 0) g.tgt_eq
      let g₀ : d ⟶ c := eqToHom h0'.symm ≫ g.edge.hom ≫ eqToHom h1'
      have hg₀ : g = nerveArrowEdge g₀ := Edge.ext (ComposableArrows.ext
        (fun i ↦ by fin_cases i <;> assumption)
        (fun i hi ↦ by simp at hi; subst hi; simp [nerveArrowEdge, g₀]))
      rw [hg₀] at hg'
      have : g₀ = g' := (nerveHomotopyHomEquiv d c).injective hg'
      rw [hg₀, this]
    subst hgedge
    have hgS : ∃ x, (p.app (op d)).app (op ⦋0⦌) x =
        ((ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨1⟩⟩)).val.map g'.op).app (op ⦋0⦌) y := by
      have h0 : (nerveHomotopyHomEquiv d c).symm (eqToHom rfl ≫ homMk (nerveArrowEdge g')) = g' := by
        rw [eqToHom_refl, Category.id_comp]
        exact (nerveHomotopyHomEquiv d c).symm_apply_apply g'
      exact h0 ▸ hg
    obtain ⟨x, hx⟩ := hgS
    have hv₀ : v₀ = (eqToHom (kanValue_injectivePresheafComparison_obj I hIcof hIw
        (edgeTarget s) c).symm).app (op ⦋0⦌) yD := by
      have hinv : ∀ {X Y : SSet.{u}} (hXY : X = Y) (w : X _⦋0⦌),
          w = (eqToHom hXY.symm).app (op ⦋0⦌) ((eqToHom hXY).app (op ⦋0⦌) w) := by
        rintro _ _ rfl w; simp
      exact hinv _ v₀
    refine Eq.mpr (congrArg (fun z ↦ mapπ₀ (presheaves.kanRestriction (θ.app (op ⦋0⦌) (edgeTarget s))
        (nerveArrowEdge g')).hom (π₀.mk z) ∈
        Set.range (mapπ₀ (presheaves.kanValueMap (edgeOfMap (s ≫ θ)) (nerveObj d)).hom)) hv₀) ?_
    exact (hMap_eq g' yD).2 (by
      refine ⟨π₀.mk x, ?_⟩
      rw [mapπ₀_mk, hx]
      congr 1
      have hnat : ∀ {P Q : Cᵒᵖ ⥤ SSet.{u}} (hPQ : P = Q) (w : (P.obj (op c)) _⦋0⦌),
          (Q.map g'.op).app (op ⦋0⦌) ((eqToHom (congrArg (fun R : Cᵒᵖ ⥤ SSet.{u} ↦ R.obj (op c)) hPQ)).app (op ⦋0⦌) w) =
            (eqToHom (congrArg (fun R : Cᵒᵖ ⥤ SSet.{u} ↦ R.obj (op d)) hPQ)).app (op ⦋0⦌)
              ((P.map g'.op).app (op ⦋0⦌) w) := by
        rintro _ _ rfl w; simp
      exact hnat hTgt.symm yD)
  · intro hLoc c y
    let yD : (D.obj (op c)) _⦋0⦌ :=
      (eqToHom (congrArg (fun Q : Cᵒᵖ ⥤ SSet.{u} ↦ Q.obj (op c)) hTgt)).app (op ⦋0⦌) y
    let σ : π₀ (presheaves.kanValue (θ.app (op ⦋0⦌) (edgeTarget s)) (nerveObj c)).obj :=
      π₀.mk ((eqToHom (kanValue_injectivePresheafComparison_obj I hIcof hIw
        (edgeTarget s) c).symm).app (op ⦋0⦌) yD)
    obtain ⟨R, hR, hRlift⟩ := hLoc (nerveObj c) σ
    refine J.superset_covering ?_ (sieveOfNerveSieve_mem J R hR)
    intro d g hg
    have hmem : mapπ₀ (presheaves.kanRestriction (θ.app (op ⦋0⦌) (edgeTarget s))
        (nerveArrowEdge g)).hom σ ∈
        Set.range (mapπ₀ (presheaves.kanValueMap (edgeOfMap (s ≫ θ)) (nerveObj d)).hom) :=
      hRlift (nerveObj d) (nerveArrowEdge g) hg
    rw [hMap_eq g yD] at hmem
    obtain ⟨z, hz⟩ := hmem
    obtain ⟨x₀, rfl⟩ := π₀.mk_surjective z
    rw [mapπ₀_mk] at hz
    have hnat : ∀ {P Q : Cᵒᵖ ⥤ SSet.{u}} (hPQ : P = Q) (w : (P.obj (op c)) _⦋0⦌),
        (eqToHom (congrArg (fun R : Cᵒᵖ ⥤ SSet.{u} ↦ R.obj (op d)) hPQ.symm)).app (op ⦋0⦌)
          ((Q.map g.op).app (op ⦋0⦌)
            ((eqToHom (congrArg (fun R : Cᵒᵖ ⥤ SSet.{u} ↦ R.obj (op c)) hPQ)).app (op ⦋0⦌) w)) =
          (P.map g.op).app (op ⦋0⦌) w := by
      rintro _ _ rfl w; simp
    rw [hnat hTgt y] at hz
    have hKanD : ((ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨1⟩⟩)).val.obj (op d)).KanComplex := by
      rw [hTgt, ← kanValue_injectivePresheafComparison_obj I hIcof hIw (edgeTarget s) d]
      exact (presheaves.kanValue _ _).property
    obtain ⟨e⟩ := exists_edge_of_sameComponent_kan hz
    -- Lift the edge e along the Kan fibration p.app (op d) starting at x₀
    have hδ1_anod : anodyneExtensions (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
      (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).2
        ⟨inferInstance, simplicialGeometricWeakEquivalences_stdSimplex _⟩
    have hlp : HasLiftingProperty (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
        (p.app (op d)) :=
      (SSet.anodyneExtensions_eq_llp_rlp ▸ hδ1_anod) (p.app (op d))
        ((SSet.modelCategoryQuillen.fibration_iff _).1 (hfib d))
    have hsq : CommSq (SSet.yonedaEquiv.symm x₀) (stdSimplex.δ (1 : Fin 2)) (p.app (op d))
        (SSet.yonedaEquiv.symm e.edge) := by
      refine ⟨SSet.yonedaEquiv.injective ?_⟩
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact e.src_eq.symm
    let liftEdge := hsq.lift
    refine ⟨SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ liftEdge), ?_⟩
    have hfac := congrArg (fun φ ↦ SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ φ)) hsq.fac_right
    rw [← Category.assoc, SSet.yonedaEquiv_comp] at hfac
    rw [hfac, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact e.tgt_eq

end LocalModelStructure

end

end HigherToposTheory
