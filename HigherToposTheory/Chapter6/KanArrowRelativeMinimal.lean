/-
The cylinder extensions use the boundary-family API of
LeanFormalizations/Quasicategories/CylinderMappingFiberKan.lean, and follow
the lifting argument in LeanFormalizations/Quasicategories/LeftFibrationStrictCap.lean
at add9228c0df77a23adcc9653d123929c556bdde1.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import HigherToposTheory.Chapter2.MinimalKanFibrations
import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter2.MinimalModels
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import all HigherToposTheory.Chapter2.MinimalInnerFibrations
import HigherToposTheory.Chapter2.OrdinaryAnodyneProducts
import all LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# Relative minimal Kan fibrations

The relative minimality step in
[HTT Lemma 6.1.3.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=567)
works over the actual base, including when it is an arbitrary simplicial set.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories (boundaryOneFamily boundaryEndpointSimplex
  boundaryOne_is_endpoint boundaryOneFamily_app_endpoint)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

private theorem boundaryFamily_hom_ext {B C : SSet.{u}}
    {f g : B ⊗ (∂Δ[1] : SSet.{u}) ⟶ C}
    (h : ∀ (d : SimplexCategoryᵒᵖ) (b : B.obj d) (i : Fin 2),
      f.app d (b, boundaryEndpointSimplex i) = g.app d (b, boundaryEndpointSimplex i)) :
    f = g := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨b, s⟩
  rw [boundaryOne_is_endpoint s]
  exact h d b _

private theorem cylinder_endpoints_of_boundary {B C : SSet.{u}} {k : B ⊗ Δ[1] ⟶ C}
    {f g : B ⟶ C} (h : (B ◁ (boundary 1).ι) ≫ k = boundaryOneFamily f g) :
    ι₀ ≫ k = f ∧ ι₁ ≫ k = g := by
  have he (i : Fin 2) :
      lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ k =
        if i = 0 then f else g := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro b
    let v : (B ⊗ (∂Δ[1] : SSet.{u})).obj d := (b, boundaryEndpointSimplex i)
    have hv := ConcreteCategory.congr_hom (NatTrans.congr_app h d) v
    change k.app d (b, v.2.1) = (boundaryOneFamily f g).app d v at hv
    change k.app d (b, v.2.1) = _
    exact hv.trans (boundaryOneFamily_app_endpoint _ _ i b)
  exact ⟨he 0, he 1⟩

private theorem boundaryFamily_comp {B C S : SSet.{u}} {f g : B ⟶ C} {p : C ⟶ S}
    {v : B ⟶ S} (hf : f ≫ p = v) (hg : g ≫ p = v) :
    boundaryOneFamily f g ≫ p = (B ◁ (boundary 1).ι) ≫ fst B Δ[1] ≫ v := by
  apply boundaryFamily_hom_ext
  intro d b i
  change p.app d ((boundaryOneFamily f g).app d (b, boundaryEndpointSimplex i)) = v.app d b
  rw [boundaryOneFamily_app_endpoint]
  split
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hf d) b
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hg d) b

private theorem exists_cylinder_over_trivialFibration {B C S : SSet.{u}}
    (p : C ⟶ S) (hp : trivialFibrations SSet.{u} p) (f g : B ⟶ C)
    (h : f ≫ p = g ≫ p) :
    ∃ k : B ⊗ Δ[1] ⟶ C, ι₀ ≫ k = f ∧ ι₁ ≫ k = g ∧
      k ≫ p = fst B Δ[1] ≫ f ≫ p := by
  let s : CommSq (boundaryOneFamily f g) (B ◁ (boundary 1).ι) p (fst B Δ[1] ≫ f ≫ p) :=
    ⟨boundaryFamily_comp rfl h.symm⟩
  rw [← cofibrations_rlp] at hp
  let : Cofibration (B ◁ (boundary 1).ι) :=
    (SSet.modelCategoryQuillen.cofibration_iff _).2 (by
      rw [NatTrans.mono_iff_mono_app]
      intro d
      rw [mono_iff_injective]
      rintro ⟨b, x⟩ ⟨c, y⟩ hxy
      change (b, x.val) = (c, y.val) at hxy
      have hb := congrArg (fun v : B.obj d × (Δ[1] : SSet.{u}).obj d ↦ v.1) hxy
      have hx := congrArg (fun v : B.obj d × (Δ[1] : SSet.{u}).obj d ↦ v.2) hxy
      exact Prod.ext hb (Subtype.ext hx))
  let : s.HasLift := (hp _ (mem_cofibrations _)).sq_hasLift s
  obtain ⟨h₀, h₁⟩ := cylinder_endpoints_of_boundary s.fac_left
  exact ⟨s.lift, h₀, h₁, s.fac_right⟩

private theorem exists_cylinder_leftInverse_over {X Y S : SSet.{u}}
    {p : X ⟶ S} {q : Y ⟶ S} [Fibration p]
    (f : X ⟶ Y) (hf : f ≫ q = p) [WeakEquivalence f] :
    ∃ (g : Y ⟶ X) (H : X ⊗ Δ[1] ⟶ X), ι₀ ≫ H = f ≫ g ∧ ι₁ ≫ H = 𝟙 X ∧
      H ≫ p = fst X Δ[1] ≫ p := by
  let R := MorphismProperty.factorizationData (cofibrations SSet.{u})
    (trivialFibrations SSet.{u}) f
  let : WeakEquivalence R.p := ((mem_trivialFibrations_iff _).1 R.hp).2
  let : WeakEquivalence R.i := weakEquivalence_of_postcomp_of_fac R.fac
  let : Cofibration R.i := (cofibration_iff _).2 R.hi
  let ret : CommSq (𝟙 X) R.i p (R.p ≫ q) := ⟨by rw [Category.id_comp, ← Category.assoc, R.fac, hf]⟩
  let : ret.HasLift := inferInstance
  let sec : CommSq (initial.to R.Z) (initial.to Y) R.p (𝟙 Y) :=
    ⟨initialIsInitial.hom_ext _ _⟩
  let : Cofibration (initial.to Y) := (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance
  let : Fibration R.p := ((mem_trivialFibrations_iff _).1 R.hp).1
  let : sec.HasLift := inferInstance
  have h : (f ≫ sec.lift) ≫ R.p = R.i ≫ R.p := by rw [Category.assoc, sec.fac_right,
    Category.comp_id, R.fac]
  obtain ⟨H, h₀, h₁, hbase⟩ := exists_cylinder_over_trivialFibration R.p R.hp
    (f ≫ sec.lift) R.i h
  refine ⟨sec.lift ≫ ret.lift, H ≫ ret.lift, ?_, ?_, ?_⟩
  · rw [← Category.assoc, h₀, Category.assoc]
  · rw [← Category.assoc, h₁, ret.fac_left]
  · rw [Category.assoc, ret.fac_right, ← Category.assoc H, hbase,
      Category.assoc (fst X Δ[1]), Category.assoc f, sec.fac_right,
      Category.comp_id, hf]

private theorem eq_of_relative_cylinders {X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsMinimalKanFibration p) (n : ℕ) (H₁ H₂ : Δ[n] ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ H₁ = ι₀ ≫ H₂)
    (hbd : ((boundary n).ι ▷ Δ[1]) ≫ H₁ = ((boundary n).ι ▷ Δ[1]) ≫ H₂)
    (v : (Δ[n] : SSet.{u}) ⟶ S)
    (h₁ : H₁ ≫ p = fst _ _ ≫ v) (h₂ : H₂ ≫ p = fst _ _ ≫ v) :
    ι₁ ≫ H₁ = ι₁ ≫ H₂ := by
  let j := (boundary n).ι
  let i := (horn (n := 2) (0 : Fin 3)).ι
  let K := ((∂Δ[n] : SSet.{u}) ◁ stdSimplex.σ (1 : Fin 2)) ≫ (j ▷ Δ[1]) ≫ H₁
  let G := hornGlue H₁ H₂ h₀
  let Q := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) j i
  have hK (k : Fin 3) (hk : k = 1 ∨ k = 2) :
      ((∂Δ[n] : SSet.{u}) ◁ stdSimplex.δ k) ≫ K = (j ▷ Δ[1]) ≫ H₁ := by
    have hσ : stdSimplex.δ k ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ := by
      rcases hk with rfl | rfl
      · exact δ₁_σ₁
      · exact δ₂_σ₁
    dsimp only [K]
    rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hσ,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have he : (j ▷ (Λ[2, 0] : SSet.{u})) ≫ G = ((∂Δ[n] : SSet.{u}) ◁ i) ≫ K := by
    apply hornGlue_hom_ext
    · rw [whisker_exchange_assoc, show (_ ◁ horn₂₀.ι₀₁) ≫ G = H₁ from
        whiskerLeft_ι₀₁_hornGlue H₁ H₂ h₀, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
      exact (hK 2 (.inr rfl)).symm
    · rw [whisker_exchange_assoc, show (_ ◁ horn₂₀.ι₀₂) ≫ G = H₂ from
        whiskerLeft_ι₀₂_hornGlue H₁ H₂ h₀, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
      exact hbd.symm.trans (hK 1 (.inl rfl)).symm
  let top := Q.isPushout.desc G K he
  let base := fst (Δ[n] : SSet.{u}) Δ[2] ≫ v
  have hG : G ≫ p = fst _ _ ≫ v := by
    apply hornGlue_hom_ext
    · rw [← Category.assoc, show (_ ◁ horn₂₀.ι₀₁) ≫ G = H₁ from
        whiskerLeft_ι₀₁_hornGlue H₁ H₂ h₀, h₁, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
    · rw [← Category.assoc, show (_ ◁ horn₂₀.ι₀₂) ≫ G = H₂ from
        whiskerLeft_ι₀₂_hornGlue H₁ H₂ h₀, h₂, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  have sq : CommSq top Q.ι p base := ⟨by
    apply Q.isPushout.hom_ext
    · rw [← Category.assoc, Q.isPushout.inl_desc, ← Category.assoc Q.inl, Q.inl_ι]
      change G ≫ p = (_ ◁ i) ≫ fst _ _ ≫ v
      rw [hG, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
    · rw [← Category.assoc, Q.isPushout.inr_desc, ← Category.assoc Q.inr, Q.inr_ι]
      change K ≫ p = (j ▷ Δ[2]) ≫ fst _ _ ≫ v
      simp [K, Category.assoc, h₁, CartesianMonoidalCategory.whiskerLeft_fst_assoc,
        CartesianMonoidalCategory.whiskerRight_fst_assoc]⟩
  have hi : anodyneExtensions i := by
    rw [anodyneExtensions_eq_llp_rlp]
    exact MorphismProperty.le_llp_rlp _ _ (modelCategoryQuillen.horn_ι_mem_J 2 0)
  let : Fibration p := hp.1
  let : sq.HasLift := ((anodyneExtensions_pushoutObjObjι Q hi) p (mem_fibrations p)).sq_hasLift sq
  have hT : (Δ[n] ◁ i) ≫ sq.lift = G := by
    change ((curriedTensor SSet.{u}).obj Δ[n]).map i ≫ sq.lift = G
    rw [← Q.inl_ι, Category.assoc, sq.fac_left, Q.isPushout.inl_desc]
  have hTbd : (j ▷ Δ[2]) ≫ sq.lift = K := by
    change ((curriedTensor SSet.{u}).map j).app Δ[2] ≫ sq.lift = K
    rw [← Q.inr_ι, Category.assoc, sq.fac_left, Q.isPushout.inr_desc]
  have hT₂ : (Δ[n] ◁ stdSimplex.δ 2) ≫ sq.lift = H₁ := by
    rw [show stdSimplex.δ (2 : Fin 3) = horn₂₀.ι₀₁ ≫ i by simp [i],
      MonoidalCategory.whiskerLeft_comp, Category.assoc, hT, whiskerLeft_ι₀₁_hornGlue]
  have hT₁ : (Δ[n] ◁ stdSimplex.δ 1) ≫ sq.lift = H₂ := by
    rw [show stdSimplex.δ (1 : Fin 3) = horn₂₀.ι₀₂ ≫ i by simp [i],
      MonoidalCategory.whiskerLeft_comp, Category.assoc, hT, whiskerLeft_ι₀₂_hornGlue]
  have hv : fst (Δ[n] : SSet.{u}) Δ[1] ≫ v = fst _ _ ≫ (ι₁ ≫ H₁) ≫ p := by
    rw [Category.assoc ι₁, h₁, ι₁_fst_assoc]
  refine hp.2 n _ _ ⟨(Δ[n] ◁ stdSimplex.δ 0) ≫ sq.lift, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, ι₀_whiskerLeft_δ₀, Category.assoc, hT₂]
  · rw [← Category.assoc, ι₁_whiskerLeft_δ₀, Category.assoc, hT₁]
  · rw [Category.assoc, sq.fac_right, CartesianMonoidalCategory.whiskerLeft_fst_assoc, hv]
  · rw [← whisker_exchange_assoc, hTbd]
    dsimp only [K]
    rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, whiskerLeft_δ₀_σ₁,
      Category.assoc, ι₁_comp_assoc]

private theorem mono_of_minimalKan_over {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    (hp : IsMinimalKanFibration p) (f : X ⟶ Y) (hf : f ≫ q = p) [WeakEquivalence f] :
    Mono f := by
  let : Fibration p := hp.1
  obtain ⟨g, H, h₀, h₁, hbase⟩ := exists_cylinder_leftInverse_over f hf
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with | _ n => ?_
  rw [mono_iff_injective]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro σ σ' hσ
    let a := SSet.yonedaEquiv.symm σ
    let b := SSet.yonedaEquiv.symm σ'
    have hf' : a ≫ f = b ≫ f := by
      exact SSet.yonedaEquiv.injective (by simpa [a, b, SSet.yonedaEquiv_comp] using hσ)
    have hbd : (boundary n).ι ≫ a = (boundary n).ι ≫ b := by
      cases n with
      | zero => exact boundary.hom_ext₀
      | succ m =>
        apply boundary.hom_ext
        intro i
        rw [← Category.assoc, ← Category.assoc, boundary.ι_ι]
        change stdSimplex.δ i ≫ SSet.yonedaEquiv.symm σ =
          stdSimplex.δ i ≫ SSet.yonedaEquiv.symm σ'
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
        congr 1
        apply ih m (Nat.lt_succ_self m)
        rw [SSet.δ_naturality_apply, SSet.δ_naturality_apply]
        exact congrArg _ hσ
    have hp' : a ≫ p = b ≫ p := by rw [← hf, ← Category.assoc, hf', Category.assoc]
    have he := eq_of_relative_cylinders hp n ((a ▷ Δ[1]) ≫ H) ((b ▷ Δ[1]) ≫ H)
      (by rw [ι₀_comp_assoc, ι₀_comp_assoc, h₀, ← Category.assoc, ← Category.assoc, hf'])
      (by rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, hbd])
      (a ≫ p)
      (by rw [Category.assoc, hbase, CartesianMonoidalCategory.whiskerRight_fst_assoc])
      (by rw [Category.assoc, hbase, CartesianMonoidalCategory.whiskerRight_fst_assoc, ← hp'])
    rw [ι₁_comp_assoc, ι₁_comp_assoc, h₁, Category.comp_id, Category.comp_id] at he
    exact SSet.yonedaEquiv.symm.injective he

private theorem relative_deformation_of_anodyne {X Y S : SSet.{u}}
    {p : X ⟶ S} {q : Y ⟶ S} [Fibration p] [Fibration q]
    (f : X ⟶ Y) (hf : f ≫ q = p) [Mono f] (h : anodyneExtensions f) :
    ∃ (g : Y ⟶ X) (H : Y ⊗ Δ[1] ⟶ Y),
      f ≫ g = 𝟙 _ ∧ g ≫ p = q ∧ ι₀ ≫ H = 𝟙 _ ∧ ι₁ ≫ H = g ≫ f ∧
        H ≫ q = fst _ _ ≫ q ∧ (f ▷ Δ[1]) ≫ H = fst _ _ ≫ f := by
  let s : CommSq (𝟙 X) f p q := ⟨by rw [Category.id_comp, hf]⟩
  let : s.HasLift := (h p (mem_fibrations p)).sq_hasLift s
  let g := s.lift
  have hgf : (g ≫ f) ≫ q = q := by rw [Category.assoc, hf, s.fac_right]
  let b := boundaryOneFamily (𝟙 Y) (g ≫ f)
  let d := fst X Δ[1] ≫ f
  let j := (boundary 1).ι
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) f j
  have hd : (f ▷ (∂Δ[1] : SSet.{u})) ≫ b = (X ◁ j) ≫ d := by
    apply boundaryFamily_hom_ext
    intro k x v
    have hfg : f ≫ g ≫ f = f := by rw [← Category.assoc, s.fac_left, Category.id_comp]
    change (boundaryOneFamily (𝟙 Y) (g ≫ f)).app k (f.app k x, boundaryEndpointSimplex v) =
      f.app k x
    rw [boundaryOneFamily_app_endpoint]
    split
    · rfl
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hfg k) x
  let top := P.isPushout.desc b d hd
  let sq : CommSq top P.ι q (fst Y Δ[1] ≫ q) := ⟨by
    apply P.isPushout.hom_ext
    · rw [← Category.assoc, P.isPushout.inl_desc, ← Category.assoc P.inl, P.inl_ι]
      exact boundaryFamily_comp (Category.id_comp q) hgf
    · rw [← Category.assoc, P.isPushout.inr_desc, ← Category.assoc P.inr, P.inr_ι]
      change (fst X Δ[1] ≫ f) ≫ q = (f ▷ Δ[1]) ≫ fst Y Δ[1] ≫ q
      rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst_assoc]⟩
  let : sq.HasLift := ((anodyneExtensions_pushoutObjObjι' P h) q (mem_fibrations q)).sq_hasLift sq
  have hb : (Y ◁ j) ≫ sq.lift = b := by
    change ((curriedTensor SSet.{u}).obj Y).map j ≫ sq.lift = b
    rw [← P.inl_ι, Category.assoc, sq.fac_left, P.isPushout.inl_desc]
  obtain ⟨h₀, h₁⟩ := cylinder_endpoints_of_boundary hb
  refine ⟨g, sq.lift, s.fac_left, s.fac_right, h₀, h₁, sq.fac_right, ?_⟩
  change ((curriedTensor SSet.{u}).map f).app Δ[1] ≫ sq.lift = d
  rw [← P.inr_ι, Category.assoc, sq.fac_left, P.isPushout.inr_desc]

/-- A weak equivalence of minimal Kan fibrations over the same original
arbitrary simplicial base is already an isomorphism. -/
theorem isIso_of_weakEquivalence_between_minimalKanFibrations {X Y S : SSet.{u}}
    {p : X ⟶ S} {q : Y ⟶ S} (hp : IsMinimalKanFibration p) (hq : IsMinimalKanFibration q)
    (f : X ⟶ Y) (hf : f ≫ q = p) [WeakEquivalence f] : IsIso f := by
  let : Fibration p := hp.1
  let : Fibration q := hq.1
  let : Mono f := mono_of_minimalKan_over hp f hf
  have ha : anodyneExtensions f := (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences f).2
    ⟨inferInstance, mem_weakEquivalences f⟩
  obtain ⟨g, H, hfg, hg, h₀, h₁, hbase, hfix⟩ := relative_deformation_of_anodyne f hf ha
  have hsimplex (n : ℕ) (σ : Δ[n] ⟶ Y) : σ ≫ g ≫ f = σ := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have hbd : (boundary n).ι ≫ σ ≫ g ≫ f = (boundary n).ι ≫ σ := by
        cases n with
        | zero => exact boundary.hom_ext₀
        | succ m =>
          apply boundary.hom_ext
          rw [← Category.assoc]
          intro i
          simp only [boundary.ι_ι_assoc]
          exact ih m (Nat.lt_succ_self m) (stdSimplex.δ i ≫ σ)
      refine (hq.2 n σ (σ ≫ g ≫ f) ⟨(σ ▷ Δ[1]) ≫ H, ?_, ?_, ?_, ?_⟩).symm
      · rw [ι₀_comp_assoc, h₀, Category.comp_id]
      · rw [ι₁_comp_assoc, h₁]
      · rw [Category.assoc, hbase, CartesianMonoidalCategory.whiskerRight_fst_assoc]
      · let b := (boundary n).ι ≫ σ
        have he : (b ≫ g) ≫ f = b := by simpa only [b, Category.assoc] using hbd
        have hb : (b ▷ Δ[1]) ≫ H = fst _ _ ≫ b := calc
          _ = (((b ≫ g) ≫ f) ▷ Δ[1]) ≫ H := by rw [he]
          _ = ((b ≫ g) ▷ Δ[1]) ≫ (f ▷ Δ[1]) ≫ H := by
            rw [comp_whiskerRight, Category.assoc]
          _ = _ := by
            rw [hfix, CartesianMonoidalCategory.whiskerRight_fst_assoc]
            simp only [Category.assoc]
            rw [← Category.assoc b g f, he]
        simpa only [b, comp_whiskerRight, Category.assoc] using hb
  refine ⟨⟨g, hfg, ?_⟩⟩
  apply SSet.hom_ext
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with | _ n => ?_
  apply ConcreteCategory.hom_ext
  intro x
  change (g ≫ f).app (op ⦋n⦌) x = x
  have hx := congrArg SSet.yonedaEquiv (hsimplex n (SSet.yonedaEquiv.symm x))
  change SSet.yonedaEquiv (SSet.yonedaEquiv.symm x ≫ (g ≫ f)) =
    SSet.yonedaEquiv (SSet.yonedaEquiv.symm x) at hx
  simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using hx

/-- Pullback of a minimal Kan fibration remains minimal over the literal
pullback base. -/
theorem isMinimalKanFibration_pullback_snd {X S T : SSet.{u}} {p : X ⟶ S}
    (hp : IsMinimalKanFibration p) (g : T ⟶ S) :
    IsMinimalKanFibration (pullback.snd p g) := by
  let : Fibration p := hp.1
  refine ⟨inferInstance, fun n σ τ ⟨H, h₀, h₁, hbase, hbd⟩ ↦ ?_⟩
  apply pullback.hom_ext
  · refine hp.2 n _ _ ⟨H ≫ pullback.fst p g, ?_, ?_, ?_, ?_⟩
    · rw [← Category.assoc, h₀]
    · rw [← Category.assoc, h₁]
    · simp [Category.assoc, pullback.condition, ← Category.assoc H, hbase]
    · rw [← Category.assoc, hbd, Category.assoc, Category.assoc]
  · calc
      σ ≫ pullback.snd p g = ι₀ ≫ H ≫ pullback.snd p g := by rw [← Category.assoc, h₀]
      _ = ι₁ ≫ H ≫ pullback.snd p g := by rw [hbase, ι₀_fst_assoc, ι₁_fst_assoc]
      _ = τ ≫ pullback.snd p g := by rw [← Category.assoc, h₁]

private theorem innerFibration_of_kanFibration {X S : SSet.{u}} (p : X ⟶ S)
    [Fibration p] : InnerFibration p :=
  ⟨MorphismProperty.antitone_rlp innerHornInclusions_le_J _
    ((SSet.modelCategoryQuillen.fibration_iff p).1 inferInstance)⟩

/-- The mounted minimal model of a Kan fibration is minimal as a Kan
fibration over the same base and its retraction is a geometric weak
equivalence. -/
theorem exists_minimalKanModel {X S : SSet.{u}} (p : X ⟶ S) [Fibration p] :
    ∃ (X' : SSet.{u}) (i : X' ⟶ X) (r : X ⟶ X'),
      Mono i ∧ i ≫ r = 𝟙 _ ∧ r ≫ i ≫ p = p ∧ IsMinimalKanFibration (i ≫ p) ∧
        WeakEquivalence i ∧ WeakEquivalence r := by
  let : InnerFibration p := innerFibration_of_kanFibration p
  let m := (minimalModel p).ι ≫ p
  let : Fibration m := (fibration_iff _).2
    (MorphismProperty.of_retract (minimalModelRetract p) (mem_fibrations p))
  let inc := (minimalModel p).ι
  refine ⟨_, inc, minimalModelRetraction p, inferInstance, ι_minimalModelRetraction p,
    minimalModelRetraction_comp p, (isMinimalInnerFibration_iff_isMinimalKanFibration _).1
    (isMinimalInnerFibration_minimalModel p), ?_⟩
  let w := pullback.map m (𝟙 S) p (𝟙 S) inc (𝟙 S) (𝟙 S) (by simp [m, inc]) (by simp)
  have hw : simplicialGeometricWeakEquivalences w :=
    simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _
      (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
        (categoricalEquivalences_minimalModel_pullback p (𝟙 S)))
  let : WeakEquivalence w := (weakEquivalence_iff _).2 hw
  have hcomp : w ≫ pullback.fst p (𝟙 S) = pullback.fst m (𝟙 S) ≫ inc := by simp [w]
  let : WeakEquivalence inc := weakEquivalence_of_precomp_of_fac hcomp.symm
  have hret : inc ≫ minimalModelRetraction p = 𝟙 _ := ι_minimalModelRetraction p
  exact ⟨inferInstance, weakEquivalence_of_precomp_of_fac hret⟩

end

end HigherToposTheory
