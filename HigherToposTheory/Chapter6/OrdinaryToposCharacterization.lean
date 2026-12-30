module

public import HigherToposTheory.Chapter6.GiraudAxioms
import HigherToposTheory.Chapter1.PerfectModelRecognition
import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Sites.IsSheafFor
import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.Data.List.TFAE

/-!
# Characterization of ordinary Grothendieck topoi (HTT Proposition 6.1.0.1 and Definition 6.1.0.2)

This module completes the proof of
[HTT Proposition 6.1.0.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=546)
(April 9, 2017, printed pp. 528–529) by proving the implication **(C) ⇒ (A)** (Giraud's theorem),
and records [HTT Definition 6.1.0.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=547)
(`IsOrdinaryTopos`).

Given a category `C` satisfying Giraud's axioms (`SatisfiesGiraudAxioms.{w} C`), we take a
`w`-small dense full generating subcategory `A : C₀ ⥤ C` of `κ`-presentable objects, endow
`C₀` with the epimorphic Grothendieck topology (covering sieves are those whose induced map from
the coproduct of domains is an epimorphism in `C`), verify that the restricted Yoneda functor
`C ⥤ (C₀ᵒᵖ ⥤ Type w)` lands in `Sheaf J (Type w)`, and prove essential surjectivity by building
every sheaf as the quotient of a coproduct of generators by an effective equivalence relation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

namespace HigherToposTheory

/-! ### Part 1: (C) ⇒ (A) via the epimorphic Grothendieck topology -/

section GiraudToSheaf

variable {C : Type u} [Category.{v} C]
variable {C₀ : Type w} [SmallCategory C₀] (A : C₀ ⥤ C)

/-- Two morphisms out of `T` in `C` coincide if they agree after precomposition with every
morphism from the dense subcategory `A`. -/
private lemma hom_ext_of_isDense [LocallySmall.{w} C] [A.IsDense] {T Z : C} {u v : T ⟶ Z}
    (h : ∀ (X : C₀) (f : A.obj X ⟶ T), f ≫ u = f ≫ v) : u = v := by
  let R := Presheaf.restrictedShrinkYoneda.{w} A
  have : R.Faithful := inferInstance
  apply R.map_injective
  ext X x
  apply shrinkYonedaObjObjEquiv.injective
  dsimp [R]
  rw [shrinkYonedaObjObjEquiv_map_app, shrinkYonedaObjObjEquiv_map_app]
  exact h X.unop (shrinkYonedaObjObjEquiv x)

/-- The canonical morphism from the coproduct of all `A.obj X` mapping to `T` into `T`. -/
private noncomputable def genDesc [LocallySmall.{w} C] [HasColimitsOfSize.{w, w} C] (T : C) :
    (∐ fun p : Σ X : C₀, Shrink.{w} (A.obj X ⟶ T) => A.obj p.1) ⟶ T :=
  Sigma.desc fun p => (equivShrink.{w} _).symm p.2

/-- The generating map `genDesc A T` is an epimorphism when `A` is dense. -/
private lemma epi_genDesc [LocallySmall.{w} C] [HasColimitsOfSize.{w, w} C] [A.IsDense] (T : C) :
    Epi (genDesc A T) := by
  refine ⟨fun {Z} u v huv => hom_ext_of_isDense A fun X f => ?_⟩
  have h1 := congrArg
    (Sigma.ι (fun p : Σ Y : C₀, Shrink.{w} (A.obj Y ⟶ T) => A.obj p.1) ⟨X, equivShrink.{w} _ f⟩ ≫ ·)
    huv
  simpa [genDesc] using h1

/-- Index type of morphisms in a sieve `S` on `X : C₀`. -/
private abbrev SieveIdx {X : C₀} (S : Sieve X) : Type w :=
  Σ Y : C₀, { g : Y ⟶ X // S g }

/-- Canonical morphism from the coproduct of domains of arrows in `S` to `A.obj X`. -/
private noncomputable def sieveDesc [HasColimitsOfSize.{w, w} C] {X : C₀} (S : Sieve X) :
    (∐ fun p : SieveIdx S => A.obj p.1) ⟶ A.obj X :=
  Sigma.desc fun p => A.map p.2.1

/-- `sieveDesc A S` is an epimorphism iff morphisms out of `A.obj X` are determined by
precomposition with `A.map g` for all `g ∈ S`. -/
private lemma epi_sieveDesc_iff [HasColimitsOfSize.{w, w} C] {X : C₀} (S : Sieve X) :
    Epi (sieveDesc A S) ↔
      ∀ {Z : C} (u v : A.obj X ⟶ Z),
        (∀ ⦃Y : C₀⦄ (g : Y ⟶ X), S g → A.map g ≫ u = A.map g ≫ v) → u = v := by
  constructor
  · intro _ Z u v h
    apply (cancel_epi (sieveDesc A S)).1
    apply Sigma.hom_ext
    rintro ⟨Y, g, hg⟩
    simpa [sieveDesc] using h g hg
  · intro h
    refine ⟨fun {Z} u v huv => h u v fun Y g hg => ?_⟩
    have h1 := congrArg (Sigma.ι (fun p : SieveIdx S => A.obj p.1) ⟨Y, g, hg⟩ ≫ ·) huv
    simpa [sieveDesc] using h1

/-- Under Giraud's axioms, if `m : E ⟶ B` is a monomorphism, `e : S ⟶ T` is an epimorphism, and
`e ≫ h = u ≫ m`, then `h : T ⟶ B` lifts through `m`. -/
private lemma exists_lift_of_epi_comp_eq_comp_mono (hG : SatisfiesGiraudAxioms.{w} C)
    [HasLimitsOfSize.{w, w} C] {S T E B : C} (e : S ⟶ T) [Epi e]
    (m : E ⟶ B) [Mono m] (h : T ⟶ B) (u : S ⟶ E) (hu : e ≫ h = u ≫ m) :
    ∃ v : T ⟶ E, v ≫ m = h := by
  obtain ⟨hc⟩ := effectiveEpi_of_epi_of_giraud hG e
  have hcond : pullback.fst e e ≫ u = pullback.snd e e ≫ u := by
    apply (cancel_mono m).1
    rw [Category.assoc, Category.assoc, ← hu, pullback.condition_assoc]
  let v : T ⟶ E := Cofork.IsColimit.desc hc u hcond
  have hev : e ≫ v = u := Cofork.IsColimit.π_desc' hc u hcond
  refine ⟨v, (cancel_epi e).1 ?_⟩
  rw [reassoc_of% hev, hu]

/-- Lifting through a monomorphism `m : E ⟶ B` along a covering sieve. -/
private lemma exists_lift_of_epi_sieveDesc (hG : SatisfiesGiraudAxioms.{w} C)
    [IsLocallyPresentable.{w} C] [HasLimitsOfSize.{w, w} C]
    {X : C₀} (S : Sieve X) (hS : Epi (sieveDesc A S))
    {E B : C} (m : E ⟶ B) [Mono m] (h : A.obj X ⟶ B)
    (hlift : ∀ ⦃U : C₀⦄ (u : U ⟶ X), S u → ∃ t : A.obj U ⟶ E, t ≫ m = A.map u ≫ h) :
    ∃ v : A.obj X ⟶ E, v ≫ m = h := by
  have : Epi (sieveDesc A S) := hS
  let t (p : SieveIdx S) : A.obj p.1 ⟶ E := (hlift p.2.1 p.2.2).choose
  have ht (p : SieveIdx S) : t p ≫ m = A.map p.2.1 ≫ h := (hlift p.2.1 p.2.2).choose_spec
  let u : (∐ fun p : SieveIdx S => A.obj p.1) ⟶ E := Sigma.desc t
  have hu : sieveDesc A S ≫ h = u ≫ m := by
    apply Sigma.hom_ext
    intro p
    simp [sieveDesc, u, ht p]
  exact exists_lift_of_epi_comp_eq_comp_mono hG (sieveDesc A S) m h u hu

/-- Lifting through a monomorphism `m : E ⟶ B` by testing against all morphisms from the dense
generating subcategory `A`. -/
private lemma exists_lift_of_forall_from_gen (hG : SatisfiesGiraudAxioms.{w} C)
    [IsLocallyPresentable.{w} C] [HasLimitsOfSize.{w, w} C] [A.IsDense]
    {T E B : C} (m : E ⟶ B) [Mono m] (h : T ⟶ B)
    (hlift : ∀ (W : C₀) (f : A.obj W ⟶ T), ∃ t : A.obj W ⟶ E, t ≫ m = f ≫ h) :
    ∃ v : T ⟶ E, v ≫ m = h := by
  have : Epi (genDesc A T) := epi_genDesc A T
  let t (p : Σ W : C₀, Shrink.{w} (A.obj W ⟶ T)) : A.obj p.1 ⟶ E :=
    (hlift p.1 ((equivShrink.{w} _).symm p.2)).choose
  have ht (p : Σ W : C₀, Shrink.{w} (A.obj W ⟶ T)) :
      t p ≫ m = (equivShrink.{w} _).symm p.2 ≫ h :=
    (hlift p.1 ((equivShrink.{w} _).symm p.2)).choose_spec
  let u : (∐ fun p : Σ W : C₀, Shrink.{w} (A.obj W ⟶ T) => A.obj p.1) ⟶ E := Sigma.desc t
  have hu : genDesc A T ≫ h = u ≫ m := by
    apply Sigma.hom_ext
    intro p
    dsimp [genDesc, u]
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc, ht p]
  exact exists_lift_of_epi_comp_eq_comp_mono hG (genDesc A T) m h u hu

/-- The epimorphic Grothendieck topology on a `w`-small dense full generating subcategory `A`
of a category `C` satisfying Giraud's axioms. -/
private def epimorphicTopology (hG : SatisfiesGiraudAxioms.{w} C)
    [IsLocallyPresentable.{w} C] [HasLimitsOfSize.{w, w} C] [A.Full] [A.Faithful] [A.IsDense] :
    GrothendieckTopology C₀ where
  sieves X := { S : Sieve X | Epi (sieveDesc A S) }
  top_mem' X := by
    change Epi (sieveDesc A (⊤ : Sieve X))
    rw [epi_sieveDesc_iff]
    intro Z u v h
    simpa using h (𝟙 X) trivial
  pullback_stable' X Y S f hS := by
    have : Epi (sieveDesc A S) := hS
    change Epi (sieveDesc A (S.pullback f))
    rw [epi_sieveDesc_iff]
    intro Z u v huv
    have hpb_epi : Epi (pullback.snd (sieveDesc A S) (A.map f)) :=
      epi_pullback_snd_of_giraud hG (sieveDesc A S) (A.map f)
    apply (cancel_epi (pullback.snd (sieveDesc A S) (A.map f))).1
    have hc := isColimitPullbackCoproduct hG.universalColimits (fun p : SieveIdx S => A.obj p.1)
      (pullback.fst (sieveDesc A S) (A.map f))
    apply hc.hom_ext
    intro ⟨p⟩
    refine hom_ext_of_isDense A fun U h => ?_
    let q : pullback (Sigma.ι (fun r : SieveIdx S => A.obj r.1) p)
        (pullback.fst (sieveDesc A S) (A.map f)) ⟶ pullback (sieveDesc A S) (A.map f) :=
      pullback.snd _ _
    let k : U ⟶ Y := A.preimage (h ≫ q ≫ pullback.snd (sieveDesc A S) (A.map f))
    let l : U ⟶ p.1 := A.preimage (h ≫ pullback.fst _ _)
    have hk : A.map k = h ≫ q ≫ pullback.snd (sieveDesc A S) (A.map f) := A.map_preimage _
    have hl : A.map l = h ≫ pullback.fst _ _ := A.map_preimage _
    have hkl : k ≫ f = l ≫ p.2.1 := by
      apply A.map_injective
      rw [A.map_comp, A.map_comp, hk, hl, Category.assoc, Category.assoc, Category.assoc]
      have h1 : pullback.snd (sieveDesc A S) (A.map f) ≫ A.map f =
          pullback.fst (sieveDesc A S) (A.map f) ≫ sieveDesc A S := pullback.condition.symm
      rw [h1, ← Category.assoc q, ← pullback.condition, Category.assoc]
      simp [sieveDesc]
    have hk_mem : (S.pullback f) k := by
      change S (k ≫ f)
      rw [hkl]
      exact S.downward_closed p.2.2 l
    calc
      h ≫ q ≫ pullback.snd (sieveDesc A S) (A.map f) ≫ u
        = (h ≫ q ≫ pullback.snd (sieveDesc A S) (A.map f)) ≫ u := by simp [Category.assoc]
      _ = A.map k ≫ u := by rw [← hk]
      _ = A.map k ≫ v := huv k hk_mem
      _ = (h ≫ q ≫ pullback.snd (sieveDesc A S) (A.map f)) ≫ v := by rw [hk]
      _ = h ≫ q ≫ pullback.snd (sieveDesc A S) (A.map f) ≫ v := by simp [Category.assoc]
  transitive' X S hS R' hR := by
    have : Epi (sieveDesc A S) := hS
    change Epi (sieveDesc A R')
    rw [epi_sieveDesc_iff]
    intro Z u v huv
    apply (epi_sieveDesc_iff A S).1 hS u v
    intro Y f hf
    have hRf : Epi (sieveDesc A (R'.pullback f)) := hR hf
    apply (epi_sieveDesc_iff A (R'.pullback f)).1 hRf (A.map f ≫ u) (A.map f ≫ v)
    intro W g hg
    rw [← A.map_comp_assoc, ← A.map_comp_assoc]
    exact huv (g ≫ f) hg

/-- If `A.obj U` is initial in `C`, then the empty sieve `⊥` covers `U` in the epimorphic
topology. -/
private lemma bot_mem_epimorphicTopology_of_isInitial (hG : SatisfiesGiraudAxioms.{w} C)
    [IsLocallyPresentable.{w} C] [HasLimitsOfSize.{w, w} C] [A.Full] [A.Faithful] [A.IsDense]
    {U : C₀} (hInit : IsInitial (A.obj U)) :
    (⊥ : Sieve U) ∈ epimorphicTopology A hG U := by
  change Epi (sieveDesc A (⊥ : Sieve U))
  rw [epi_sieveDesc_iff]
  intro Z u v _
  exact hInit.hom_ext u v

/-- Every object `Z : C` maps under `restrictedShrinkYoneda.{w} A` to a sheaf for the
epimorphic topology. -/
private lemma isSheaf_restrictedShrinkYoneda (hG : SatisfiesGiraudAxioms.{w} C)
    [IsLocallyPresentable.{w} C] [HasLimitsOfSize.{w, w} C] [A.Full] [A.Faithful] [A.IsDense]
    (Z : C) :
    Presheaf.IsSheaf (epimorphicTopology A hG) ((Presheaf.restrictedShrinkYoneda.{w} A).obj Z) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro X S hS
  have : Epi (sieveDesc A S) := hS
  let P := (Presheaf.restrictedShrinkYoneda.{w} A).obj Z
  have hsep : Presieve.IsSeparatedFor P S.arrows := by
    intro x t₁ t₂ ht₁ ht₂
    apply shrinkYonedaObjObjEquiv.injective
    apply (epi_sieveDesc_iff A S).1 hS
    intro Y g hg
    have h1 := congrArg shrinkYonedaObjObjEquiv (ht₁ g hg)
    have h2 := congrArg shrinkYonedaObjObjEquiv (ht₂ g hg)
    dsimp [P] at h1 h2
    rw [shrinkYonedaObjObjEquiv_obj_map] at h1 h2
    exact h1.trans h2.symm
  refine hsep.isSheafFor fun x hx => ?_
  have hx' : x.SieveCompatible := (Presieve.compatible_iff_sieveCompatible x).1 hx
  let φ : (∐ fun p : SieveIdx S => A.obj p.1) ⟶ Z :=
    Sigma.desc fun p => shrinkYonedaObjObjEquiv (x p.2.1 p.2.2)
  obtain ⟨hcoeq⟩ := effectiveEpi_of_epi_of_giraud hG (sieveDesc A S)
  have hcond : pullback.fst (sieveDesc A S) (sieveDesc A S) ≫ φ =
      pullback.snd (sieveDesc A S) (sieveDesc A S) ≫ φ := by
    have hc₁ := isColimitPullbackCoproduct hG.universalColimits (fun p : SieveIdx S => A.obj p.1)
      (pullback.fst (sieveDesc A S) (sieveDesc A S))
    apply hc₁.hom_ext
    intro ⟨p₁⟩
    let q₁ : pullback (Sigma.ι (fun r : SieveIdx S => A.obj r.1) p₁)
        (pullback.fst (sieveDesc A S) (sieveDesc A S)) ⟶
        pullback (sieveDesc A S) (sieveDesc A S) := pullback.snd _ _
    let g₁ := q₁ ≫ pullback.snd (sieveDesc A S) (sieveDesc A S)
    have hc₂ := isColimitPullbackCoproduct hG.universalColimits (fun p : SieveIdx S => A.obj p.1) g₁
    apply hc₂.hom_ext
    intro ⟨p₂⟩
    refine hom_ext_of_isDense A fun W h => ?_
    let q₂ : pullback (Sigma.ι (fun r : SieveIdx S => A.obj r.1) p₂) g₁ ⟶
        pullback (Sigma.ι (fun r : SieveIdx S => A.obj r.1) p₁)
          (pullback.fst (sieveDesc A S) (sieveDesc A S)) := pullback.snd _ _
    let k₁ : W ⟶ p₁.1 := A.preimage (h ≫ q₂ ≫ pullback.fst _ _)
    let k₂ : W ⟶ p₂.1 := A.preimage (h ≫ pullback.fst _ _)
    have hk₁ : A.map k₁ = h ≫ q₂ ≫ pullback.fst _ _ := A.map_preimage _
    have hk₂ : A.map k₂ = h ≫ pullback.fst _ _ := A.map_preimage _
    have hcomp₁ : h ≫ q₂ ≫ q₁ ≫ pullback.fst (sieveDesc A S) (sieveDesc A S) =
        A.map k₁ ≫ Sigma.ι (fun r : SieveIdx S => A.obj r.1) p₁ := by
      rw [hk₁, Category.assoc, Category.assoc, ← pullback.condition]
    have hcomp₂ : h ≫ q₂ ≫ q₁ ≫ pullback.snd (sieveDesc A S) (sieveDesc A S) =
        A.map k₂ ≫ Sigma.ι (fun r : SieveIdx S => A.obj r.1) p₂ := by
      rw [hk₂, Category.assoc, pullback.condition (f := Sigma.ι _ p₂) (g := g₁)]
    have hk_eq : k₁ ≫ p₁.2.1 = k₂ ≫ p₂.2.1 := by
      apply A.map_injective
      calc
        A.map (k₁ ≫ p₁.2.1)
          = (A.map k₁ ≫ Sigma.ι (fun r : SieveIdx S => A.obj r.1) p₁) ≫ sieveDesc A S := by
              simp [sieveDesc]
        _ = (h ≫ q₂ ≫ q₁ ≫ pullback.fst (sieveDesc A S) (sieveDesc A S)) ≫ sieveDesc A S := by
              rw [hcomp₁]
        _ = (h ≫ q₂ ≫ q₁ ≫ pullback.snd (sieveDesc A S) (sieveDesc A S)) ≫ sieveDesc A S := by
              simp only [Category.assoc, pullback.condition]
        _ = (A.map k₂ ≫ Sigma.ι (fun r : SieveIdx S => A.obj r.1) p₂) ≫ sieveDesc A S := by
              rw [hcomp₂]
        _ = A.map (k₂ ≫ p₂.2.1) := by simp [sieveDesc]
    have hL : h ≫ q₂ ≫ q₁ ≫ pullback.fst (sieveDesc A S) (sieveDesc A S) ≫ φ =
        shrinkYonedaObjObjEquiv (x (k₁ ≫ p₁.2.1) (S.downward_closed p₁.2.2 k₁)) := by
      calc
        h ≫ q₂ ≫ q₁ ≫ pullback.fst (sieveDesc A S) (sieveDesc A S) ≫ φ
          = (h ≫ q₂ ≫ q₁ ≫ pullback.fst (sieveDesc A S) (sieveDesc A S)) ≫ φ := by
              simp [Category.assoc]
        _ = A.map k₁ ≫ Sigma.ι (fun r : SieveIdx S => A.obj r.1) p₁ ≫ φ := by
              rw [hcomp₁, Category.assoc]
        _ = A.map k₁ ≫ shrinkYonedaObjObjEquiv (x p₁.2.1 p₁.2.2) := by
              simp only [φ, Sigma.ι_comp_desc]
        _ = shrinkYonedaObjObjEquiv (x (k₁ ≫ p₁.2.1) (S.downward_closed p₁.2.2 k₁)) := by
              have hc := congrArg shrinkYonedaObjObjEquiv (hx' p₁.2.1 k₁ p₁.2.2)
              dsimp [P] at hc
              rw [shrinkYonedaObjObjEquiv_obj_map] at hc
              exact hc.symm
    have hR : h ≫ q₂ ≫ q₁ ≫ pullback.snd (sieveDesc A S) (sieveDesc A S) ≫ φ =
        shrinkYonedaObjObjEquiv (x (k₂ ≫ p₂.2.1) (S.downward_closed p₂.2.2 k₂)) := by
      calc
        h ≫ q₂ ≫ q₁ ≫ pullback.snd (sieveDesc A S) (sieveDesc A S) ≫ φ
          = (h ≫ q₂ ≫ q₁ ≫ pullback.snd (sieveDesc A S) (sieveDesc A S)) ≫ φ := by
              simp [Category.assoc]
        _ = A.map k₂ ≫ Sigma.ι (fun r : SieveIdx S => A.obj r.1) p₂ ≫ φ := by
              rw [hcomp₂, Category.assoc]
        _ = A.map k₂ ≫ shrinkYonedaObjObjEquiv (x p₂.2.1 p₂.2.2) := by
              simp only [φ, Sigma.ι_comp_desc]
        _ = shrinkYonedaObjObjEquiv (x (k₂ ≫ p₂.2.1) (S.downward_closed p₂.2.2 k₂)) := by
              have hc := congrArg shrinkYonedaObjObjEquiv (hx' p₂.2.1 k₂ p₂.2.2)
              dsimp [P] at hc
              rw [shrinkYonedaObjObjEquiv_obj_map] at hc
              exact hc.symm
    change h ≫ q₂ ≫ q₁ ≫ pullback.fst (sieveDesc A S) (sieveDesc A S) ≫ φ =
      h ≫ q₂ ≫ q₁ ≫ pullback.snd (sieveDesc A S) (sieveDesc A S) ≫ φ
    rw [hL, hR]
    congr 1
    have hxeq : ∀ (f₁ f₂ : W ⟶ X) (hf₁ : S.arrows f₁) (hf₂ : S.arrows f₂),
        f₁ = f₂ → x f₁ hf₁ = x f₂ hf₂ := by
      rintro f _ hf₁ hf₂ rfl; rfl
    exact hxeq _ _ _ _ hk_eq
  let t : A.obj X ⟶ Z := Cofork.IsColimit.desc hcoeq φ hcond
  refine ⟨shrinkYonedaObjObjEquiv.symm t, fun Y g hg => ?_⟩
  apply shrinkYonedaObjObjEquiv.injective
  dsimp [P]
  rw [shrinkYonedaObjObjEquiv_obj_map, Equiv.apply_symm_apply]
  have hdesc : sieveDesc A S ≫ t = φ := Cofork.IsColimit.π_desc' hcoeq φ hcond
  have h1 := congrArg (Sigma.ι (fun p : SieveIdx S => A.obj p.1) ⟨Y, g, hg⟩ ≫ ·) hdesc
  simpa [sieveDesc, φ] using h1

/-- The restricted Yoneda functor valued in sheaves for the epimorphic topology. -/
private noncomputable def restrictedShrinkYonedaSheaf (hG : SatisfiesGiraudAxioms.{w} C)
    [IsLocallyPresentable.{w} C] [HasLimitsOfSize.{w, w} C] [A.Full] [A.Faithful] [A.IsDense] :
    C ⥤ Sheaf (epimorphicTopology A hG) (Type w) :=
  ObjectProperty.lift _ (Presheaf.restrictedShrinkYoneda.{w} A)
    (fun Z => isSheaf_restrictedShrinkYoneda A hG Z)

/-- Elements of a sheaf `F` indexed by objects of `C₀`. -/
private abbrev ElemIdx (F : C₀ᵒᵖ ⥤ Type w) : Type w :=
  Σ X : C₀, F.obj (op X)

/-- The covering sieve on `W` of morphisms `u : U ⟶ W` along which
`a : A.obj W ⟶ ∐ p : ElemIdx F, A.obj p.1` factors through a coproduct summand. -/
private def summandCoverSieve [HasColimitsOfSize.{w, w} C] (F : C₀ᵒᵖ ⥤ Type w) {W : C₀}
    (a : A.obj W ⟶ ∐ fun p : ElemIdx F => A.obj p.1) : Sieve W where
  arrows U u := ∃ (p : ElemIdx F) (g : U ⟶ p.1),
    A.map u ≫ a = A.map g ≫ Sigma.ι (fun q : ElemIdx F => A.obj q.1) p
  downward_closed := by
    rintro U V u ⟨p, g, h⟩ v
    exact ⟨p, v ≫ g, by rw [A.map_comp, A.map_comp, Category.assoc, Category.assoc, h]⟩

/-- `summandCoverSieve A F a` is a covering sieve in `epimorphicTopology A hG`. -/
private lemma summandCoverSieve_mem (hG : SatisfiesGiraudAxioms.{w} C)
    [IsLocallyPresentable.{w} C] [HasLimitsOfSize.{w, w} C] [A.Full] [A.Faithful] [A.IsDense]
    (F : C₀ᵒᵖ ⥤ Type w) {W : C₀}
    (a : A.obj W ⟶ ∐ fun p : ElemIdx F => A.obj p.1) :
    summandCoverSieve A F a ∈ epimorphicTopology A hG W := by
  change Epi (sieveDesc A (summandCoverSieve A F a))
  rw [epi_sieveDesc_iff]
  intro Z u v huv
  have hc := isColimitPullbackCoproduct hG.universalColimits
    (fun p : ElemIdx F => A.obj p.1) a
  apply hc.hom_ext
  intro ⟨p⟩
  refine hom_ext_of_isDense A fun U h => ?_
  let k : U ⟶ W := A.preimage (h ≫ pullback.snd (Sigma.ι (fun q : ElemIdx F => A.obj q.1) p) a)
  let g : U ⟶ p.1 := A.preimage (h ≫ pullback.fst (Sigma.ι (fun q : ElemIdx F => A.obj q.1) p) a)
  have hk : A.map k = h ≫ pullback.snd _ a := A.map_preimage _
  have hg : A.map g = h ≫ pullback.fst _ a := A.map_preimage _
  have hk_mem : summandCoverSieve A F a k := ⟨p, g, by
    rw [hk, hg, Category.assoc, Category.assoc, pullback.condition]⟩
  calc
    h ≫ pullback.snd _ a ≫ u = (h ≫ pullback.snd _ a) ≫ u := by simp [Category.assoc]
    _ = A.map k ≫ u := by rw [← hk]
    _ = A.map k ≫ v := huv k hk_mem
    _ = (h ≫ pullback.snd _ a) ≫ v := by rw [hk]
    _ = h ≫ pullback.snd _ a ≫ v := by simp [Category.assoc]

/-- Two summand factorizations of the same morphism `A.obj U ⟶ ∐ p : ElemIdx F, A.obj p.1`
give the same section of any sheaf `F` over `U`. -/
private lemma summand_section_unique (hG : SatisfiesGiraudAxioms.{w} C)
    [IsLocallyPresentable.{w} C] [HasLimitsOfSize.{w, w} C] [A.Full] [A.Faithful] [A.IsDense]
    (F : Sheaf (epimorphicTopology A hG) (Type w)) {U : C₀}
    {p₁ p₂ : ElemIdx F.obj} {g₁ : U ⟶ p₁.1} {g₂ : U ⟶ p₂.1}
    (h : A.map g₁ ≫ Sigma.ι (fun q : ElemIdx F.obj => A.obj q.1) p₁ =
      A.map g₂ ≫ Sigma.ι (fun q : ElemIdx F.obj => A.obj q.1) p₂) :
    F.obj.map g₁.op p₁.2 = F.obj.map g₂.op p₂.2 := by
  have hdisj : CoproductDisjoint (fun q : ElemIdx F.obj => A.obj q.1) :=
    coproductDisjoint_of_giraud hG.universalColimits hG.disjointCoproducts _
  by_cases hp : p₁ = p₂
  · subst hp
    have : Mono (Sigma.ι (fun q : ElemIdx F.obj => A.obj q.1) p₁) :=
      hdisj.mono_inj (coproductIsCoproduct _) p₁
    have hg : g₁ = g₂ := A.map_injective ((cancel_mono _).1 h)
    subst hg
    rfl
  · obtain ⟨hInit_pb⟩ := hdisj.nonempty_isInitial_of_ne (coproductIsCoproduct _) hp
      (PullbackCone.mk (pullback.fst _ _) (pullback.snd _ _) pullback.condition)
      (pullbackIsPullback _ _)
    let toPb : A.obj U ⟶ pullback
        (Sigma.ι (fun q : ElemIdx F.obj => A.obj q.1) p₁)
        (Sigma.ι (fun q : ElemIdx F.obj => A.obj q.1) p₂) :=
      pullback.lift (A.map g₁) (A.map g₂) h
    have : IsIso toPb := isIso_to_isInitial_of_universalColimits hG.universalColimits hInit_pb toPb
    have hInitU : IsInitial (A.obj U) := hInit_pb.ofIso (asIso toPb).symm
    have hbot : (⊥ : Sieve U) ∈ epimorphicTopology A hG U :=
      bot_mem_epimorphicTopology_of_isInitial A hG hInitU
    have hsh := (isSheaf_iff_isSheaf_of_type _ _).1 F.2 (⊥ : Sieve U) hbot
    exact hsh.isSeparatedFor.ext (fun _ _ hf => False.elim hf)

/-- Canonical evaluation `evalSheaf`: every morphism `a : A.obj W ⟶ ∐ p : ElemIdx F, A.obj p.1`
determines a section `evalSheaf A hG F W a : F.obj.obj (op W)` by gluing its local summand
sections along `summandCoverSieve A F.obj a`. -/
private noncomputable def evalSheaf (hG : SatisfiesGiraudAxioms.{w} C)
    [IsLocallyPresentable.{w} C] [HasLimitsOfSize.{w, w} C] [A.Full] [A.Faithful] [A.IsDense]
    (F : Sheaf (epimorphicTopology A hG) (Type w)) (W : C₀)
    (a : A.obj W ⟶ ∐ fun p : ElemIdx F.obj => A.obj p.1) : F.obj.obj (op W) := by
  let S := summandCoverSieve A F.obj a
  have hS : S ∈ epimorphicTopology A hG W := summandCoverSieve_mem A hG F.obj a
  have hsh : Presieve.IsSheafFor F.obj S.arrows :=
    (isSheaf_iff_isSheaf_of_type _ _).1 F.2 S hS
  let fam : Presieve.FamilyOfElements F.obj S.arrows := fun U u hu =>
    F.obj.map hu.choose_spec.choose.op hu.choose.2
  have hcompat : fam.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro U V u v hu
    dsimp [fam]
    have hmap : F.obj.map v.op (F.obj.map hu.choose_spec.choose.op hu.choose.2) =
        F.obj.map (v ≫ hu.choose_spec.choose).op hu.choose.2 := by
      simp [op_comp, Functor.map_comp]
    rw [hmap]
    let p₁ := hu.choose
    let g₁ := hu.choose_spec.choose
    have h₁ : A.map u ≫ a = A.map g₁ ≫ Sigma.ι (fun q : ElemIdx F.obj => A.obj q.1) p₁ :=
      hu.choose_spec.choose_spec
    have huv : S (v ≫ u) := S.downward_closed hu v
    let p₂ := huv.choose
    let g₂ := huv.choose_spec.choose
    have h₂ : A.map (v ≫ u) ≫ a = A.map g₂ ≫ Sigma.ι (fun q : ElemIdx F.obj => A.obj q.1) p₂ :=
      huv.choose_spec.choose_spec
    refine summand_section_unique A hG F ?_
    calc
      A.map g₂ ≫ Sigma.ι (fun q : ElemIdx F.obj => A.obj q.1) p₂
        = A.map (v ≫ u) ≫ a := h₂.symm
      _ = A.map v ≫ A.map u ≫ a := by rw [A.map_comp, Category.assoc]
      _ = A.map v ≫ A.map g₁ ≫ Sigma.ι (fun q : ElemIdx F.obj => A.obj q.1) p₁ :=
            congrArg (A.map v ≫ ·) h₁
      _ = A.map (v ≫ g₁) ≫ Sigma.ι (fun q : ElemIdx F.obj => A.obj q.1) p₁ := by
            rw [← Category.assoc, ← A.map_comp]
  exact hsh.amalgamate fam hcompat

/-- Defining gluing property of `evalSheaf`: whenever `A.map u ≫ a = A.map g ≫ Sigma.ι _ p`,
restricting `evalSheaf` along `u` yields `F.obj.map g.op p.2`. -/
private lemma evalSheaf_spec (hG : SatisfiesGiraudAxioms.{w} C)
    [IsLocallyPresentable.{w} C] [HasLimitsOfSize.{w, w} C] [A.Full] [A.Faithful] [A.IsDense]
    (F : Sheaf (epimorphicTopology A hG) (Type w)) {W U : C₀}
    (a : A.obj W ⟶ ∐ fun p : ElemIdx F.obj => A.obj p.1) (u : U ⟶ W)
    (p : ElemIdx F.obj) (g : U ⟶ p.1)
    (h : A.map u ≫ a = A.map g ≫ Sigma.ι (fun q : ElemIdx F.obj => A.obj q.1) p) :
    F.obj.map u.op (evalSheaf A hG F W a) = F.obj.map g.op p.2 := by
  have hu : summandCoverSieve A F.obj a u := ⟨p, g, h⟩
  unfold evalSheaf
  exact (Presieve.IsSheafFor.valid_glue _ _ u hu).trans
    (summand_section_unique A hG F (hu.choose_spec.choose_spec.symm.trans h))

/-- Naturality of `evalSheaf` with respect to precomposition with morphisms in `C₀`. -/
private lemma evalSheaf_naturality (hG : SatisfiesGiraudAxioms.{w} C)
    [IsLocallyPresentable.{w} C] [HasLimitsOfSize.{w, w} C] [A.Full] [A.Faithful] [A.IsDense]
    (F : Sheaf (epimorphicTopology A hG) (Type w)) {W V : C₀} (v : V ⟶ W)
    (a : A.obj W ⟶ ∐ fun p : ElemIdx F.obj => A.obj p.1) :
    evalSheaf A hG F V (A.map v ≫ a) = F.obj.map v.op (evalSheaf A hG F W a) := by
  let S := summandCoverSieve A F.obj (A.map v ≫ a)
  have hS : S ∈ epimorphicTopology A hG V := summandCoverSieve_mem A hG F.obj (A.map v ≫ a)
  have hsh := (isSheaf_iff_isSheaf_of_type _ _).1 F.2 S hS
  refine hsh.isSeparatedFor.ext fun U u hu => ?_
  obtain ⟨p, g, h⟩ := hu
  rw [evalSheaf_spec A hG F (A.map v ≫ a) u p g h]
  have hmap : F.obj.map u.op (F.obj.map v.op (evalSheaf A hG F W a)) =
      F.obj.map (u ≫ v).op (evalSheaf A hG F W a) := by
    simp [op_comp, Functor.map_comp]
  rw [hmap]
  have h' : A.map (u ≫ v) ≫ a = A.map g ≫ Sigma.ι (fun q : ElemIdx F.obj => A.obj q.1) p := by
    rw [A.map_comp, Category.assoc, h]
  exact (evalSheaf_spec A hG F a (u ≫ v) p g h').symm

/-- Value of `evalSheaf` on a morphism factoring through a single coproduct injection. -/
private lemma evalSheaf_comp_ι (hG : SatisfiesGiraudAxioms.{w} C)
    [IsLocallyPresentable.{w} C] [HasLimitsOfSize.{w, w} C] [A.Full] [A.Faithful] [A.IsDense]
    (F : Sheaf (epimorphicTopology A hG) (Type w)) {W : C₀}
    (p : ElemIdx F.obj) (g : W ⟶ p.1) :
    evalSheaf A hG F W (A.map g ≫ Sigma.ι (fun q : ElemIdx F.obj => A.obj q.1) p) =
      F.obj.map g.op p.2 := by
  have h := evalSheaf_spec A hG F
    (A.map g ≫ Sigma.ι (fun q : ElemIdx F.obj => A.obj q.1) p) (𝟙 W) p g (by simp)
  simpa using h

/-- Value of `evalSheaf` on a coproduct injection `Sigma.ι _ p`. -/
private lemma evalSheaf_ι (hG : SatisfiesGiraudAxioms.{w} C)
    [IsLocallyPresentable.{w} C] [HasLimitsOfSize.{w, w} C] [A.Full] [A.Faithful] [A.IsDense]
    (F : Sheaf (epimorphicTopology A hG) (Type w)) (p : ElemIdx F.obj) :
    evalSheaf A hG F p.1 (Sigma.ι (fun q : ElemIdx F.obj => A.obj q.1) p) = p.2 := by
  have h := evalSheaf_comp_ι A hG F p (𝟙 p.1)
  simpa using h

/-- Index type for generating pairs of the equivalence relation presenting a sheaf `F`. -/
private structure RelIdx (F : C₀ᵒᵖ ⥤ Type w) : Type w where
  obj : C₀
  p₁ : ElemIdx F
  p₂ : ElemIdx F
  g₁ : obj ⟶ p₁.1
  g₂ : obj ⟶ p₂.1
  eq : F.map g₁.op p₁.2 = F.map g₂.op p₂.2

/-- Generating morphism for the equivalence relation presenting a sheaf `F`. -/
private noncomputable def relGenMap [IsLocallyPresentable.{w} C] [HasBinaryProducts C]
    (F : C₀ᵒᵖ ⥤ Type w) :
    (∐ fun r : RelIdx F => A.obj r.obj) ⟶
      (∐ fun p : ElemIdx F => A.obj p.1) ⨯ (∐ fun p : ElemIdx F => A.obj p.1) :=
  Sigma.desc fun r =>
    prod.lift
      (A.map r.g₁ ≫ Sigma.ι (fun p : ElemIdx F => A.obj p.1) r.p₁)
      (A.map r.g₂ ≫ Sigma.ι (fun p : ElemIdx F => A.obj p.1) r.p₂)

private lemma relGenMap_ι_fst [IsLocallyPresentable.{w} C] [HasBinaryProducts C]
    (F : C₀ᵒᵖ ⥤ Type w) (r : RelIdx F) :
    (Sigma.ι (fun r' : RelIdx F => A.obj r'.obj) r ≫ relGenMap A F) ≫ prod.fst =
      A.map r.g₁ ≫ Sigma.ι (fun p : ElemIdx F => A.obj p.1) r.p₁ := by
  simp [relGenMap]

private lemma relGenMap_ι_snd [IsLocallyPresentable.{w} C] [HasBinaryProducts C]
    (F : C₀ᵒᵖ ⥤ Type w) (r : RelIdx F) :
    (Sigma.ι (fun r' : RelIdx F => A.obj r'.obj) r ≫ relGenMap A F) ≫ prod.snd =
      A.map r.g₂ ≫ Sigma.ι (fun p : ElemIdx F => A.obj p.1) r.p₂ := by
  simp [relGenMap]

/-- Given an epimorphism `qE : (∐ r, A.obj r.1) ⟶ E` and `s : A.obj W ⟶ E`, the sieve of
arrows `u : U ⟶ W` along which `A.map u ≫ s` lifts to a summand `A.obj r.1 ⟶ E` is a covering
sieve in `epimorphicTopology A hG`. -/
private lemma pullbackSummandSieve_mem (hG : SatisfiesGiraudAxioms.{w} C)
    [IsLocallyPresentable.{w} C] [HasLimitsOfSize.{w, w} C]
    [A.Full] [A.Faithful] [A.IsDense]
    {ι : Type w} (X : ι → C₀) {E : C} (qE : (∐ fun r : ι => A.obj (X r)) ⟶ E) [Epi qE]
    {W : C₀} (s : A.obj W ⟶ E) :
    ({ arrows := fun U u => ∃ (r : ι) (v : U ⟶ X r),
         A.map u ≫ s = A.map v ≫ Sigma.ι (fun r' : ι => A.obj (X r')) r ≫ qE
       downward_closed := by
         rintro U V u ⟨r, v, h⟩ w
         exact ⟨r, w ≫ v, by rw [A.map_comp, A.map_comp, Category.assoc, Category.assoc, h]⟩ } :
        Sieve W) ∈ epimorphicTopology A hG W := by
  change Epi (sieveDesc A _)
  rw [epi_sieveDesc_iff]
  intro Z u₁ u₂ hu
  have hpb_epi : Epi (pullback.snd qE s) := epi_pullback_snd_of_giraud hG qE s
  apply (cancel_epi (pullback.snd qE s)).1
  have hc := isColimitPullbackCoproduct hG.universalColimits
    (fun r : ι => A.obj (X r)) (pullback.fst qE s)
  apply hc.hom_ext
  intro ⟨r⟩
  refine hom_ext_of_isDense A fun U h => ?_
  let q_r : pullback (Sigma.ι (fun r' : ι => A.obj (X r')) r) (pullback.fst qE s) ⟶
      pullback qE s := pullback.snd _ _
  let k : U ⟶ W := A.preimage (h ≫ q_r ≫ pullback.snd qE s)
  let v : U ⟶ X r := A.preimage (h ≫ pullback.fst _ _)
  have hk : A.map k = h ≫ q_r ≫ pullback.snd qE s := A.map_preimage _
  have hv : A.map v = h ≫ pullback.fst _ _ := A.map_preimage _
  have hk_mem : ∃ (r' : ι) (v' : U ⟶ X r'),
      A.map k ≫ s = A.map v' ≫ Sigma.ι (fun r'' : ι => A.obj (X r'')) r' ≫ qE := ⟨r, v, by
    rw [hk, hv, Category.assoc, Category.assoc, Category.assoc,
      ← pullback.condition (f := qE) (g := s), ← Category.assoc q_r,
      ← pullback.condition, Category.assoc]⟩
  calc
    h ≫ q_r ≫ pullback.snd qE s ≫ u₁
      = (h ≫ q_r ≫ pullback.snd qE s) ≫ u₁ := by simp only [Category.assoc]
    _ = A.map k ≫ u₁ := by rw [← hk]
    _ = A.map k ≫ u₂ := hu k hk_mem
    _ = (h ≫ q_r ≫ pullback.snd qE s) ≫ u₂ := by rw [hk]
    _ = h ≫ q_r ≫ pullback.snd qE s ≫ u₂ := by simp only [Category.assoc]

/-- Forward direction of the image characterization: if `(a, b) : A.obj W ⟶ Q` factors through
the image `E ↣ Q ⨯ Q` of `relGenMap`, then `evalSheaf F W a = evalSheaf F W b`. -/
private lemma evalSheaf_eq_of_relFactor (hG : SatisfiesGiraudAxioms.{w} C)
    [IsLocallyPresentable.{w} C] [HasLimitsOfSize.{w, w} C] [HasBinaryProducts C]
    [A.Full] [A.Faithful] [A.IsDense]
    (F : Sheaf (epimorphicTopology A hG) (Type w))
    {E : C} (qE : (∐ fun r : RelIdx F.obj => A.obj r.obj) ⟶ E)
    (mE : E ⟶ (∐ fun p : ElemIdx F.obj => A.obj p.1) ⨯ (∐ fun p : ElemIdx F.obj => A.obj p.1))
    (hqm : qE ≫ mE = relGenMap A F.obj) [Epi qE]
    (W : C₀) (a b : A.obj W ⟶ ∐ fun p : ElemIdx F.obj => A.obj p.1)
    (s : A.obj W ⟶ E) (hs₁ : s ≫ mE ≫ prod.fst = a) (hs₂ : s ≫ mE ≫ prod.snd = b) :
    evalSheaf A hG F W a = evalSheaf A hG F W b := by
  have hS_pb := pullbackSummandSieve_mem A hG (fun r : RelIdx F.obj => r.obj) qE s
  have hsh := (isSheaf_iff_isSheaf_of_type _ _).1 F.2 _ hS_pb
  refine hsh.isSeparatedFor.ext fun U u hu => ?_
  obtain ⟨r, v, huv⟩ := hu
  have ha_eq : A.map u ≫ a =
      A.map (v ≫ r.g₁) ≫ Sigma.ι (fun p : ElemIdx F.obj => A.obj p.1) r.p₁ := by
    calc
      A.map u ≫ a = (A.map u ≫ s) ≫ mE ≫ prod.fst := by rw [Category.assoc, hs₁]
      _ = (A.map v ≫ Sigma.ι (fun r' : RelIdx F.obj => A.obj r'.obj) r ≫ qE) ≫ mE ≫ prod.fst := by
            rw [huv]
      _ = A.map v ≫ (Sigma.ι (fun r' : RelIdx F.obj => A.obj r'.obj) r ≫ (qE ≫ mE)) ≫ prod.fst := by
            simp only [Category.assoc]
      _ = A.map v ≫ (Sigma.ι (fun r' : RelIdx F.obj => A.obj r'.obj) r ≫ relGenMap A F.obj) ≫ prod.fst := by
            rw [hqm]
      _ = A.map v ≫ A.map r.g₁ ≫ Sigma.ι (fun p : ElemIdx F.obj => A.obj p.1) r.p₁ :=
            congrArg (A.map v ≫ ·) (relGenMap_ι_fst A F.obj r)
      _ = A.map (v ≫ r.g₁) ≫ Sigma.ι (fun p : ElemIdx F.obj => A.obj p.1) r.p₁ := by
            rw [← Category.assoc, ← A.map_comp]
  have hb_eq : A.map u ≫ b =
      A.map (v ≫ r.g₂) ≫ Sigma.ι (fun p : ElemIdx F.obj => A.obj p.1) r.p₂ := by
    calc
      A.map u ≫ b = (A.map u ≫ s) ≫ mE ≫ prod.snd := by rw [Category.assoc, hs₂]
      _ = (A.map v ≫ Sigma.ι (fun r' : RelIdx F.obj => A.obj r'.obj) r ≫ qE) ≫ mE ≫ prod.snd := by
            rw [huv]
      _ = A.map v ≫ (Sigma.ι (fun r' : RelIdx F.obj => A.obj r'.obj) r ≫ (qE ≫ mE)) ≫ prod.snd := by
            simp only [Category.assoc]
      _ = A.map v ≫ (Sigma.ι (fun r' : RelIdx F.obj => A.obj r'.obj) r ≫ relGenMap A F.obj) ≫ prod.snd := by
            rw [hqm]
      _ = A.map v ≫ A.map r.g₂ ≫ Sigma.ι (fun p : ElemIdx F.obj => A.obj p.1) r.p₂ :=
            congrArg (A.map v ≫ ·) (relGenMap_ι_snd A F.obj r)
      _ = A.map (v ≫ r.g₂) ≫ Sigma.ι (fun p : ElemIdx F.obj => A.obj p.1) r.p₂ := by
            rw [← Category.assoc, ← A.map_comp]
  rw [evalSheaf_spec A hG F a u r.p₁ (v ≫ r.g₁) ha_eq,
    evalSheaf_spec A hG F b u r.p₂ (v ≫ r.g₂) hb_eq]
  have hmap1 : F.obj.map (v ≫ r.g₁).op r.p₁.2 =
      F.obj.map v.op (F.obj.map r.g₁.op r.p₁.2) := by
    simp [op_comp, Functor.map_comp]
  have hmap2 : F.obj.map (v ≫ r.g₂).op r.p₂.2 =
      F.obj.map v.op (F.obj.map r.g₂.op r.p₂.2) := by
    simp [op_comp, Functor.map_comp]
  rw [hmap1, hmap2, r.eq]

/-- Backward direction of the image characterization: if `evalSheaf F W a = evalSheaf F W b`,
then `(a, b) : A.obj W ⟶ Q` factors through `E ↣ Q ⨯ Q`. -/
private lemma relFactor_of_evalSheaf_eq (hG : SatisfiesGiraudAxioms.{w} C)
    [IsLocallyPresentable.{w} C] [HasLimitsOfSize.{w, w} C] [HasBinaryProducts C]
    [A.Full] [A.Faithful] [A.IsDense]
    (F : Sheaf (epimorphicTopology A hG) (Type w))
    {E : C} (qE : (∐ fun r : RelIdx F.obj => A.obj r.obj) ⟶ E)
    (mE : E ⟶ (∐ fun p : ElemIdx F.obj => A.obj p.1) ⨯ (∐ fun p : ElemIdx F.obj => A.obj p.1))
    (hqm : qE ≫ mE = relGenMap A F.obj) [Mono mE]
    (W : C₀) (a b : A.obj W ⟶ ∐ fun p : ElemIdx F.obj => A.obj p.1)
    (heq : evalSheaf A hG F W a = evalSheaf A hG F W b) :
    ∃ s : A.obj W ⟶ E, s ≫ mE ≫ prod.fst = a ∧ s ≫ mE ≫ prod.snd = b := by
  let J := epimorphicTopology A hG
  let S := summandCoverSieve A F.obj a ⊓ summandCoverSieve A F.obj b
  have hS : S ∈ J W :=
    J.intersection_covering (summandCoverSieve_mem A hG F.obj a)
      (summandCoverSieve_mem A hG F.obj b)
  have hlift : ∀ ⦃U : C₀⦄ (u : U ⟶ W), S u →
      ∃ t : A.obj U ⟶ E, t ≫ mE = A.map u ≫ prod.lift a b := by
    rintro U u ⟨⟨p₁, g₁, h₁⟩, ⟨p₂, g₂, h₂⟩⟩
    have hF_eq : F.obj.map g₁.op p₁.2 = F.obj.map g₂.op p₂.2 := by
      rw [← evalSheaf_spec A hG F a u p₁ g₁ h₁, ← evalSheaf_spec A hG F b u p₂ g₂ h₂, heq]
    let r : RelIdx F.obj := ⟨U, p₁, p₂, g₁, g₂, hF_eq⟩
    refine ⟨Sigma.ι (fun r' : RelIdx F.obj => A.obj r'.obj) r ≫ qE, ?_⟩
    rw [Category.assoc, hqm]
    simp only [relGenMap, Sigma.ι_comp_desc, r]
    apply prod.hom_ext <;> simp [h₁, h₂]
  obtain ⟨s, hs⟩ := exists_lift_of_epi_sieveDesc A hG S hS mE (prod.lift a b) hlift
  refine ⟨s, ?_, ?_⟩
  · rw [← Category.assoc, hs, prod.lift_fst]
  · rw [← Category.assoc, hs, prod.lift_snd]

/-- Key characterization of the image `E ↣ Q ⨯ Q` of `relGenMap`: a pair `(a, b) : A.obj W ⟶ Q`
factors through `E` if and only if `evalSheaf F W a = evalSheaf F W b`. -/
private lemma relFactor_iff_evalSheaf_eq (hG : SatisfiesGiraudAxioms.{w} C)
    [IsLocallyPresentable.{w} C] [HasLimitsOfSize.{w, w} C] [HasBinaryProducts C]
    [A.Full] [A.Faithful] [A.IsDense]
    (F : Sheaf (epimorphicTopology A hG) (Type w))
    {E : C} (qE : (∐ fun r : RelIdx F.obj => A.obj r.obj) ⟶ E)
    (mE : E ⟶ (∐ fun p : ElemIdx F.obj => A.obj p.1) ⨯ (∐ fun p : ElemIdx F.obj => A.obj p.1))
    (hqm : qE ≫ mE = relGenMap A F.obj) [Epi qE] [Mono mE]
    (W : C₀) (a b : A.obj W ⟶ ∐ fun p : ElemIdx F.obj => A.obj p.1) :
    (∃ s : A.obj W ⟶ E, s ≫ mE ≫ prod.fst = a ∧ s ≫ mE ≫ prod.snd = b) ↔
      evalSheaf A hG F W a = evalSheaf A hG F W b :=
  ⟨fun ⟨s, hs₁, hs₂⟩ => evalSheaf_eq_of_relFactor A hG F qE mE hqm W a b s hs₁ hs₂,
   fun heq => relFactor_of_evalSheaf_eq A hG F qE mE hqm W a b heq⟩

/-- Every sheaf `F : Sheaf (epimorphicTopology A hG) (Type w)` lies in the essential image of
`restrictedShrinkYonedaSheaf A hG`. -/
private lemma essSurj_restrictedShrinkYonedaSheaf (hG : SatisfiesGiraudAxioms.{w} C)
    [IsLocallyPresentable.{w} C] [HasLimitsOfSize.{w, w} C] [A.Full] [A.Faithful] [A.IsDense] :
    (restrictedShrinkYonedaSheaf A hG).EssSurj := by
  have := hasLimitsOfSizeShrink.{0, 0, w, w} C
  let J := epimorphicTopology A hG
  refine ⟨fun F => ?_⟩
  let Q : C := ∐ fun p : ElemIdx F.obj => A.obj p.1
  obtain ⟨E, qE, mE, hqm, hqE_epi, hmE_mono⟩ :=
    exists_epi_mono_factorization_of_giraud hG (relGenMap A F.obj)
  let e₁ : E ⟶ Q := mE ≫ prod.fst
  let e₂ : E ⟶ Q := mE ≫ prod.snd
  have hfac_iff (W : C₀) (a b : A.obj W ⟶ Q) :
      (∃ s : A.obj W ⟶ E, s ≫ e₁ = a ∧ s ≫ e₂ = b) ↔
        evalSheaf A hG F W a = evalSheaf A hG F W b :=
    relFactor_iff_evalSheaf_eq A hG F qE mE hqm W a b
  -- `e₁, e₂ : E ⇉ Q` is an equivalence relation in `C`.
  have hRel : IsHomEquivalenceRelation e₁ e₂ := by
    have hjm : JointlyMono₂ e₁ e₂ := ⟨fun T u v h₁ h₂ => by
      apply (cancel_mono mE).1
      apply prod.hom_ext
      · simpa [e₁, Category.assoc] using h₁
      · simpa [e₂, Category.assoc] using h₂⟩
    have hT_iff (T : C) (a b : T ⟶ Q) :
        (∃ s : T ⟶ E, s ≫ e₁ = a ∧ s ≫ e₂ = b) ↔
          ∀ (W : C₀) (f : A.obj W ⟶ T),
            evalSheaf A hG F W (f ≫ a) = evalSheaf A hG F W (f ≫ b) := by
      constructor
      · rintro ⟨s, rfl, rfl⟩ W f
        exact (hfac_iff W (f ≫ s ≫ e₁) (f ≫ s ≫ e₂)).1
          ⟨f ≫ s, Category.assoc _ _ _, Category.assoc _ _ _⟩
      · intro h
        have hlift : ∀ (W : C₀) (f : A.obj W ⟶ T),
            ∃ t : A.obj W ⟶ E, t ≫ mE = f ≫ prod.lift a b := by
          intro W f
          obtain ⟨t, ht₁, ht₂⟩ := (hfac_iff W (f ≫ a) (f ≫ b)).2 (h W f)
          refine ⟨t, ?_⟩
          apply prod.hom_ext
          · change (t ≫ mE) ≫ prod.fst = (f ≫ prod.lift a b) ≫ prod.fst
            rw [Category.assoc, Category.assoc, prod.lift_fst]
            exact ht₁
          · change (t ≫ mE) ≫ prod.snd = (f ≫ prod.lift a b) ≫ prod.snd
            rw [Category.assoc, Category.assoc, prod.lift_snd]
            exact ht₂
        obtain ⟨s, hs⟩ := exists_lift_of_forall_from_gen A hG mE (prod.lift a b) hlift
        refine ⟨s, ?_, ?_⟩
        · change s ≫ mE ≫ prod.fst = a
          rw [← Category.assoc, hs, prod.lift_fst]
        · change s ≫ mE ≫ prod.snd = b
          rw [← Category.assoc, hs, prod.lift_snd]
    refine ⟨hjm, fun T => ⟨?_, ?_, ?_⟩⟩
    · intro a
      exact (hT_iff T a a).2 fun _ _ => rfl
    · intro a b hab
      exact (hT_iff T b a).2 fun W f => ((hT_iff T a b).1 hab W f).symm
    · intro a b c hab hbc
      exact (hT_iff T a c).2 fun W f =>
        ((hT_iff T a b).1 hab W f).trans ((hT_iff T b c).1 hbc W f)
  -- Apply Giraud's axiom (iv) to obtain the quotient `π : Q ⟶ Z`.
  obtain ⟨Z, π, hw, hkp, ⟨hcoeq⟩⟩ := hG.effectiveEquivalenceRelations e₁ e₂ hRel
  have hπ_epi : Epi π := ⟨fun a b hab => Cofork.IsColimit.hom_ext hcoeq hab⟩
  -- Construct the comparison isomorphism `θ : F.obj ⟶ (restrictedShrinkYoneda A).obj Z`.
  let θ : F.obj ⟶ (Presheaf.restrictedShrinkYoneda.{w} A).obj Z :=
    { app := fun X => TypeCat.ofHom fun x =>
        shrinkYonedaObjObjEquiv.symm
          (Sigma.ι (fun p : ElemIdx F.obj => A.obj p.1) ⟨X.unop, x⟩ ≫ π)
      naturality := fun X Y g => by
        ext x
        apply shrinkYonedaObjObjEquiv.injective
        dsimp
        rw [Equiv.apply_symm_apply, shrinkYonedaObjObjEquiv_obj_map, Equiv.apply_symm_apply]
        have heval : evalSheaf A hG F Y.unop
            (A.map g.unop ≫ Sigma.ι (fun p : ElemIdx F.obj => A.obj p.1) ⟨X.unop, x⟩) =
            evalSheaf A hG F Y.unop
              (Sigma.ι (fun p : ElemIdx F.obj => A.obj p.1) ⟨Y.unop, F.obj.map g x⟩) := by
          rw [evalSheaf_comp_ι A hG F ⟨X.unop, x⟩ g.unop,
            evalSheaf_ι A hG F ⟨Y.unop, F.obj.map g x⟩]
          rfl
        obtain ⟨s, hs₁, hs₂⟩ := (hfac_iff Y.unop _ _).2 heval
        change Sigma.ι (fun p : ElemIdx F.obj => A.obj p.1) ⟨Y.unop, F.obj.map g x⟩ ≫ π =
          A.map g.unop ≫ Sigma.ι (fun p : ElemIdx F.obj => A.obj p.1) ⟨X.unop, x⟩ ≫ π
        calc
          Sigma.ι (fun p : ElemIdx F.obj => A.obj p.1) ⟨Y.unop, F.obj.map g x⟩ ≫ π
            = (s ≫ e₂) ≫ π := by rw [hs₂]
          _ = s ≫ e₂ ≫ π := Category.assoc _ _ _
          _ = s ≫ e₁ ≫ π := by rw [hw]
          _ = (s ≫ e₁) ≫ π := (Category.assoc _ _ _).symm
          _ = A.map g.unop ≫ Sigma.ι (fun p : ElemIdx F.obj => A.obj p.1) ⟨X.unop, x⟩ ≫ π := by
                rw [hs₁, Category.assoc] }
  have : IsIso θ := by
    have (X : C₀ᵒᵖ) : IsIso (θ.app X) := by
      rw [isIso_iff_bijective]
      constructor
      · -- Injectivity of `θ.app X`
        intro x₁ x₂ h
        have hπ_eq : Sigma.ι (fun p : ElemIdx F.obj => A.obj p.1) ⟨X.unop, x₁⟩ ≫ π =
            Sigma.ι (fun p : ElemIdx F.obj => A.obj p.1) ⟨X.unop, x₂⟩ ≫ π :=
          shrinkYonedaObjObjEquiv.symm.injective h
        let s : A.obj X.unop ⟶ E := hkp.lift _ _ hπ_eq
        have heval := (hfac_iff X.unop _ _).1 ⟨s, hkp.lift_fst _ _ hπ_eq, hkp.lift_snd _ _ hπ_eq⟩
        rw [evalSheaf_ι A hG F ⟨X.unop, x₁⟩, evalSheaf_ι A hG F ⟨X.unop, x₂⟩] at heval
        exact heval
      · -- Surjectivity of `θ.app X`
        intro f_sh
        let f : A.obj X.unop ⟶ Z := shrinkYonedaObjObjEquiv f_sh
        let S_lift : Sieve X.unop :=
          { arrows := fun U u => ∃ a : A.obj U ⟶ Q, a ≫ π = A.map u ≫ f
            downward_closed := by
              rintro U V u ⟨a, ha⟩ v
              exact ⟨A.map v ≫ a, by rw [Category.assoc, ha, ← A.map_comp_assoc]⟩ }
        have hS_lift : S_lift ∈ J X.unop := by
          change Epi (sieveDesc A S_lift)
          rw [epi_sieveDesc_iff]
          intro T u₁ u₂ hu
          have hpb_epi : Epi (pullback.snd π f) := epi_pullback_snd_of_giraud hG π f
          apply (cancel_epi (pullback.snd π f)).1
          refine hom_ext_of_isDense A fun U h => ?_
          let k : U ⟶ X.unop := A.preimage (h ≫ pullback.snd π f)
          have hk : A.map k = h ≫ pullback.snd π f := A.map_preimage _
          have hk_mem : S_lift k := ⟨h ≫ pullback.fst π f, by
            rw [Category.assoc, pullback.condition, ← Category.assoc, hk]⟩
          calc
            h ≫ pullback.snd π f ≫ u₁ = (h ≫ pullback.snd π f) ≫ u₁ := by simp [Category.assoc]
            _ = A.map k ≫ u₁ := by rw [← hk]
            _ = A.map k ≫ u₂ := hu k hk_mem
            _ = (h ≫ pullback.snd π f) ≫ u₂ := by rw [hk]
            _ = h ≫ pullback.snd π f ≫ u₂ := by simp [Category.assoc]
        have hsh := (isSheaf_iff_isSheaf_of_type _ _).1 F.2 S_lift hS_lift
        let fam : Presieve.FamilyOfElements F.obj S_lift.arrows := fun U u hu =>
          evalSheaf A hG F U hu.choose
        have hcompat : fam.Compatible := by
          rw [Presieve.compatible_iff_sieveCompatible]
          intro U V u v hu
          dsimp [fam]
          rw [← evalSheaf_naturality A hG F v hu.choose]
          have huv : S_lift (v ≫ u) := S_lift.downward_closed hu v
          have hπ_eq : (A.map v ≫ hu.choose) ≫ π = huv.choose ≫ π := by
            rw [Category.assoc, hu.choose_spec, huv.choose_spec, A.map_comp, Category.assoc]
          let s : A.obj V ⟶ E := hkp.lift _ _ hπ_eq
          exact ((hfac_iff V _ _).1 ⟨s, hkp.lift_fst _ _ hπ_eq, hkp.lift_snd _ _ hπ_eq⟩).symm
        let x : F.obj.obj X := hsh.amalgamate fam hcompat
        refine ⟨x, ?_⟩
        apply shrinkYonedaObjObjEquiv.injective
        dsimp [θ]
        rw [Equiv.apply_symm_apply]
        change Sigma.ι (fun p : ElemIdx F.obj => A.obj p.1) ⟨X.unop, x⟩ ≫ π = f
        apply (epi_sieveDesc_iff A S_lift).1 hS_lift
        intro U u hu
        have heval : evalSheaf A hG F U
            (A.map u ≫ Sigma.ι (fun p : ElemIdx F.obj => A.obj p.1) ⟨X.unop, x⟩) =
            evalSheaf A hG F U hu.choose := by
          rw [evalSheaf_comp_ι A hG F ⟨X.unop, x⟩ u]
          exact hsh.valid_glue hcompat u hu
        obtain ⟨s, hs₁, hs₂⟩ := (hfac_iff U _ _).2 heval
        rw [← Category.assoc, ← hs₁, Category.assoc, hw, reassoc_of% hs₂, hu.choose_spec]
    exact NatIso.isIso_of_isIso_app θ
  let eF : F.obj ≅ (Presheaf.restrictedShrinkYoneda.{w} A).obj Z := asIso θ
  let eObj : F ≅ (restrictedShrinkYonedaSheaf A hG).obj Z :=
    ObjectProperty.isoMk _ eF
  exact ⟨Z, ⟨eObj.symm⟩⟩

end GiraudToSheaf

/-! ### Part 2: HTT Proposition 6.1.0.1 and Definition 6.1.0.2 -/

/-- **(C) ⇒ (A)** of HTT Proposition 6.1.0.1 (Giraud's theorem): every category satisfying
Giraud's axioms is equivalent to the category of sheaves of `w`-small sets on a `w`-small
Grothendieck site. -/
theorem isEquivSheafCategory_of_satisfiesGiraudAxioms {C : Type u} [Category.{v} C]
    (hG : SatisfiesGiraudAxioms.{w} C) : IsEquivSheafCategory.{w} C := by
  have := hG.presentable
  have : HasLimitsOfSize.{w, w} C := hasLimitsOfSize_of_isLocallyPresentable
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  let P := isCardinalPresentable C κ
  let C₀ := SmallModel.{w} P.FullSubcategory
  let e : P.FullSubcategory ≌ C₀ := equivSmallModel.{w} P.FullSubcategory
  let A : C₀ ⥤ C := e.inverse ⋙ P.ι
  have : A.Full := inferInstance
  have : A.Faithful := inferInstance
  have : A.IsDense := inferInstance
  let R' := restrictedShrinkYonedaSheaf A hG
  have : (Presheaf.restrictedShrinkYoneda.{w} A).Full := inferInstance
  have : (Presheaf.restrictedShrinkYoneda.{w} A).Faithful := inferInstance
  have : R'.Full := ⟨fun f =>
    ⟨(Presheaf.restrictedShrinkYoneda.{w} A).preimage f.hom, by
      ext1; exact (Presheaf.restrictedShrinkYoneda.{w} A).map_preimage f.hom⟩⟩
  have : R'.Faithful := ⟨fun h =>
    (Presheaf.restrictedShrinkYoneda.{w} A).map_injective (congrArg (fun f => f.hom) h)⟩
  have : R'.EssSurj := essSurj_restrictedShrinkYonedaSheaf A hG
  have : R'.IsEquivalence := {}
  exact ⟨C₀, inferInstance, epimorphicTopology A hG, ⟨R'.asEquivalence⟩⟩

/-- **HTT Proposition 6.1.0.1** (Giraud's characterization of ordinary Grothendieck topoi):
for any category `C`, the following three conditions are equivalent:
- `(A)` `C` is equivalent to `Sheaf J (Type w)` for some `w`-small Grothendieck site `(C₀, J)`;
- `(B)` `C` is equivalent to a left exact localization of `C₀ᵒᵖ ⥤ Type w` for some `w`-small
  category `C₀`;
- `(C)` `C` satisfies Giraud's axioms (`IsLocallyPresentable.{w} C`, universal `w`-small colimits,
  disjoint binary coproducts, and effective equivalence relations). -/
theorem ordinaryTopos_tfae (C : Type u) [Category.{v} C] :
    List.TFAE
      [IsEquivSheafCategory.{w} C,
       IsLeftExactPresheafLocalization.{w} C,
       SatisfiesGiraudAxioms.{w} C] := by
  tfae_have 1 → 2 := isLeftExactPresheafLocalization_of_isEquivSheafCategory
  tfae_have 2 → 1 := isEquivSheafCategory_of_isLeftExactPresheafLocalization
  tfae_have 1 → 3 := satisfiesGiraudAxioms_of_isEquivSheafCategory
  tfae_have 3 → 1 := isEquivSheafCategory_of_satisfiesGiraudAxioms
  tfae_finish

/-- Equivalence **(A) ↔ (C)** of HTT Proposition 6.1.0.1. -/
theorem isEquivSheafCategory_iff_satisfiesGiraudAxioms {C : Type u} [Category.{v} C] :
    IsEquivSheafCategory.{w} C ↔ SatisfiesGiraudAxioms.{w} C :=
  (ordinaryTopos_tfae.{w} C).out 1 3

/-- Equivalence **(B) ↔ (C)** of HTT Proposition 6.1.0.1. -/
theorem isLeftExactPresheafLocalization_iff_satisfiesGiraudAxioms {C : Type u} [Category.{v} C] :
    IsLeftExactPresheafLocalization.{w} C ↔ SatisfiesGiraudAxioms.{w} C :=
  (ordinaryTopos_tfae.{w} C).out 2 3

/-- **HTT Definition 6.1.0.2**: an ordinary category `C` is called a *(Grothendieck) topos*
(`IsOrdinaryTopos.{w} C`) if it satisfies the equivalent conditions of HTT Proposition 6.1.0.1. -/
def IsOrdinaryTopos (C : Type u) [Category.{v} C] : Prop :=
  IsEquivSheafCategory.{w} C

/-- An ordinary topos is equivalently a sheaf category on a `w`-small site. -/
theorem isOrdinaryTopos_iff_isEquivSheafCategory {C : Type u} [Category.{v} C] :
    IsOrdinaryTopos.{w} C ↔ IsEquivSheafCategory.{w} C :=
  Iff.rfl

/-- An ordinary topos is equivalently a left exact localization of presheaves on a `w`-small
category. -/
theorem isOrdinaryTopos_iff_isLeftExactPresheafLocalization {C : Type u} [Category.{v} C] :
    IsOrdinaryTopos.{w} C ↔ IsLeftExactPresheafLocalization.{w} C :=
  isEquivSheafCategory_iff_isLeftExactPresheafLocalization

/-- An ordinary topos is equivalently a category satisfying Giraud's axioms. -/
theorem isOrdinaryTopos_iff_satisfiesGiraudAxioms {C : Type u} [Category.{v} C] :
    IsOrdinaryTopos.{w} C ↔ SatisfiesGiraudAxioms.{w} C :=
  isEquivSheafCategory_iff_satisfiesGiraudAxioms

/-- Being an ordinary topos is invariant under equivalence of categories. -/
theorem isOrdinaryTopos_of_equivalence {C : Type u} [Category.{v} C]
    {D : Type*} [Category* D] (e : C ≌ D) (hD : IsOrdinaryTopos.{w} D) :
    IsOrdinaryTopos.{w} C := by
  obtain ⟨C₀, _, J, ⟨e'⟩⟩ := hD
  exact ⟨C₀, inferInstance, J, ⟨e.trans e'⟩⟩

end HigherToposTheory
