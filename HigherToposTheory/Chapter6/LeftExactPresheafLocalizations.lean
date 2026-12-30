module

public import Mathlib.CategoryTheory.Limits.Shapes.DisjointCoproduct
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.Localization
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import HigherToposTheory.Chapter6.OrdinaryEffectiveEpimorphisms
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Over
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Types.Coequalizers
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Equalizers
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Presentable.OrthogonalReflection
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.Sites.IsSheafFor
import Mathlib.CategoryTheory.Sites.Sieves.Presheaf
import Mathlib.CategoryTheory.Sites.Sieves.Shrink
import HigherToposTheory.Chapter6.EffectiveRelationsInSets

/-!
# Left exact localizations of presheaves and Giraud axioms for sheaf topoi

This module defines the three conditions of
[HTT Proposition 6.1.0.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=546)
(April 9, 2017, printed pp. 528–529) and proves:

1. **(A) ↔ (B)**: `isEquivSheafCategory_iff_isLeftExactPresheafLocalization`.
   A category `C` is equivalent to `Sheaf J (Type w)` for a `w`-small Grothendieck site `(C₀, J)`
   if and only if it is equivalent to a left exact reflective localization of `C₀ᵒᵖ ⥤ Type w`
   for some `w`-small category `C₀` (with no accessibility assumption, cf. Remark 6.1.0.5).
2. **(A) ⇒ (C)**: `satisfiesGiraudAxioms_of_isEquivSheafCategory`.
   Every category equivalent to `Sheaf J (Type w)` satisfies Giraud's axioms:
   (i) `IsLocallyPresentable.{w}` (which also yields Remark 6.1.0.5's automatic accessibility
       for every left exact localization of set-valued presheaves),
   (ii) universal `w`-small colimits,
   (iii) disjoint binary coproducts, and
   (iv) effective equivalence relations.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

namespace HigherToposTheory

/-! ### Conditions of HTT Proposition 6.1.0.1 -/

/-- Condition (A) of HTT Proposition 6.1.0.1: `C` is equivalent to the category of sheaves of
`w`-small sets on some `w`-small Grothendieck site. -/
def IsEquivSheafCategory (C : Type u) [Category.{v} C] : Prop :=
  ∃ (C₀ : Type w) (_ : SmallCategory C₀) (J : GrothendieckTopology C₀),
    Nonempty (C ≌ Sheaf J (Type w))

/-- Condition (B) of HTT Proposition 6.1.0.1: `C` is equivalent to a left exact localization
of the category of presheaves of `w`-small sets on some `w`-small category `C₀`. No
accessibility condition is assumed (cf. Remark 6.1.0.5). -/
def IsLeftExactPresheafLocalization (C : Type u) [Category.{v} C] : Prop :=
  ∃ (C₀ : Type w) (_ : SmallCategory C₀)
    (L : (C₀ᵒᵖ ⥤ Type w) ⥤ C) (R : C ⥤ (C₀ᵒᵖ ⥤ Type w)),
    Nonempty (L ⊣ R) ∧ R.Full ∧ R.Faithful ∧ PreservesFiniteLimits L

/-- Condition (C)(ii) of HTT Proposition 6.1.0.1 (detailed in §6.1.1(ii)): pullbacks exist and
for every morphism `f : T ⟶ S`, pullback along `f` preserves all `w`-small colimits. -/
def HasUniversalOrdinarySmallColimits (C : Type u) [Category.{v} C] : Prop :=
  ∀ {S T : C} (f : T ⟶ S),
    ∃ _ : HasPullbacksAlong f, PreservesColimitsOfSize.{w, w} (Over.pullback f)

/-- Condition (C)(iii) of HTT Proposition 6.1.0.1 (detailed in §6.1.1(iii)): every pushout
square whose top-left corner is an initial object is also a pullback square. -/
def HasDisjointBinaryCoproducts (C : Type u) [Category.{v} C] : Prop :=
  ∀ {I X Y Z : C}, IsInitial I →
    ∀ {f : I ⟶ X} {g : I ⟶ Y} {inl : X ⟶ Z} {inr : Y ⟶ Z},
      IsPushout f g inl inr → IsPullback f g inl inr

/-- Condition (C)(iv) of HTT Proposition 6.1.0.1 (detailed in §6.1.1(iv)): every equivalence
relation in HTT's sense (`IsHomEquivalenceRelation`) is the kernel pair of a coequalizer. -/
def HasEffectiveEquivalenceRelations (C : Type u) [Category.{v} C] : Prop :=
  ∀ {R X : C} (q₁ q₂ : R ⟶ X), IsHomEquivalenceRelation q₁ q₂ →
    ∃ (Q : C) (π : X ⟶ Q) (w : q₁ ≫ π = q₂ ≫ π),
      IsKernelPair π q₁ q₂ ∧ Nonempty (IsColimit (Cofork.ofπ π w))

/-- Condition (C) of HTT Proposition 6.1.0.1: Giraud's axioms for an ordinary category `C`. -/
structure SatisfiesGiraudAxioms (C : Type u) [Category.{v} C] : Prop where
  /-- (i) `C` is presentable (`IsLocallyPresentable.{w} C`). -/
  presentable : IsLocallyPresentable.{w} C
  /-- (ii) `w`-small colimits in `C` are universal. -/
  universalColimits : HasUniversalOrdinarySmallColimits.{w} C
  /-- (iii) Binary coproducts in `C` are disjoint. -/
  disjointCoproducts : HasDisjointBinaryCoproducts C
  /-- (iv) Equivalence relations in `C` are effective. -/
  effectiveEquivalenceRelations : HasEffectiveEquivalenceRelations C

/-! ### Part 1: (A) ⇒ (B) -/

/-- Every category of sheaves of sets on a small Grothendieck site is a left exact
localization of presheaves on the underlying small category. -/
theorem isLeftExactPresheafLocalization_of_isEquivSheafCategory {C : Type u} [Category.{v} C]
    (h : IsEquivSheafCategory.{w} C) : IsLeftExactPresheafLocalization.{w} C := by
  obtain ⟨C₀, _, J, ⟨e⟩⟩ := h
  refine ⟨C₀, inferInstance, presheafToSheaf J (Type w) ⋙ e.inverse,
    e.functor ⋙ sheafToPresheaf J (Type w),
    ⟨(sheafificationAdjunction J (Type w)).comp e.symm.toAdjunction⟩,
    inferInstance, inferInstance, inferInstance⟩

/-! ### Auxiliary lemmas for `shrinkYoneda` on a small category -/

/-- For a `w`-small category `C₀`, `shrinkYoneda.{w}.obj X ≅ yoneda.obj X`. -/
private noncomputable def shrinkYonedaIsoYonedaObj {C₀ : Type w} [SmallCategory C₀] (X : C₀) :
    shrinkYoneda.{w}.obj X ≅ yoneda.obj X :=
  NatIso.ofComponents (fun _ => Equiv.toIso shrinkYonedaObjObjEquiv) fun {U V} g => by
    ext x
    exact shrinkYonedaObjObjEquiv_obj_map g x

/-- On a `w`-small category, `Presieve.IsSheafFor F S.arrows` holds iff precomposition with
`S.functorInclusion : S.functor ⟶ yoneda.obj X` is bijective. -/
private lemma isSheafFor_iff_bijective_functorInclusion_comp {C₀ : Type w} [SmallCategory C₀]
    {X : C₀} (S : Sieve X) (F : C₀ᵒᵖ ⥤ Type w) :
    Presieve.IsSheafFor F S.arrows ↔
      Function.Bijective (fun g : yoneda.obj X ⟶ F => S.functorInclusion ≫ g) := by
  rw [Presieve.isSheafFor_iff_bijective_shrinkFunctor_ι_comp]
  let eS : (Sieve.shrinkFunctor.{w} S).toFunctor ≅ S.functor := Sieve.shrinkFunctorIsoFunctor S
  let eY : shrinkYoneda.{w}.obj X ≅ yoneda.obj X := shrinkYonedaIsoYonedaObj X
  have hcomm : (Sieve.shrinkFunctor.{w} S).ι ≫ eY.hom = eS.hom ≫ S.functorInclusion := by
    ext Y ⟨f, hf⟩
    rfl
  have hfn : (fun g : shrinkYoneda.{w}.obj X ⟶ F => (Sieve.shrinkFunctor.{w} S).ι ≫ g) =
      (fun h : S.functor ⟶ F => eS.hom ≫ h) ∘
        (fun g : yoneda.obj X ⟶ F => S.functorInclusion ≫ g) ∘
        (fun g : shrinkYoneda.{w}.obj X ⟶ F => eY.inv ≫ g) := by
    funext g
    dsimp only [Function.comp_apply]
    rw [← Category.assoc, ← hcomm, Category.assoc, Iso.hom_inv_id_assoc]
  have hb₁ : Function.Bijective (fun h : S.functor ⟶ F => eS.hom ≫ h) :=
    ⟨fun a b h => (cancel_epi eS.hom).1 h, fun b => ⟨eS.inv ≫ b, by simp⟩⟩
  have hb₂ : Function.Bijective (fun g : shrinkYoneda.{w}.obj X ⟶ F => eY.inv ≫ g) :=
    ⟨fun a b h => (cancel_epi eY.inv).1 h, fun b => ⟨eY.hom ≫ b, by simp⟩⟩
  rw [hfn]
  constructor
  · intro h
    have h1 : Function.Bijective ((fun g : yoneda.obj X ⟶ F => S.functorInclusion ≫ g) ∘
        (fun g : shrinkYoneda.{w}.obj X ⟶ F => eY.inv ≫ g)) := by
      have : (fun g : yoneda.obj X ⟶ F => S.functorInclusion ≫ g) ∘
          (fun g : shrinkYoneda.{w}.obj X ⟶ F => eY.inv ≫ g) =
          (Equiv.ofBijective _ hb₁).symm ∘
            ((fun h : S.functor ⟶ F => eS.hom ≫ h) ∘
              (fun g : yoneda.obj X ⟶ F => S.functorInclusion ≫ g) ∘
              (fun g : shrinkYoneda.{w}.obj X ⟶ F => eY.inv ≫ g)) := by
        funext g
        exact ((Equiv.ofBijective _ hb₁).symm_apply_apply _).symm
      rw [this]
      exact (Equiv.ofBijective _ hb₁).symm.bijective.comp h
    have : (fun g : yoneda.obj X ⟶ F => S.functorInclusion ≫ g) =
        ((fun g : yoneda.obj X ⟶ F => S.functorInclusion ≫ g) ∘
          (fun g : shrinkYoneda.{w}.obj X ⟶ F => eY.inv ≫ g)) ∘
          (Equiv.ofBijective _ hb₂).symm := by
      funext g
      change S.functorInclusion ≫ g = S.functorInclusion ≫
        (Equiv.ofBijective _ hb₂) ((Equiv.ofBijective _ hb₂).symm g)
      rw [Equiv.apply_symm_apply]
    rw [this]
    exact h1.comp (Equiv.ofBijective _ hb₂).symm.bijective
  · intro h
    exact hb₁.comp (h.comp hb₂)

/-! ### Part 2: (B) ⇒ (A) -/

section LeftExactLocalizationToSheaf

variable {C₀ : Type w} [SmallCategory C₀]
variable {C : Type u} [Category.{v} C]
variable {L : (C₀ᵒᵖ ⥤ Type w) ⥤ C} {R : C ⥤ (C₀ᵒᵖ ⥤ Type w)}

/-- A pointwise surjective morphism of presheaves is a coequalizer of its kernel pair. -/
private noncomputable def isColimitCoforkOfPointwiseSurjective {P Q : C₀ᵒᵖ ⥤ Type w}
    (e : P ⟶ Q) (he : ∀ X : C₀ᵒᵖ, Function.Surjective (e.app X)) :
    IsColimit (Cofork.ofπ e (pullback.condition (f := e) (g := e))) := by
  refine evaluationJointlyReflectsColimits _ fun X => ?_
  have hepi : EffectiveEpi (e.app X) := (effectiveEpi_iff_surjective_types (e.app X)).2 (he X)
  have hkp : IsKernelPair (e.app X) ((pullback.fst e e).app X) ((pullback.snd e e).app X) :=
    (IsPullback.of_hasPullback e e).map ((evaluation C₀ᵒᵖ (Type w)).obj X)
  have hc : Nonempty (IsColimit (Cofork.ofπ (e.app X) (congrArg (fun η => η.app X)
      (pullback.condition (f := e) (g := e))))) :=
    (effectiveEpi_iff_nonempty_isColimit_cofork hkp).1 hepi
  exact (isColimitMapCoconeCoforkEquiv ((evaluation C₀ᵒᵖ (Type w)).obj X)
    (pullback.condition (f := e) (g := e))).symm hc.some

/-- The natural map `(S.pullback f).functor ⟶ S.functor` given by postcomposition with `f`. -/
private def sievePullbackMap {X Y : C₀} (S : Sieve X) (f : Y ⟶ X) :
    (S.pullback f).functor ⟶ S.functor where
  app Z := TypeCat.ofHom fun g => ⟨g.1 ≫ f, g.2⟩
  naturality _ _ h := by
    ext g
    apply Subtype.ext
    exact Category.assoc h.unop g.1 f

/-- Pullback of a sieve along a morphism in `C₀` forms a pullback square of presheaves. -/
private lemma isPullback_sievePullback {X Y : C₀} (S : Sieve X) (f : Y ⟶ X) :
    IsPullback (sievePullbackMap S f) (S.pullback f).functorInclusion
      S.functorInclusion (yoneda.map f) := by
  refine IsPullback.of_forall_isPullback_app fun Z => ?_
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext g
    rfl
  · rintro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ⟨_, h₂⟩
    exact Subtype.ext h₂
  · rintro ⟨h, hh⟩ g hEq
    change h = g ≫ f at hEq
    refine ⟨⟨g, ?_⟩, ?_, rfl⟩
    · change S (g ≫ f)
      rw [← hEq]
      exact hh
    · apply Subtype.ext
      exact hEq.symm

/-- Given `S, R' : Sieve X` such that `L` inverts `(R'.pullback f).functorInclusion` for every
`f ∈ S`, `L` also inverts `(S ⊓ R').functor ⟶ S.functor`. -/
private lemma isIso_map_inf_le_left (adj : L ⊣ R) [PreservesFiniteLimits L]
    {X : C₀} (S R' : Sieve X)
    (hR : ∀ ⦃Y : C₀⦄ ⦃f : Y ⟶ X⦄, S f → IsIso (L.map (R'.pullback f).functorInclusion)) :
    IsIso (L.map (Sieve.natTransOfLe (inf_le_left : S ⊓ R' ≤ S))) := by
  have : L.IsLeftAdjoint := ⟨R, ⟨adj⟩⟩
  let idx := Σ Y : C₀, { f : Y ⟶ X // S f }
  let P : C₀ᵒᵖ ⥤ Type w := ∐ fun p : idx => yoneda.obj p.1
  let P' : C₀ᵒᵖ ⥤ Type w := ∐ fun p : idx => (R'.pullback p.2.1).functor
  let e : P ⟶ S.functor := Sigma.desc fun p => S.toFunctor p.2.1 p.2.2
  let e'_comp (p : idx) : (R'.pullback p.2.1).functor ⟶ (S ⊓ R').functor :=
    { app := fun Z => TypeCat.ofHom fun g =>
        ⟨g.1 ≫ p.2.1, ⟨S.downward_closed p.2.2 g.1, g.2⟩⟩
      naturality := fun _ _ h => by
        ext g
        apply Subtype.ext
        exact Category.assoc h.unop g.1 p.2.1 }
  let e' : P' ⟶ (S ⊓ R').functor := Sigma.desc e'_comp
  let j : P' ⟶ P := Limits.Sigma.map fun p => (R'.pullback p.2.1).functorInclusion
  let inc : (S ⊓ R').functor ⟶ S.functor := Sieve.natTransOfLe (inf_le_left : S ⊓ R' ≤ S)
  have hj_ι (p : idx) :
      Sigma.ι (fun q : idx => (R'.pullback q.2.1).functor) p ≫ j =
        (R'.pullback p.2.1).functorInclusion ≫ Sigma.ι (fun q : idx => yoneda.obj q.1) p := by
    simp [j]
  have hsq : j ≫ e = e' ≫ inc := by
    apply Sigma.hom_ext
    intro p
    rw [reassoc_of% (hj_ι p)]
    simp only [e, e', Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc]
    ext Z g
    rfl
  have he_surj : ∀ Z : C₀ᵒᵖ, Function.Surjective (e.app Z) := by
    intro Z ⟨g, hg⟩
    refine ⟨(Sigma.ι (fun p : idx => yoneda.obj p.1) ⟨Z.unop, g, hg⟩).app Z (𝟙 Z.unop), ?_⟩
    have h1 := congrArg (fun η : yoneda.obj Z.unop ⟶ S.functor => η.app Z (𝟙 Z.unop))
      (Sigma.ι_comp_desc (fun p : idx => S.toFunctor p.2.1 p.2.2) ⟨Z.unop, g, hg⟩)
    change (e.app Z) ((Sigma.ι (fun p : idx => yoneda.obj p.1) ⟨Z.unop, g, hg⟩).app Z (𝟙 Z.unop)) =
      ⟨g, hg⟩
    have hcomp : ((Sigma.ι (fun p : idx => yoneda.obj p.1) ⟨Z.unop, g, hg⟩ ≫ e).app Z) (𝟙 Z.unop) =
        (e.app Z) ((Sigma.ι (fun p : idx => yoneda.obj p.1) ⟨Z.unop, g, hg⟩).app Z (𝟙 Z.unop)) := rfl
    rw [← hcomp]
    change ((Sigma.ι (fun p : idx => yoneda.obj p.1) ⟨Z.unop, g, hg⟩ ≫
      Sigma.desc (fun p : idx => S.toFunctor p.2.1 p.2.2)).app Z) (𝟙 Z.unop) = ⟨g, hg⟩
    rw [h1]
    apply Subtype.ext
    exact Category.id_comp g
  have he'_surj : ∀ Z : C₀ᵒᵖ, Function.Surjective (e'.app Z) := by
    intro Z ⟨g, hgS, hgR⟩
    refine ⟨(Sigma.ι (fun p : idx => (R'.pullback p.2.1).functor)
      ⟨Z.unop, g, hgS⟩).app Z ⟨𝟙 Z.unop, by simpa using hgR⟩, ?_⟩
    have h1 := congrArg (fun η : (R'.pullback g).functor ⟶ (S ⊓ R').functor =>
      η.app Z ⟨𝟙 Z.unop, by simpa using hgR⟩)
      (Sigma.ι_comp_desc e'_comp ⟨Z.unop, g, hgS⟩)
    have hcomp : ((Sigma.ι (fun p : idx => (R'.pullback p.2.1).functor)
        ⟨Z.unop, g, hgS⟩ ≫ e').app Z) ⟨𝟙 Z.unop, by simpa using hgR⟩ =
        (e'.app Z) ((Sigma.ι (fun p : idx => (R'.pullback p.2.1).functor)
          ⟨Z.unop, g, hgS⟩).app Z ⟨𝟙 Z.unop, by simpa using hgR⟩) := rfl
    rw [← hcomp]
    change ((Sigma.ι (fun p : idx => (R'.pullback p.2.1).functor)
      ⟨Z.unop, g, hgS⟩ ≫ Sigma.desc e'_comp).app Z) ⟨𝟙 Z.unop, by simpa using hgR⟩ = _
    rw [h1]
    apply Subtype.ext
    exact Category.id_comp g
  have hmono_inc : Mono inc := by
    have (Z : C₀ᵒᵖ) : Mono (inc.app Z) := by
      rw [mono_iff_injective]
      intro a b h
      have hval : ((inc.app Z) a).1 = ((inc.app Z) b).1 := congrArg Subtype.val h
      exact Subtype.ext hval
    exact NatTrans.mono_of_mono_app inc
  have hmono_j : Mono j := by
    have (W : C₀ᵒᵖ) : Mono (j.app W) := by
      rw [mono_iff_injective]
      let evW := (evaluation C₀ᵒᵖ (Type w)).obj W
      let hc₁_raw := isColimitOfPreserves evW
        (coproductIsCoproduct (fun p : idx => (R'.pullback p.2.1).functor))
      let hc₂_raw := isColimitOfPreserves evW
        (coproductIsCoproduct (fun p : idx => yoneda.obj p.1))
      let hc₁ : IsColimit (Cofan.mk (P'.obj W) fun p : idx =>
          (Sigma.ι (fun q : idx => (R'.pullback q.2.1).functor) p).app W) :=
        Cofan.IsColimit.mk _
          (fun s => hc₁_raw.desc
            { pt := s.pt
              ι :=
                { app := fun ⟨p⟩ => s.inj p
                  naturality := by rintro ⟨a⟩ ⟨b⟩ f; obtain rfl := Discrete.eq_of_hom f; simp } })
          (fun s p => by
            simpa [evW] using hc₁_raw.fac
              { pt := s.pt
                ι :=
                  { app := fun ⟨q⟩ => s.inj q
                    naturality := by rintro ⟨a⟩ ⟨b⟩ f; obtain rfl := Discrete.eq_of_hom f; simp } } ⟨p⟩)
          (fun s m hm => hc₁_raw.uniq
            { pt := s.pt
              ι :=
                { app := fun ⟨q⟩ => s.inj q
                  naturality := by rintro ⟨a⟩ ⟨b⟩ f; obtain rfl := Discrete.eq_of_hom f; simp } }
            m (by rintro ⟨p⟩; simpa [evW] using hm p))
      let hc₂ : IsColimit (Cofan.mk (P.obj W) fun p : idx =>
          (Sigma.ι (fun q : idx => yoneda.obj q.1) p).app W) :=
        Cofan.IsColimit.mk _
          (fun s => hc₂_raw.desc
            { pt := s.pt
              ι :=
                { app := fun ⟨p⟩ => s.inj p
                  naturality := by rintro ⟨a⟩ ⟨b⟩ f; obtain rfl := Discrete.eq_of_hom f; simp } })
          (fun s p => by
            simpa [evW] using hc₂_raw.fac
              { pt := s.pt
                ι :=
                  { app := fun ⟨q⟩ => s.inj q
                    naturality := by rintro ⟨a⟩ ⟨b⟩ f; obtain rfl := Discrete.eq_of_hom f; simp } } ⟨p⟩)
          (fun s m hm => hc₂_raw.uniq
            { pt := s.pt
              ι :=
                { app := fun ⟨q⟩ => s.inj q
                  naturality := by rintro ⟨a⟩ ⟨b⟩ f; obtain rfl := Discrete.eq_of_hom f; simp } }
            m (by rintro ⟨p⟩; simpa [evW] using hm p))
      let e₁ : P'.obj W ≅ Σ p : idx, ((R'.pullback p.2.1).functor).obj W :=
        hc₁.coconePointUniqueUpToIso
          ((Types.coproductColimitCocone (fun q : idx =>
            ((R'.pullback q.2.1).functor).obj W)).isColimit)
      let e₂ : P.obj W ≅ Σ p : idx, (yoneda.obj p.1).obj W :=
        hc₂.coconePointUniqueUpToIso
          ((Types.coproductColimitCocone (fun q : idx => (yoneda.obj q.1).obj W)).isColimit)
      let fMap : (Σ p : idx, ((R'.pullback p.2.1).functor).obj W) ⟶
          (Σ p : idx, (yoneda.obj p.1).obj W) :=
        TypeCat.ofHom fun x => ⟨x.1, x.2.1⟩
      have hcomm : j.app W ≫ e₂.hom = e₁.hom ≫ fMap := by
        apply hc₁.hom_ext
        intro ⟨p⟩
        have h1 : (Sigma.ι (fun q : idx => (R'.pullback q.2.1).functor) p).app W ≫ j.app W =
            ((R'.pullback p.2.1).functorInclusion).app W ≫
              (Sigma.ι (fun q : idx => yoneda.obj q.1) p).app W :=
          congrArg (fun η => η.app W) (hj_ι p)
        have h2 : (Sigma.ι (fun q : idx => yoneda.obj q.1) p).app W ≫ e₂.hom =
            TypeCat.ofHom (fun x : (yoneda.obj p.1).obj W =>
              (⟨p, x⟩ : Σ q : idx, (yoneda.obj q.1).obj W)) :=
          hc₂.comp_coconePointUniqueUpToIso_hom
            (Types.coproductColimitCocone (fun q : idx => (yoneda.obj q.1).obj W)).isColimit ⟨p⟩
        have h3 : (Sigma.ι (fun q : idx => (R'.pullback q.2.1).functor) p).app W ≫ e₁.hom =
            TypeCat.ofHom (fun x : ((R'.pullback p.2.1).functor).obj W =>
              (⟨p, x⟩ : Σ q : idx, ((R'.pullback q.2.1).functor).obj W)) :=
          hc₁.comp_coconePointUniqueUpToIso_hom
            (Types.coproductColimitCocone (fun q : idx =>
              ((R'.pullback q.2.1).functor).obj W)).isColimit ⟨p⟩
        change (Sigma.ι (fun q : idx => (R'.pullback q.2.1).functor) p).app W ≫ j.app W ≫ e₂.hom =
          (Sigma.ι (fun q : idx => (R'.pullback q.2.1).functor) p).app W ≫ e₁.hom ≫ fMap
        rw [reassoc_of% h1, h2, reassoc_of% h3]
        apply ConcreteCategory.hom_ext
        intro g
        rfl
      have hcomp : j.app W = (e₁.hom ≫ fMap) ≫ e₂.inv := by
        rw [Iso.eq_comp_inv]
        exact hcomm
      rw [hcomp]
      have hfMap : Function.Injective fMap := by
        rintro ⟨p₁, g₁⟩ ⟨p₂, g₂⟩ h
        have hp : p₁ = p₂ := congrArg Sigma.fst h
        subst hp
        have hg : g₁.1 = g₂.1 := eq_of_heq (Sigma.mk.inj_iff.1 h).2
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext hg))
      exact (mono_iff_injective e₂.inv).1 inferInstance |>.comp
        (hfMap.comp ((mono_iff_injective e₁.hom).1 inferInstance))
    exact NatTrans.mono_of_mono_app j
  -- Show `j ≫ e = e' ≫ inc` is a pullback square.
  have hpb_j : IsPullback j e' e inc := by
    refine IsPullback.of_forall_isPullback_app fun Z => ?_
    rw [Types.isPullback_iff]
    refine ⟨congrArg (fun η => η.app Z) hsq, ?_, ?_⟩
    · intro x₁ x₂ ⟨hj, _⟩
      exact (mono_iff_injective (j.app Z)).1 inferInstance hj
    · intro x ⟨y, hyS, hyR⟩ hEq
      have hx_rep : ∃ (p : idx) (g : Z.unop ⟶ p.1),
          (Sigma.ι (fun q : idx => yoneda.obj q.1) p).app Z g = x := by
        let hc := isColimitOfPreserves ((evaluation C₀ᵒᵖ (Type w)).obj Z)
          (coproductIsCoproduct (fun q : idx => yoneda.obj q.1))
        obtain ⟨⟨p⟩, g, hg⟩ := Types.jointly_surjective_of_isColimit hc x
        exact ⟨p, g, hg⟩
      obtain ⟨p, g, rfl⟩ := hx_rep
      have hg_eq : g ≫ p.2.1 = y := by
        have h1 := congrArg (fun η : yoneda.obj p.1 ⟶ S.functor => η.app Z g)
          (Sigma.ι_comp_desc (fun q : idx => S.toFunctor q.2.1 q.2.2) p)
        have h2 : ((Sigma.ι (fun q : idx => yoneda.obj q.1) p ≫
            Sigma.desc (fun q : idx => S.toFunctor q.2.1 q.2.2)).app Z) g = ⟨y, hyS⟩ := hEq
        rw [h1] at h2
        exact congrArg Subtype.val h2
      have hgR : (R'.pullback p.2.1) g := by
        change R' (g ≫ p.2.1)
        rw [hg_eq]
        exact hyR
      refine ⟨(Sigma.ι (fun q : idx => (R'.pullback q.2.1).functor) p).app Z ⟨g, hgR⟩, ?_, ?_⟩
      · have h1 := congrArg (fun η : (R'.pullback p.2.1).functor ⟶ P => η.app Z ⟨g, hgR⟩) (hj_ι p)
        change ((Sigma.ι (fun q : idx => (R'.pullback q.2.1).functor) p ≫ j).app Z) ⟨g, hgR⟩ = _
        rw [h1]
        rfl
      · apply Subtype.ext
        have h1 := congrArg (fun η : (R'.pullback p.2.1).functor ⟶ (S ⊓ R').functor =>
          η.app Z ⟨g, hgR⟩) (Sigma.ι_comp_desc e'_comp p)
        change (((Sigma.ι (fun q : idx => (R'.pullback q.2.1).functor) p ≫
          Sigma.desc e'_comp).app Z) ⟨g, hgR⟩).1 = y
        rw [h1]
        exact hg_eq
  -- `L.map j` is an isomorphism because `L` preserves coproducts and inverts each component.
  have hLj : IsIso (L.map j) := by
    have (p : idx) : IsIso (L.map (R'.pullback p.2.1).functorInclusion) := hR p.2.2
    let hcP' := isColimitOfPreserves L
      (coproductIsCoproduct (fun p : idx => (R'.pullback p.2.1).functor))
    let hcP := isColimitOfPreserves L (coproductIsCoproduct (fun p : idx => yoneda.obj p.1))
    let invCoc : Cocone ((Discrete.functor fun p : idx => yoneda.obj p.1) ⋙ L) :=
      { pt := L.obj P'
        ι :=
          { app := fun ⟨p⟩ =>
              inv (L.map (R'.pullback p.2.1).functorInclusion) ≫
                L.map (Sigma.ι (fun q : idx => (R'.pullback q.2.1).functor) p)
            naturality := by rintro ⟨a⟩ ⟨b⟩ f; obtain rfl := Discrete.eq_of_hom f; simp } }
    let invJ : L.obj P ⟶ L.obj P' := hcP.desc invCoc
    refine ⟨invJ, ?_, ?_⟩
    · apply hcP'.hom_ext
      intro ⟨p⟩
      dsimp [invJ]
      rw [← L.map_comp_assoc, hj_ι p, L.map_comp, Category.assoc]
      have hfac := hcP.fac invCoc ⟨p⟩
      dsimp [invCoc] at hfac
      rw [hfac, IsIso.hom_inv_id_assoc, Category.comp_id]
    · apply hcP.hom_ext
      intro ⟨p⟩
      dsimp [invJ]
      have hfac := hcP.fac invCoc ⟨p⟩
      dsimp [invCoc] at hfac
      rw [reassoc_of% hfac, ← L.map_comp, hj_ι p, L.map_comp, IsIso.inv_hom_id_assoc,
        Category.comp_id]
  -- Form the kernel pairs `K' = pullback e' e'` and `K = pullback e e`, with `k : K' ⟶ K`.
  let K' := pullback e' e'
  let K := pullback e e
  let k : K' ⟶ K :=
    pullback.lift (pullback.fst e' e' ≫ j) (pullback.snd e' e' ≫ j) (by
      simp only [Category.assoc, hsq]
      rw [pullback.condition_assoc])
  have hk_pb : IsPullback (pullback.fst e' e') k j (pullback.fst e e) := by
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (by simp)
      (fun s =>
        let b₂ : s.pt ⟶ P := s.snd ≫ pullback.snd e e
        have hb₂ : b₂ ≫ e = (s.fst ≫ e') ≫ inc := by
          dsimp [b₂]
          rw [Category.assoc, ← pullback.condition, ← Category.assoc, ← s.condition,
            Category.assoc, hsq, Category.assoc]
        let a₂ : s.pt ⟶ P' := hpb_j.lift b₂ (s.fst ≫ e') hb₂
        pullback.lift s.fst a₂ (hpb_j.lift_snd b₂ (s.fst ≫ e') hb₂).symm)
      (fun s => by simp)
      (fun s => by
        apply pullback.hom_ext
        · simp [s.condition]
        · simp [hpb_j.lift_fst])
      (fun s m hm₁ hm₂ => by
        apply pullback.hom_ext
        · simpa using hm₁
        · rw [pullback.lift_snd]
          rw [← cancel_mono j, hpb_j.lift_fst]
          have := congrArg (· ≫ pullback.snd e e) hm₂
          simpa [k] using this))
  have hLk : IsIso (L.map k) := (hk_pb.map L).isIso_snd_of_isIso
  -- Both `L.map e'` and `L.map e` are coequalizers of their mapped kernel pairs.
  have hw' : L.map (pullback.fst e' e') ≫ L.map e' = L.map (pullback.snd e' e') ≫ L.map e' := by
    rw [← L.map_comp, ← L.map_comp, pullback.condition]
  have hw : L.map (pullback.fst e e) ≫ L.map e = L.map (pullback.snd e e) ≫ L.map e := by
    rw [← L.map_comp, ← L.map_comp, pullback.condition]
  let hc' : IsColimit (Cofork.ofπ (L.map e') hw') :=
    (isColimitMapCoconeCoforkEquiv L (pullback.condition (f := e') (g := e'))).1
      (isColimitOfPreserves L (isColimitCoforkOfPointwiseSurjective e' he'_surj))
  let hc : IsColimit (Cofork.ofπ (L.map e) hw) :=
    (isColimitMapCoconeCoforkEquiv L (pullback.condition (f := e) (g := e))).1
      (isColimitOfPreserves L (isColimitCoforkOfPointwiseSurjective e he_surj))
  -- Construct the inverse to `L.map inc` from the universal property of `hc`.
  have hcond : L.map (pullback.fst e e) ≫ inv (L.map j) ≫ L.map e' =
      L.map (pullback.snd e e) ≫ inv (L.map j) ≫ L.map e' := by
    rw [← cancel_epi (L.map k)]
    have h1 : L.map k ≫ L.map (pullback.fst e e) = L.map (pullback.fst e' e') ≫ L.map j := by
      rw [← L.map_comp, ← L.map_comp]; simp [k]
    have h2 : L.map k ≫ L.map (pullback.snd e e) = L.map (pullback.snd e' e') ≫ L.map j := by
      rw [← L.map_comp, ← L.map_comp]; simp [k]
    rw [reassoc_of% h1, reassoc_of% h2]
    simp only [IsIso.hom_inv_id_assoc]
    exact hw'
  let invInc : L.obj S.functor ⟶ L.obj (S ⊓ R').functor :=
    Cofork.IsColimit.desc hc (inv (L.map j) ≫ L.map e') hcond
  refine ⟨invInc, ?_, ?_⟩
  · apply Cofork.IsColimit.hom_ext hc'
    change L.map e' ≫ L.map inc ≫ invInc = L.map e' ≫ 𝟙 _
    rw [← L.map_comp_assoc, ← hsq, L.map_comp, Category.assoc]
    have hpi : L.map e ≫ invInc = inv (L.map j) ≫ L.map e' :=
      Cofork.IsColimit.π_desc' hc (inv (L.map j) ≫ L.map e') hcond
    rw [hpi, IsIso.hom_inv_id_assoc, Category.comp_id]
  · apply Cofork.IsColimit.hom_ext hc
    change L.map e ≫ invInc ≫ L.map inc = L.map e ≫ 𝟙 _
    have hpi : L.map e ≫ invInc = inv (L.map j) ≫ L.map e' :=
      Cofork.IsColimit.π_desc' hc (inv (L.map j) ≫ L.map e') hcond
    rw [reassoc_of% hpi, ← L.map_comp, ← hsq, L.map_comp, IsIso.inv_hom_id_assoc, Category.comp_id]

/-- The Grothendieck topology on `C₀` whose covering sieves are those inverted by `L`. -/
private def localizationTopology (adj : L ⊣ R) [PreservesFiniteLimits L] :
    GrothendieckTopology C₀ where
  sieves X := { S : Sieve X | IsIso (L.map S.functorInclusion) }
  top_mem' X := by
    change IsIso (L.map (⊤ : Sieve X).functorInclusion)
    infer_instance
  pullback_stable' X Y S f hS := by
    change IsIso (L.map S.functorInclusion) at hS
    change IsIso (L.map (S.pullback f).functorInclusion)
    have : IsIso (L.map S.functorInclusion) := hS
    exact ((isPullback_sievePullback S f).map L).isIso_snd_of_isIso
  transitive' X S hS R' hR := by
    change IsIso (L.map S.functorInclusion) at hS
    change IsIso (L.map R'.functorInclusion)
    have : IsIso (L.map S.functorInclusion) := hS
    have hinf : IsIso (L.map (Sieve.natTransOfLe (inf_le_left : S ⊓ R' ≤ S))) :=
      isIso_map_inf_le_left adj S R' (fun Y f hf => hR hf)
    have hcomp₁ : (S ⊓ R').functorInclusion =
        Sieve.natTransOfLe (inf_le_left : S ⊓ R' ≤ S) ≫ S.functorInclusion := rfl
    have hT : IsIso (L.map (S ⊓ R').functorInclusion) := by
      rw [hcomp₁, L.map_comp]
      infer_instance
    have hcomp₂ : L.map (Sieve.natTransOfLe (inf_le_right : S ⊓ R' ≤ R')) ≫
        L.map R'.functorInclusion = L.map (S ⊓ R').functorInclusion := by
      rw [← L.map_comp]
      rfl
    have : IsSplitEpi (L.map R'.functorInclusion) :=
      ⟨⟨inv (L.map (S ⊓ R').functorInclusion) ≫
        L.map (Sieve.natTransOfLe (inf_le_right : S ⊓ R' ≤ R')), by
        rw [Category.assoc, hcomp₂, IsIso.inv_hom_id]⟩⟩
    have : Mono (L.map R'.functorInclusion) := inferInstance
    exact isIso_of_mono_of_isSplitEpi _

/-- Every object in the image of `R` is a sheaf for `localizationTopology adj`. -/
private lemma isSheaf_R_obj (adj : L ⊣ R) [PreservesFiniteLimits L] (Z : C) :
    Presheaf.IsSheaf (localizationTopology adj) (R.obj Z) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro X S hS
  have : IsIso (L.map S.functorInclusion) := hS
  rw [isSheafFor_iff_bijective_functorInclusion_comp]
  have h1 : (fun g : yoneda.obj X ⟶ R.obj Z => S.functorInclusion ≫ g) =
      (adj.homEquiv S.functor Z) ∘
        (fun h : L.obj (yoneda.obj X) ⟶ Z => L.map S.functorInclusion ≫ h) ∘
        (adj.homEquiv (yoneda.obj X) Z).symm := by
    funext g
    dsimp only [Function.comp_apply]
    rw [adj.homEquiv_naturality_left, Equiv.apply_symm_apply]
  rw [h1]
  refine (adj.homEquiv S.functor Z).bijective.comp ?_
  refine Function.Bijective.comp ?_ (adj.homEquiv (yoneda.obj X) Z).symm.bijective
  exact ⟨fun a b h => (cancel_epi (L.map S.functorInclusion)).1 h,
    fun b => ⟨inv (L.map S.functorInclusion) ≫ b, by simp⟩⟩

/-- Any morphism of presheaves inverted by `L` is locally injective for `localizationTopology`. -/
private lemma isLocallyInjective_of_isIso_L_map (adj : L ⊣ R) [PreservesFiniteLimits L]
    {P Q : C₀ᵒᵖ ⥤ Type w} (f : P ⟶ Q) (hf : IsIso (L.map f)) :
    Presheaf.IsLocallyInjective (localizationTopology adj) f where
  equalizerSieve_mem {X} x y hxy := by
    change IsIso (L.map (Presheaf.equalizerSieve x y).functorInclusion)
    let a : yoneda.obj X.unop ⟶ P := yonedaEquiv.symm x
    let b : yoneda.obj X.unop ⟶ P := yonedaEquiv.symm y
    have hab : a ≫ f = b ≫ f := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp]
      simpa [a, b] using hxy
    have hwa : (Presheaf.equalizerSieve x y).functorInclusion ≫ a =
        (Presheaf.equalizerSieve x y).functorInclusion ≫ b := by
      ext Y ⟨g, hg⟩
      change P.map g.op x = P.map g.op y
      exact hg
    have hEq : IsLimit (Fork.ofι (Presheaf.equalizerSieve x y).functorInclusion hwa) := by
      refine evaluationJointlyReflectsLimits _ fun Y => ?_
      refine (isLimitMapConeForkEquiv ((evaluation C₀ᵒᵖ (Type w)).obj Y) hwa).symm ?_
      refine Fork.IsLimit.mk _
        (fun s => TypeCat.ofHom fun t =>
          ⟨s.ι t, by
            have hst := congrArg (fun k : s.pt ⟶ P.obj Y => k t) s.condition
            change P.map (s.ι t).op x = P.map (s.ι t).op y
            rw [← yonedaEquiv_symm_app_apply, ← yonedaEquiv_symm_app_apply]
            exact hst⟩)
        (fun s => by ext t; rfl)
        (fun s m hm => by
          ext t
          apply Subtype.ext
          exact congrArg (fun k : s.pt ⟶ (yoneda.obj X.unop).obj Y => k t) hm)
    have hLEq : IsLimit (Fork.ofι (L.map (Presheaf.equalizerSieve x y).functorInclusion) (by
        rw [← L.map_comp, ← L.map_comp, hwa] :
          L.map (Presheaf.equalizerSieve x y).functorInclusion ≫ L.map a =
            L.map (Presheaf.equalizerSieve x y).functorInclusion ≫ L.map b)) :=
      (isLimitMapConeForkEquiv L hwa).1 (isLimitOfPreserves L hEq)
    have hLab : L.map a = L.map b := by
      rw [← cancel_mono (L.map f), ← L.map_comp, ← L.map_comp, hab]
    have hEqId : IsLimit (Fork.ofι (𝟙 (L.obj (yoneda.obj X.unop))) (by simp [hLab] :
        𝟙 _ ≫ L.map a = 𝟙 _ ≫ L.map b)) :=
      Fork.IsLimit.mk _ (fun s => s.ι) (fun _ => by simp) (fun _ _ hm => by simpa using hm)
    let iso := hLEq.conePointUniqueUpToIso hEqId
    have hiso : iso.hom = L.map (Presheaf.equalizerSieve x y).functorInclusion := by
      simpa [iso] using hLEq.conePointUniqueUpToIso_hom_comp hEqId WalkingParallelPair.zero
    rw [← hiso]
    infer_instance

/-- Any morphism of presheaves inverted by `L` is locally surjective for `localizationTopology`. -/
private lemma isLocallySurjective_of_isIso_L_map (adj : L ⊣ R) [PreservesFiniteLimits L]
    {P Q : C₀ᵒᵖ ⥤ Type w} (f : P ⟶ Q) (hf : IsIso (L.map f)) :
    Presheaf.IsLocallySurjective (localizationTopology adj) f where
  imageSieve_mem {U} s := by
    have : L.IsLeftAdjoint := ⟨R, ⟨adj⟩⟩
    change IsIso (L.map (Presheaf.imageSieve f s).functorInclusion)
    let b : yoneda.obj U ⟶ Q := yonedaEquiv.symm s
    let E := pullback f b
    let p : E ⟶ yoneda.obj U := pullback.snd f b
    have hLp : IsIso (L.map p) :=
      ((IsPullback.of_hasPullback f b).map L).isIso_snd_of_isIso
    let S := Presheaf.imageSieve f s
    let q : E ⟶ S.functor :=
      { app := fun Y => TypeCat.ofHom fun x =>
          ⟨p.app Y x, ⟨(pullback.fst f b).app Y x, by
            have hcond := congrArg (fun η => η.app Y x) (pullback.condition (f := f) (g := b))
            simpa [p, b, yonedaEquiv_symm_app] using hcond⟩⟩
        naturality := fun Y Z g => by
          ext x
          apply Subtype.ext
          exact congrArg (fun k => k x) (p.naturality g) }
    have hfac : q ≫ S.functorInclusion = p := by
      ext Y x
      rfl
    have hq_surj : ∀ Y : C₀ᵒᵖ, Function.Surjective (q.app Y) := by
      intro Y ⟨g, t, ht⟩
      have hpbY : IsPullback ((pullback.fst f b).app Y) (p.app Y) (f.app Y) (b.app Y) :=
        (IsPullback.of_hasPullback f b).map ((evaluation C₀ᵒᵖ (Type w)).obj Y)
      obtain ⟨x, hx₁, hx₂⟩ := ((Types.isPullback_iff _ _ _ _).1 hpbY).2.2 t g (by
        simpa [b, yonedaEquiv_symm_app] using ht)
      refine ⟨x, Subtype.ext hx₂⟩
    have hq_epi : Epi q := by
      have (Y : C₀ᵒᵖ) : Epi (q.app Y) := (epi_iff_surjective _).2 (hq_surj Y)
      exact NatTrans.epi_of_epi_app q
    have hLfac : L.map q ≫ L.map S.functorInclusion = L.map p := by
      rw [← L.map_comp, hfac]
    have : IsSplitEpi (L.map S.functorInclusion) :=
      ⟨⟨inv (L.map p) ≫ L.map q, by rw [Category.assoc, hLfac, IsIso.inv_hom_id]⟩⟩
    have : Mono (L.map S.functorInclusion) := inferInstance
    exact isIso_of_mono_of_isSplitEpi _

/-- The right adjoint `R` factors through `Sheaf (localizationTopology adj) (Type w)` as an
equivalence of categories. -/
private noncomputable def localizationEquivalenceSheaf (adj : L ⊣ R)
    [R.Full] [R.Faithful] [PreservesFiniteLimits L] :
    C ≌ Sheaf (localizationTopology adj) (Type w) := by
  let J := localizationTopology adj
  let R' : C ⥤ Sheaf J (Type w) :=
    ObjectProperty.lift _ R (fun Z => isSheaf_R_obj adj Z)
  let L' : Sheaf J (Type w) ⥤ C := sheafToPresheaf J (Type w) ⋙ L
  have : IsIso adj.counit := adj.counit_isIso_of_R_fully_faithful
  have hη_iso (F : Sheaf J (Type w)) :
      IsIso (ObjectProperty.homMk (adj.unit.app F.obj) : F ⟶ R'.obj (L'.obj F)) := by
    have : IsIso (adj.counit.app (L.obj F.obj)) := inferInstance
    have hLη : IsIso (L.map (adj.unit.app F.obj)) := by
      have htri := adj.left_triangle_components F.obj
      have : IsIso (L.map (adj.unit.app F.obj) ≫ adj.counit.app (L.obj F.obj)) := by
        rw [htri]
        exact ⟨𝟙 _, by simp, by simp⟩
      exact IsIso.of_isIso_comp_right (L.map (adj.unit.app F.obj)) (adj.counit.app (L.obj F.obj))
    let η : F ⟶ R'.obj (L'.obj F) := ObjectProperty.homMk (adj.unit.app F.obj)
    have hli : Presheaf.IsLocallyInjective J ((sheafToPresheaf J (Type w)).map η) :=
      isLocallyInjective_of_isIso_L_map adj (adj.unit.app F.obj) hLη
    have hls : Presheaf.IsLocallySurjective J ((sheafToPresheaf J (Type w)).map η) :=
      isLocallySurjective_of_isIso_L_map adj (adj.unit.app F.obj) hLη
    have : Sheaf.IsLocallyInjective η :=
      (Sheaf.isLocallyInjective_sheafToPresheaf_map_iff η).2 hli
    have : Sheaf.IsLocallySurjective η :=
      (Sheaf.isLocallySurjective_sheafToPresheaf_map_iff η).2 hls
    exact (Sheaf.isLocallyBijective_iff_isIso η).1 ⟨inferInstance, inferInstance⟩
  exact CategoryTheory.Equivalence.mk R' L'
    (asIso adj.counit).symm
    (NatIso.ofComponents
      (fun F =>
        have := hη_iso F
        asIso (ObjectProperty.homMk (adj.unit.app F.obj) : F ⟶ R'.obj (L'.obj F)))
      fun {F G} φ => by
        ext1
        exact adj.unit.naturality φ.hom).symm

end LeftExactLocalizationToSheaf

/-- **(B) ⇒ (A)** of HTT Proposition 6.1.0.1: every left exact localization of the category
of presheaves of `w`-small sets on a `w`-small category is equivalent to the category of
sheaves of `w`-small sets on a Grothendieck topology on that small category. -/
theorem isEquivSheafCategory_of_isLeftExactPresheafLocalization {C : Type u} [Category.{v} C]
    (h : IsLeftExactPresheafLocalization.{w} C) : IsEquivSheafCategory.{w} C := by
  obtain ⟨C₀, _, L, R, ⟨adj⟩, _, _, _⟩ := h
  exact ⟨C₀, inferInstance, localizationTopology adj, ⟨localizationEquivalenceSheaf adj⟩⟩

/-- **(A) ↔ (B)** of HTT Proposition 6.1.0.1. -/
theorem isEquivSheafCategory_iff_isLeftExactPresheafLocalization {C : Type u} [Category.{v} C] :
    IsEquivSheafCategory.{w} C ↔ IsLeftExactPresheafLocalization.{w} C :=
  ⟨isLeftExactPresheafLocalization_of_isEquivSheafCategory,
   isEquivSheafCategory_of_isLeftExactPresheafLocalization⟩

/-! ### Part 3: (A) ⇒ (C) — Giraud's axioms hold in every Grothendieck topos -/

section SheafToposGiraud

variable {C₀ : Type w} [SmallCategory C₀] (J : GrothendieckTopology C₀)

/-- Every category of sheaves of `w`-small sets on a `w`-small site is locally `w`-presentable. -/
theorem isLocallyPresentable_sheaf : IsLocallyPresentable.{w} (Sheaf J (Type w)) := by
  let W : MorphismProperty (C₀ᵒᵖ ⥤ Type w) := fun P Q f =>
    ∃ (X : C₀) (S : Sieve X) (_ : S ∈ J X),
      Arrow.mk f = Arrow.mk S.functorInclusion
  have hW_small : MorphismProperty.IsSmall.{w} W := by
    let idx := Σ (X : C₀), { S : Sieve X // S ∈ J X }
    let g : idx → W.toSet := fun p =>
      ⟨Arrow.mk p.2.1.functorInclusion, p.1, p.2.1, p.2.2, rfl⟩
    have hg : Function.Surjective g := by
      rintro ⟨a, X, S, hS, ha⟩
      refine ⟨⟨X, S, hS⟩, Subtype.ext ha.symm⟩
    exact ⟨small_of_surjective hg⟩
  let P₀ : ObjectProperty (C₀ᵒᵖ ⥤ Type w) := fun F =>
    (∃ X : C₀, F = yoneda.obj X) ∨ ∃ (X : C₀) (S : Sieve X), S ∈ J X ∧ F = S.functor
  have hP₀_small : ObjectProperty.Small.{w} P₀ := by
    let idx := C₀ ⊕ (Σ X : C₀, { S : Sieve X // S ∈ J X })
    let g : idx → Subtype P₀ := fun
      | Sum.inl X => ⟨yoneda.obj X, Or.inl ⟨X, rfl⟩⟩
      | Sum.inr ⟨X, S, hS⟩ => ⟨S.functor, Or.inr ⟨X, S, hS, rfl⟩⟩
    have hg : Function.Surjective g := by
      rintro ⟨F, ⟨X, rfl⟩ | ⟨X, S, hS, rfl⟩⟩
      · exact ⟨Sum.inl X, rfl⟩
      · exact ⟨Sum.inr ⟨X, S, hS⟩, rfl⟩
    exact small_of_surjective hg
  obtain ⟨κ₁, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} (C₀ᵒᵖ ⥤ Type w)
  obtain ⟨κ₂, _, hκ₂⟩ := ObjectProperty.le_isCardinalPresentable.{w} P₀
  let κ := max κ₁ κ₂
  have : Fact κ.IsRegular := by
    rcases le_total κ₁ κ₂ with h | h
    · simpa [κ, max_eq_right h] using (inferInstance : Fact κ₂.IsRegular)
    · simpa [κ, max_eq_left h] using (inferInstance : Fact κ₁.IsRegular)
  have : IsCardinalLocallyPresentable (C₀ᵒᵖ ⥤ Type w) κ :=
    IsCardinalLocallyPresentable.of_le _ (le_max_left κ₁ κ₂)
  have hW_pres : ∀ ⦃P Q : C₀ᵒᵖ ⥤ Type w⦄ (f : P ⟶ Q), W f →
      IsCardinalPresentable P κ ∧ IsCardinalPresentable Q κ := by
    rintro P Q f ⟨X, S, hS, hEq⟩
    cases hEq
    exact ⟨isCardinalPresentable_monotone _ (le_max_right κ₁ κ₂) _ (hκ₂ _ (Or.inr ⟨X, S, hS, rfl⟩)),
      isCardinalPresentable_monotone _ (le_max_right κ₁ κ₂) _ (hκ₂ _ (Or.inl ⟨X, rfl⟩))⟩
  have : IsCardinalLocallyPresentable W.isLocal.FullSubcategory κ :=
    MorphismProperty.isLocallyPresentable_isLocal W κ hW_pres
  have : IsLocallyPresentable.{w} W.isLocal.FullSubcategory := ⟨κ, inferInstance, inferInstance⟩
  have hEqProp : W.isLocal = Presheaf.IsSheaf J := by
    ext F
    rw [isSheaf_iff_isSheaf_of_type]
    constructor
    · intro hF X S hS
      rw [isSheafFor_iff_bijective_functorInclusion_comp]
      exact hF S.functorInclusion ⟨X, S, hS, rfl⟩
    · rintro hF P Q f ⟨X, S, hS, hEq⟩
      cases hEq
      exact (isSheafFor_iff_bijective_functorInclusion_comp S F).1 (hF S hS)
  let eqv : W.isLocal.FullSubcategory ≌ Sheaf J (Type w) :=
    ObjectProperty.fullSubcategoryCongr hEqProp
  exact eqv.isLocallyPresentable

/-- Right adjoint `Π_f : Over T ⥤ Over S` to `Over.pullback f` in `Type w`. -/
private noncomputable def typeOverDependentProduct {S T : Type w} (f : T ⟶ S) :
    Over T ⥤ Over S where
  obj Y := Over.mk (TypeCat.ofHom
    (Sigma.fst : (Σ s : S, (t : { t : T // f t = s }) → { y : Y.left // Y.hom y = t.1 }) → S))
  map {Y₁ Y₂} g := Over.homMk (TypeCat.ofHom fun ⟨s, φ⟩ =>
    ⟨s, fun t => ⟨g.left (φ t).1, by
      have hw : Y₂.hom (g.left (φ t).1) = Y₁.hom (φ t).1 :=
        congrArg (fun k : Y₁.left ⟶ T => k (φ t).1) (Over.w g)
      exact hw.trans (φ t).2⟩⟩) (by ext ⟨s, φ⟩; rfl)
  map_id Y := by
    ext ⟨s, φ⟩
    rfl
  map_comp g h := by
    ext ⟨s, φ⟩
    rfl

/-- `Over.pullback f` in `Type w` is left adjoint to `typeOverDependentProduct f`, hence
preserves all colimits. -/
private noncomputable def typeOverPullbackAdj {S T : Type w} (f : T ⟶ S) :
    Over.pullback f ⊣ typeOverDependentProduct f :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := fun u =>
            Over.homMk (TypeCat.ofHom fun x =>
              ⟨X.hom x, fun t =>
                let z := (Types.pullbackIsoPullback X.hom f).inv ⟨⟨x, t.1⟩, t.2.symm⟩
                ⟨u.left z, by
                  have hw : Y.hom (u.left z) = (pullback.snd X.hom f) z :=
                    congrArg (fun k : pullback X.hom f ⟶ T => k z) (Over.w u)
                  have hsnd : (pullback.snd X.hom f) z = t.1 :=
                    congrArg (fun k => k ⟨⟨x, t.1⟩, t.2.symm⟩)
                      (Types.pullbackIsoPullback_inv_snd X.hom f)
                  exact hw.trans hsnd⟩⟩) (by ext x; rfl)
          invFun := fun v =>
            Over.homMk (TypeCat.ofHom fun z =>
              let x := (pullback.fst X.hom f) z
              let t := (pullback.snd X.hom f) z
              let ht : f t = X.hom x :=
                (congrArg (fun k => k z) (pullback.condition (f := X.hom) (g := f))).symm
              let hv : (v.left x).1 = X.hom x := congrArg (fun k => k x) (Over.w v)
              ((v.left x).2 ⟨t, ht.trans hv.symm⟩).1) (by
                ext z
                exact ((v.left ((pullback.fst X.hom f) z)).2 _).2)
          left_inv := fun u => by
            ext z
            dsimp
            have hinv : (Types.pullbackIsoPullback X.hom f).inv
                ⟨⟨(pullback.fst X.hom f) z, (pullback.snd X.hom f) z⟩,
                  congrArg (fun k => k z) (pullback.condition (f := X.hom) (g := f))⟩ = z := by
              change ((Types.pullbackIsoPullback X.hom f).hom ≫
                (Types.pullbackIsoPullback X.hom f).inv) z = z
              rw [Iso.hom_inv_id]
              rfl
            exact congrArg u.left hinv
          right_inv := fun v => by
            ext x
            dsimp
            have hv : (v.left x).1 = X.hom x := congrArg (fun k => k x) (Over.w v)
            rcases hpair : v.left x with ⟨s, φ⟩
            rw [hpair] at hv
            dsimp at hv
            subst hv
            refine Sigma.ext rfl (heq_of_eq ?_)
            funext ⟨t, ht⟩
            apply Subtype.ext
            have hfst : (pullback.fst X.hom f)
                ((Types.pullbackIsoPullback X.hom f).inv ⟨⟨x, t⟩, ht.symm⟩) = x :=
              congrArg (fun k => k ⟨⟨x, t⟩, ht.symm⟩) (Types.pullbackIsoPullback_inv_fst X.hom f)
            have hsnd : (pullback.snd X.hom f)
                ((Types.pullbackIsoPullback X.hom f).inv ⟨⟨x, t⟩, ht.symm⟩) = t :=
              congrArg (fun k => k ⟨⟨x, t⟩, ht.symm⟩) (Types.pullbackIsoPullback_inv_snd X.hom f)
            have hstep : ∀ (a : X.left) (_ : a = x) (b : T) (_ : b = t)
                (hpb : f b = (v.left a).1),
                ((v.left a).2 ⟨b, hpb⟩).1 = (φ ⟨t, ht⟩).1 := by
              intro a ha b hb hpb
              subst ha
              subst hb
              have hval : ∀ (p : Σ s' : S, (u : { u : T // f u = s' }) → { y : Y.left // Y.hom y = u.1 })
                  (_ : p = ⟨X.hom a, φ⟩) (hpb' : f b = p.1),
                  (p.2 ⟨b, hpb'⟩).1 = (φ ⟨b, ht⟩).1 := by
                rintro _ rfl hpb'
                rfl
              exact hval (v.left a) hpair hpb
            exact hstep _ hfst _ hsnd _ }
      homEquiv_naturality_left_symm := fun {X' X Y} g v => by
        ext z
        dsimp
        have hfst : (pullback.fst X.hom f) (((Over.pullback f).map g).left z) =
            g.left ((pullback.fst X'.hom f) z) :=
          congrArg (fun k : pullback X'.hom f ⟶ X.left => k z)
            (pullback.lift_fst (pullback.fst X'.hom f ≫ g.left) (pullback.snd X'.hom f) _)
        have hsnd : (pullback.snd X.hom f) (((Over.pullback f).map g).left z) =
            (pullback.snd X'.hom f) z :=
          congrArg (fun k : pullback X'.hom f ⟶ T => k z)
            (pullback.lift_snd (pullback.fst X'.hom f ≫ g.left) (pullback.snd X'.hom f) _)
        have hstep : ∀ (a : X.left) (_ : a = g.left ((pullback.fst X'.hom f) z))
            (b : T) (_ : b = (pullback.snd X'.hom f) z)
            (hpb₁ : f b = (v.left a).1)
            (hpb₂ : f ((pullback.snd X'.hom f) z) = (v.left (g.left ((pullback.fst X'.hom f) z))).1),
            ((v.left a).2 ⟨b, hpb₁⟩).1 =
              ((v.left (g.left ((pullback.fst X'.hom f) z))).2
                ⟨(pullback.snd X'.hom f) z, hpb₂⟩).1 := by
          intro a ha b hb hpb₁ hpb₂
          subst ha
          subst hb
          rfl
        exact (hstep _ hfst _ hsnd _ _).symm
      homEquiv_naturality_right := fun u h => by
        ext x
        rfl }

/-- Colimits in `Type w` are universal. -/
private lemma hasUniversalOrdinarySmallColimits_type : HasUniversalOrdinarySmallColimits.{w} (Type w) := by
  intro S T f
  refine ⟨inferInstance, ?_⟩
  exact (typeOverPullbackAdj f).leftAdjoint_preservesColimits

/-- Colimits in `C₀ᵒᵖ ⥤ Type w` are universal. -/
private lemma hasUniversalOrdinarySmallColimits_presheaf :
    HasUniversalOrdinarySmallColimits.{w} (C₀ᵒᵖ ⥤ Type w) := by
  intro S T f
  refine ⟨inferInstance, ⟨fun {K} _ => ⟨fun {D} => ⟨fun {c} hc => ⟨?_⟩⟩⟩⟩⟩
  refine isColimitOfReflects (Over.forget T) ?_
  refine evaluationJointlyReflectsColimits _ fun X => ?_
  let evX := (evaluation C₀ᵒᵖ (Type w)).obj X
  let D_X : K ⥤ Over (S.obj X) := D ⋙ Over.post evX
  let c_X : Cocone D_X := (Over.post evX).mapCocone c
  have hc_X : IsColimit c_X := by
    refine isColimitOfReflects (Over.forget (S.obj X)) ?_
    have hcF : IsColimit ((Over.forget S).mapCocone c) := isColimitOfPreserves (Over.forget S) hc
    exact (isColimitOfPreserves evX hcF).ofIsoColimit
      (Cocone.ext (Iso.refl _) (by intro k; dsimp [c_X]; simp))
  have : PreservesColimitsOfSize.{w, w} (Over.pullback (f.app X)) :=
    (hasUniversalOrdinarySmallColimits_type (f.app X)).2
  have hpb_X : IsColimit ((Over.pullback (f.app X)).mapCocone c_X) :=
    isColimitOfPreserves (Over.pullback (f.app X)) hc_X
  have hpb_F : IsColimit ((Over.forget (T.obj X)).mapCocone
      ((Over.pullback (f.app X)).mapCocone c_X)) :=
    isColimitOfPreserves (Over.forget (T.obj X)) hpb_X
  let isoObj (Y : Over S) :
      ((Over.pullback f).obj Y).left.obj X ≅ ((Over.pullback (f.app X)).obj ((Over.post evX).obj Y)).left :=
    ((IsPullback.of_hasPullback Y.hom f).map evX).isoPullback
  have hisoNat {Y₁ Y₂ : Over S} (u : Y₁ ⟶ Y₂) :
      evX.map ((Over.pullback f).map u).left ≫ (isoObj Y₂).hom =
        (isoObj Y₁).hom ≫ ((Over.pullback (f.app X)).map ((Over.post evX).map u)).left := by
    apply pullback.hom_ext
    · have hL : (isoObj Y₂).hom ≫ pullback.fst ((Over.post evX).obj Y₂).hom (f.app X) =
          evX.map (pullback.fst Y₂.hom f) :=
        IsPullback.isoPullback_hom_fst _
      have hR : (isoObj Y₁).hom ≫ pullback.fst ((Over.post evX).obj Y₁).hom (f.app X) =
          evX.map (pullback.fst Y₁.hom f) :=
        IsPullback.isoPullback_hom_fst _
      have h1 : ((Over.pullback f).map u).left ≫ pullback.fst Y₂.hom f =
          pullback.fst Y₁.hom f ≫ u.left := pullback.lift_fst _ _ _
      have h2 : ((Over.pullback (f.app X)).map ((Over.post evX).map u)).left ≫
          pullback.fst ((Over.post evX).obj Y₂).hom (f.app X) =
          pullback.fst ((Over.post evX).obj Y₁).hom (f.app X) ≫ evX.map u.left :=
        pullback.lift_fst _ _ _
      rw [Category.assoc, hL, Category.assoc, h2, ← evX.map_comp, h1, evX.map_comp, reassoc_of% hR]
    · have hL : (isoObj Y₂).hom ≫ pullback.snd ((Over.post evX).obj Y₂).hom (f.app X) =
          evX.map (pullback.snd Y₂.hom f) :=
        IsPullback.isoPullback_hom_snd _
      have hR : (isoObj Y₁).hom ≫ pullback.snd ((Over.post evX).obj Y₁).hom (f.app X) =
          evX.map (pullback.snd Y₁.hom f) :=
        IsPullback.isoPullback_hom_snd _
      have h1 : ((Over.pullback f).map u).left ≫ pullback.snd Y₂.hom f =
          pullback.snd Y₁.hom f := pullback.lift_snd _ _ _
      have h2 : ((Over.pullback (f.app X)).map ((Over.post evX).map u)).left ≫
          pullback.snd ((Over.post evX).obj Y₂).hom (f.app X) =
          pullback.snd ((Over.post evX).obj Y₁).hom (f.app X) :=
        pullback.lift_snd _ _ _
      rw [Category.assoc, hL, Category.assoc, h2, ← evX.map_comp, h1, hR]
  let α : (D ⋙ Over.pullback f ⋙ Over.forget T ⋙ evX) ≅
      (D_X ⋙ Over.pullback (f.app X) ⋙ Over.forget (T.obj X)) :=
    NatIso.ofComponents (fun k => isoObj (D.obj k)) fun {k₁ k₂} u => hisoNat (D.map u)
  let ePt : ((Over.pullback f).obj c.pt).left.obj X ≅
      ((Over.pullback (f.app X)).obj c_X.pt).left :=
    isoObj c.pt
  have hc_pre : IsColimit ((Cocone.precompose α.hom).obj
      ((Over.forget (T.obj X)).mapCocone ((Over.pullback (f.app X)).mapCocone c_X))) :=
    (IsColimit.precomposeHomEquiv α _).2 hpb_F
  refine hc_pre.ofIsoColimit (Cocone.ext ePt.symm fun k => ?_)
  dsimp [α, ePt, c_X, D_X]
  rw [Iso.comp_inv_eq]
  exact (hisoNat (c.ι.app k)).symm

/-- Colimits in `Sheaf J (Type w)` are universal. -/
theorem hasUniversalOrdinarySmallColimits_sheaf :
    HasUniversalOrdinarySmallColimits.{w} (Sheaf J (Type w)) := by
  intro S T f
  refine ⟨inferInstance, ⟨fun {K} _ => ⟨fun {D} => ⟨fun {c} hc => ⟨?_⟩⟩⟩⟩⟩
  let i := sheafToPresheaf J (Type w)
  let a := presheafToSheaf J (Type w)
  let adj := sheafificationAdjunction J (Type w)
  let D₀ : K ⥤ Over S.obj := D ⋙ Over.post i
  let c₀ : Cocone D₀ := colimit.cocone D₀
  have hc₀ : IsColimit c₀ := colimit.isColimit D₀
  have : PreservesColimitsOfSize.{w, w} (Over.pullback f.hom) :=
    (hasUniversalOrdinarySmallColimits_presheaf f.hom).2
  have hpb₀ : IsColimit ((Over.pullback f.hom).mapCocone c₀) :=
    isColimitOfPreserves (Over.pullback f.hom) hc₀
  have hpb_a : IsColimit ((Over.post a).mapCocone ((Over.pullback f.hom).mapCocone c₀)) :=
    isColimitOfPreserves (Over.post a) hpb₀
  let εS : a.obj S.obj ≅ S := asIso (adj.counit.app S)
  let εT : a.obj T.obj ≅ T := asIso (adj.counit.app T)
  have hc_a : IsColimit ((Over.map εS.hom).mapCocone ((Over.post a).mapCocone c₀)) :=
    isColimitOfPreserves (Over.map εS.hom) (isColimitOfPreserves (Over.post a) hc₀)
  let δS : (D₀ ⋙ Over.post a ⋙ Over.map εS.hom) ≅ D :=
    NatIso.ofComponents (fun k => Over.isoMk (asIso (adj.counit.app (D.obj k).left))
      (by simp [D₀, εS])) (fun {k₁ k₂} u => by
        ext1
        dsimp [D₀, εS]
        exact adj.counit.naturality (D.map u).left)
  let c' : Cocone D := (Cocone.precompose δS.inv).obj
    ((Over.map εS.hom).mapCocone ((Over.post a).mapCocone c₀))
  have hc' : IsColimit c' := (IsColimit.precomposeInvEquiv δS _).2 hc_a
  let eCoc : c' ≅ c := hc'.uniqueUpToIso hc
  let ePt : c'.pt ≅ c.pt := (Cocone.forget D).mapIso eCoc
  suffices h : IsColimit ((Over.pullback f).mapCocone c') from
    h.ofIsoColimit (Cocone.ext ((Over.pullback f).mapIso ePt) fun k => by
      change (Over.pullback f).map (c'.ι.app k) ≫ (Over.pullback f).map eCoc.hom.hom =
        (Over.pullback f).map (c.ι.app k)
      rw [← (Over.pullback f).map_comp]
      exact congrArg (Over.pullback f).map (eCoc.hom.w k))
  have hpb_T : IsColimit ((Over.map εT.hom).mapCocone
      ((Over.post a).mapCocone ((Over.pullback f.hom).mapCocone c₀))) :=
    isColimitOfPreserves (Over.map εT.hom) hpb_a
  have hpb (X : Over S.obj) :
      IsPullback (a.map (pullback.fst X.hom f.hom))
        (a.map (pullback.snd X.hom f.hom) ≫ εT.hom)
        (a.map X.hom ≫ εS.hom) f := by
    have h1 : IsPullback (a.map (pullback.fst X.hom f.hom))
        (a.map (pullback.snd X.hom f.hom)) (a.map X.hom) (a.map f.hom) :=
      (IsPullback.of_hasPullback X.hom f.hom).map a
    exact h1.of_iso (Iso.refl _) (Iso.refl _) εT εS
      (by simp) (by simp) (by simp) (by simpa [εS, εT] using adj.counit.naturality f)
  let pbNatIso :
      Over.pullback f.hom ⋙ Over.post a ⋙ Over.map εT.hom ≅
        Over.post a ⋙ Over.map εS.hom ⋙ Over.pullback f :=
    NatIso.ofComponents
      (fun X => Over.isoMk (hpb X).isoPullback (by simp))
      (fun {X Y} u => by
        ext1
        rw [Over.comp_left, Over.comp_left]
        apply pullback.hom_ext
        · have hL : (hpb Y).isoPullback.hom ≫ pullback.fst (a.map Y.hom ≫ εS.hom) f =
              a.map (pullback.fst Y.hom f.hom) := (hpb Y).isoPullback_hom_fst
          have hR : (hpb X).isoPullback.hom ≫ pullback.fst (a.map X.hom ≫ εS.hom) f =
              a.map (pullback.fst X.hom f.hom) := (hpb X).isoPullback_hom_fst
          have h1 : ((Over.pullback f.hom).map u).left ≫ pullback.fst Y.hom f.hom =
              pullback.fst X.hom f.hom ≫ u.left := pullback.lift_fst _ _ _
          have h2 : ((Over.pullback f).map ((Over.map εS.hom).map ((Over.post a).map u))).left ≫
              pullback.fst (a.map Y.hom ≫ εS.hom) f =
              pullback.fst (a.map X.hom ≫ εS.hom) f ≫ a.map u.left := pullback.lift_fst _ _ _
          change a.map ((Over.pullback f.hom).map u).left ≫ (hpb Y).isoPullback.hom ≫
              pullback.fst (a.map Y.hom ≫ εS.hom) f =
            (hpb X).isoPullback.hom ≫
              ((Over.pullback f).map ((Over.map εS.hom).map ((Over.post a).map u))).left ≫
              pullback.fst (a.map Y.hom ≫ εS.hom) f
          rw [hL, h2, ← a.map_comp, h1, a.map_comp, reassoc_of% hR]
        · have hL : (hpb Y).isoPullback.hom ≫ pullback.snd (a.map Y.hom ≫ εS.hom) f =
              a.map (pullback.snd Y.hom f.hom) ≫ εT.hom := (hpb Y).isoPullback_hom_snd
          have hR : (hpb X).isoPullback.hom ≫ pullback.snd (a.map X.hom ≫ εS.hom) f =
              a.map (pullback.snd X.hom f.hom) ≫ εT.hom := (hpb X).isoPullback_hom_snd
          have h1 : ((Over.pullback f.hom).map u).left ≫ pullback.snd Y.hom f.hom =
              pullback.snd X.hom f.hom := pullback.lift_snd _ _ _
          have h2 : ((Over.pullback f).map ((Over.map εS.hom).map ((Over.post a).map u))).left ≫
              pullback.snd (a.map Y.hom ≫ εS.hom) f =
              pullback.snd (a.map X.hom ≫ εS.hom) f := pullback.lift_snd _ _ _
          change a.map ((Over.pullback f.hom).map u).left ≫ (hpb Y).isoPullback.hom ≫
              pullback.snd (a.map Y.hom ≫ εS.hom) f =
            (hpb X).isoPullback.hom ≫
              ((Over.pullback f).map ((Over.map εS.hom).map ((Over.post a).map u))).left ≫
              pullback.snd (a.map Y.hom ≫ εS.hom) f
          rw [hL, h2, ← a.map_comp_assoc, h1, hR])
  have hpb_comp : IsColimit ((Over.post a ⋙ Over.map εS.hom ⋙ Over.pullback f).mapCocone c₀) :=
    (IsColimit.precomposeHomEquiv (Functor.isoWhiskerLeft D₀ pbNatIso) _).1
      (IsColimit.ofIsoColimit hpb_T (Cocone.ext (pbNatIso.app c₀.pt) (fun k => by
        exact pbNatIso.hom.naturality (c₀.ι.app k))))
  have hfin : IsColimit ((Cocone.precompose (Functor.whiskerRight δS.inv (Over.pullback f))).obj
      ((Over.post a ⋙ Over.map εS.hom ⋙ Over.pullback f).mapCocone c₀)) :=
    (IsColimit.precomposeInvEquiv (Functor.isoWhiskerRight δS (Over.pullback f)) _).2 hpb_comp
  exact hfin.ofIsoColimit (Cocone.ext (Iso.refl _) (fun k => by simp [c']))

/-- Coproducts in `Sheaf J (Type w)` are disjoint (HTT Proposition 6.1.0.1(C)(iii)). -/
theorem hasDisjointBinaryCoproducts_sheaf :
    HasDisjointBinaryCoproducts (Sheaf J (Type w)) := by
  intro I X Y Z hI f g inl inr hpo
  have : FinitaryExtensive (Sheaf J (Type w)) := inferInstance
  let hc : IsColimit (BinaryCofan.mk inl inr) :=
    BinaryCofan.isColimitMk
      (fun s => hpo.desc s.inl s.inr (hI.hom_ext _ _))
      (fun s => hpo.inl_desc s.inl s.inr _)
      (fun s => hpo.inr_desc s.inl s.inr _)
      (fun s m hm₁ hm₂ => hpo.hom_ext
        (hm₁.trans (hpo.inl_desc s.inl s.inr (hI.hom_ext _ _)).symm)
        (hm₂.trans (hpo.inr_desc s.inl s.inr (hI.hom_ext _ _)).symm))
  have hpb : IsPullback (initial.to X) (initial.to Y) inl inr := by
    let pairObj : WalkingPair → Sheaf J (Type w) := fun b =>
      match b with | .left => X | .right => Y
    have hdisj : CoproductDisjoint pairObj :=
      CoproductsOfShapeDisjoint.coproductDisjoint pairObj
    let cf : Cofan pairObj := Cofan.mk Z (fun b : WalkingPair =>
      match b with | .left => inl | .right => inr)
    have hc' : IsColimit cf :=
      Cofan.IsColimit.mk cf
        (fun s => hpo.desc (s.inj .left) (s.inj .right) (hI.hom_ext _ _))
        (fun s b => by cases b <;> [exact hpo.inl_desc _ _ _; exact hpo.inr_desc _ _ _])
        (fun s m hm => hpo.hom_ext
          ((hm .left).trans (hpo.inl_desc _ _ _).symm)
          ((hm .right).trans (hpo.inr_desc _ _ _).symm))
    let pbCone : PullbackCone (cf.inj .left) (cf.inj .right) :=
      PullbackCone.mk (pullback.fst inl inr) (pullback.snd inl inr) pullback.condition
    have hpbCone : IsLimit pbCone := pullbackIsPullback inl inr
    obtain ⟨hInit⟩ := hdisj.nonempty_isInitial_of_ne hc'
      (i := WalkingPair.left) (j := WalkingPair.right) (by decide) pbCone hpbCone
    let e : initial (C := Sheaf J (Type w)) ≅ pullback inl inr :=
      initialIsInitial.uniqueUpToIso hInit
    exact (IsPullback.of_hasPullback inl inr).of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (hInit.hom_ext _ _) (hInit.hom_ext _ _) (by simp) (by simp)
  exact hpb.of_iso (initialIsInitial.uniqueUpToIso hI) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (initialIsInitial.hom_ext _ _) (initialIsInitial.hom_ext _ _) (by simp) (by simp)

/-- Equivalence relations in `Sheaf J (Type w)` are effective (HTT Proposition 6.1.0.1(C)(iv)). -/
theorem hasEffectiveEquivalenceRelations_sheaf :
    HasEffectiveEquivalenceRelations (Sheaf J (Type w)) := by
  intro R X q₁ q₂ hrel
  have hrel_pt (U : C₀ᵒᵖ) :
      Equivalence (TypeCat.Rel.ofPair (q₁.hom.app U) (q₂.hom.app U)) := by
    let a := presheafToSheaf J (Type w)
    let adj := sheafificationAdjunction J (Type w)
    let T : Sheaf J (Type w) := a.obj (yoneda.obj U.unop)
    let eHom (F : Sheaf J (Type w)) : (T ⟶ F) ≃ F.obj.obj U :=
      (adj.homEquiv (yoneda.obj U.unop) F).trans yonedaEquiv
    have hcomp (F G : Sheaf J (Type w)) (φ : F ⟶ G) (m : T ⟶ F) :
        eHom G (m ≫ φ) = φ.hom.app U (eHom F m) := by
      dsimp [eHom]
      rw [adj.homEquiv_naturality_right]
      exact yonedaEquiv_comp _ _
    have hiff (x y : X.obj.obj U) :
        TypeCat.Rel.ofPair (q₁.hom.app U) (q₂.hom.app U) x y ↔
          ∃ s : T ⟶ R, s ≫ q₁ = (eHom X).symm x ∧ s ≫ q₂ = (eHom X).symm y := by
      constructor
      · rintro ⟨r, hr₁, hr₂⟩
        refine ⟨(eHom R).symm r, (eHom X).injective ?_, (eHom X).injective ?_⟩
        · rw [hcomp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hr₁
        · rw [hcomp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hr₂
      · rintro ⟨s, hs₁, hs₂⟩
        refine ⟨eHom R s, ?_, ?_⟩
        · rw [← hcomp, hs₁, Equiv.apply_symm_apply]
        · rw [← hcomp, hs₂, Equiv.apply_symm_apply]
    have hT := hrel.2 T
    refine ⟨fun x => (hiff x x).2 (hT.refl _),
      fun hxy => (hiff _ _).2 (hT.symm ((hiff _ _).1 hxy)),
      fun hxy hyz => (hiff _ _).2 (hT.trans ((hiff _ _).1 hxy) ((hiff _ _).1 hyz))⟩
  have hjm_pt (U : C₀ᵒᵖ) : JointlyMono₂ (q₁.hom.app U) (q₂.hom.app U) := by
    refine ⟨fun Y f g h₁ h₂ => ?_⟩
    ext y
    let a := presheafToSheaf J (Type w)
    let adj := sheafificationAdjunction J (Type w)
    let T : Sheaf J (Type w) := a.obj (yoneda.obj U.unop)
    let eHom (F : Sheaf J (Type w)) : (T ⟶ F) ≃ F.obj.obj U :=
      (adj.homEquiv (yoneda.obj U.unop) F).trans yonedaEquiv
    have hcomp (F G : Sheaf J (Type w)) (φ : F ⟶ G) (m : T ⟶ F) :
        eHom G (m ≫ φ) = φ.hom.app U (eHom F m) := by
      dsimp [eHom]; rw [adj.homEquiv_naturality_right]; exact yonedaEquiv_comp _ _
    have hm := hrel.1.right_cancellation ((eHom R).symm (f y)) ((eHom R).symm (g y))
      ((eHom X).injective (by
        rw [hcomp, hcomp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact congrArg (fun k => k y) h₁))
      ((eHom X).injective (by
        rw [hcomp, hcomp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact congrArg (fun k => k y) h₂))
    exact (eHom R).symm.injective hm
  let setoidU (U : C₀ᵒᵖ) : Setoid (X.obj.obj U) :=
    ⟨TypeCat.Rel.ofPair (q₁.hom.app U) (q₂.hom.app U), hrel_pt U⟩
  let Q₀ : C₀ᵒᵖ ⥤ Type w :=
    { obj := fun U => Quotient (setoidU U)
      map := fun {U V} g => TypeCat.ofHom <| Quotient.lift
        (fun x => Quotient.mk (setoidU V) (X.obj.map g x)) (by
          rintro x y ⟨r, rfl, rfl⟩
          apply Quotient.sound
          refine ⟨R.obj.map g r, ?_, ?_⟩
          · exact NatTrans.naturality_apply q₁.hom g r
          · exact NatTrans.naturality_apply q₂.hom g r)
      map_id := fun U => by
        ext z
        obtain ⟨x, rfl⟩ := Quotient.exists_rep z
        change Quotient.mk (setoidU U) (X.obj.map (𝟙 U) x) = Quotient.mk (setoidU U) x
        simp
      map_comp := fun g h => by
        ext z
        obtain ⟨x, rfl⟩ := Quotient.exists_rep z
        change Quotient.mk (setoidU _) (X.obj.map (g ≫ h) x) =
          Quotient.mk (setoidU _) (X.obj.map h (X.obj.map g x))
        simp }
  let π₀ : X.obj ⟶ Q₀ :=
    { app := fun U => TypeCat.ofHom (Quotient.mk (setoidU U))
      naturality := fun U V g => by ext x; rfl }
  have hw₀ : q₁.hom ≫ π₀ = q₂.hom ≫ π₀ := by
    ext U r
    exact Quotient.sound ⟨r, rfl, rfl⟩
  have hkp₀ : IsKernelPair π₀ q₁.hom q₂.hom := by
    refine IsPullback.of_forall_isPullback_app fun U => ?_
    rw [Types.isPullback_iff]
    refine ⟨congrArg (fun η => η.app U) hw₀, ?_, ?_⟩
    · rintro r₁ r₂ ⟨h₁, h₂⟩
      let f₁ : PUnit.{w + 1} ⟶ R.obj.obj U := TypeCat.ofHom fun _ => r₁
      let f₂ : PUnit.{w + 1} ⟶ R.obj.obj U := TypeCat.ofHom fun _ => r₂
      have hf := (hjm_pt U).right_cancellation f₁ f₂ (by ext; exact h₁) (by ext; exact h₂)
      exact congrArg (fun k => k PUnit.unit) hf
    · intro x y h
      exact Quotient.exact h
  have hcoeq₀ : IsColimit (Cofork.ofπ π₀ hw₀) := by
    refine evaluationJointlyReflectsColimits _ fun U => ?_
    refine (isColimitMapCoconeCoforkEquiv ((evaluation C₀ᵒᵖ (Type w)).obj U) hw₀).symm ?_
    refine Cofork.IsColimit.mk _
      (fun s => TypeCat.ofHom <| Quotient.lift s.π (by
        intro x y hrelxy
        obtain ⟨r, rfl, rfl⟩ := hrelxy
        exact congrArg (fun k => k r) s.condition))
      (fun s => by ext x; rfl)
      (fun s m hm => by
        ext z
        obtain ⟨x, rfl⟩ := Quotient.exists_rep z
        exact congrArg (fun k => k x) hm)
  let a := presheafToSheaf J (Type w)
  let adj := sheafificationAdjunction J (Type w)
  let εR : a.obj R.obj ≅ R := asIso (adj.counit.app R)
  let εX : a.obj X.obj ≅ X := asIso (adj.counit.app X)
  let π : X ⟶ a.obj Q₀ := εX.inv ≫ a.map π₀
  have h₁ : q₁ ≫ εX.inv = εR.inv ≫ a.map q₁.hom := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (adj.counit.naturality q₁).symm
  have h₂ : q₂ ≫ εX.inv = εR.inv ≫ a.map q₂.hom := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (adj.counit.naturality q₂).symm
  have hw : q₁ ≫ π = q₂ ≫ π := by
    show q₁ ≫ εX.inv ≫ a.map π₀ = q₂ ≫ εX.inv ≫ a.map π₀
    rw [reassoc_of% h₁, reassoc_of% h₂, ← a.map_comp, ← a.map_comp, hw₀]
  refine ⟨a.obj Q₀, π, hw, ?_, ⟨?_⟩⟩
  · have hkp_a : IsKernelPair (a.map π₀) (a.map q₁.hom) (a.map q₂.hom) := hkp₀.map a
    refine hkp_a.of_iso εR εX εX (Iso.refl _) ?_ ?_ ?_ ?_
    · exact adj.counit.naturality q₁
    · exact adj.counit.naturality q₂
    · simp [π]
    · simp [π]
  · have hwa : a.map q₁.hom ≫ a.map π₀ = a.map q₂.hom ≫ a.map π₀ := by
      rw [← a.map_comp, ← a.map_comp, hw₀]
    have hcoeq_a : IsColimit (Cofork.ofπ (a.map π₀) hwa) :=
      (isColimitMapCoconeCoforkEquiv a hw₀).1 (isColimitOfPreserves a hcoeq₀)
    have hcond_s (s : Cofork q₁ q₂) : a.map q₁.hom ≫ εX.hom ≫ s.π = a.map q₂.hom ≫ εX.hom ≫ s.π := by
      have hnat₁ : a.map q₁.hom ≫ εX.hom = εR.hom ≫ q₁ := adj.counit.naturality q₁
      have hnat₂ : a.map q₂.hom ≫ εX.hom = εR.hom ≫ q₂ := adj.counit.naturality q₂
      rw [reassoc_of% hnat₁, reassoc_of% hnat₂, s.condition]
    refine Cofork.IsColimit.mk _
      (fun s => Cofork.IsColimit.desc hcoeq_a (εX.hom ≫ s.π) (hcond_s s))
      (fun s => by
        rw [Cofork.π_ofπ]
        show εX.inv ≫ a.map π₀ ≫ _ = s.π
        have hdesc : a.map π₀ ≫ Cofork.IsColimit.desc hcoeq_a (εX.hom ≫ s.π) (hcond_s s) =
            εX.hom ≫ s.π :=
          Cofork.IsColimit.π_desc' hcoeq_a (εX.hom ≫ s.π) (hcond_s s)
        rw [hdesc, Iso.inv_hom_id_assoc])
      (fun s m hm => by
        apply Cofork.IsColimit.hom_ext hcoeq_a
        have hdesc : a.map π₀ ≫ Cofork.IsColimit.desc hcoeq_a (εX.hom ≫ s.π) (hcond_s s) =
            εX.hom ≫ s.π :=
          Cofork.IsColimit.π_desc' hcoeq_a (εX.hom ≫ s.π) (hcond_s s)
        rw [Cofork.π_ofπ] at hm ⊢
        rw [hdesc, ← Iso.inv_comp_eq]
        simpa [π, Category.assoc] using hm)

/-- Every Grothendieck sheaf topos `Sheaf J (Type w)` satisfies Giraud's axioms. -/
theorem satisfiesGiraudAxioms_sheaf : SatisfiesGiraudAxioms.{w} (Sheaf J (Type w)) where
  presentable := isLocallyPresentable_sheaf J
  universalColimits := hasUniversalOrdinarySmallColimits_sheaf J
  disjointCoproducts := hasDisjointBinaryCoproducts_sheaf J
  effectiveEquivalenceRelations := hasEffectiveEquivalenceRelations_sheaf J

end SheafToposGiraud

/-! ### Equivalence invariance of Giraud's axioms and (A) ⇒ (C) -/

section EquivalenceInvariance

variable {C : Type u} [Category.{v} C] {D : Type*} [Category* D]

/-- Universal small colimits are invariant under equivalence of categories. -/
theorem hasUniversalOrdinarySmallColimits_of_equivalence (e : C ≌ D)
    (hD : HasUniversalOrdinarySmallColimits.{w} D) : HasUniversalOrdinarySmallColimits.{w} C := by
  intro S T f
  obtain ⟨_, hpres⟩ := hD (e.functor.map f)
  have : HasPullbacksAlong f := fun {X} g => by
    have : HasLimit (cospan g f ⋙ e.functor) :=
      hasLimit_of_iso (cospanCompIso e.functor g f).symm
    exact hasLimit_of_created (cospan g f) e.functor
  refine ⟨inferInstance, ?_⟩
  let eqT : Over T ≌ Over (e.functor.obj T) := (Over.post e.functor).asEquivalence
  let natIso : Over.pullback f ⋙ Over.post e.functor ≅
      Over.post e.functor ⋙ Over.pullback (e.functor.map f) :=
    NatIso.ofComponents
      (fun X => Over.isoMk ((IsPullback.of_hasPullback X.hom f).map e.functor).isoPullback
        (by simp))
      (fun {X Y} u => by
        ext1
        rw [Over.comp_left, Over.comp_left]
        apply pullback.hom_ext
        · have hL : ((IsPullback.of_hasPullback Y.hom f).map e.functor).isoPullback.hom ≫
              pullback.fst (e.functor.map Y.hom) (e.functor.map f) =
              e.functor.map (pullback.fst Y.hom f) :=
            IsPullback.isoPullback_hom_fst _
          have hR : ((IsPullback.of_hasPullback X.hom f).map e.functor).isoPullback.hom ≫
              pullback.fst (e.functor.map X.hom) (e.functor.map f) =
              e.functor.map (pullback.fst X.hom f) :=
            IsPullback.isoPullback_hom_fst _
          have h1 : ((Over.pullback f).map u).left ≫ pullback.fst Y.hom f =
              pullback.fst X.hom f ≫ u.left := pullback.lift_fst _ _ _
          have h2 : ((Over.pullback (e.functor.map f)).map ((Over.post e.functor).map u)).left ≫
              pullback.fst (e.functor.map Y.hom) (e.functor.map f) =
              pullback.fst (e.functor.map X.hom) (e.functor.map f) ≫ e.functor.map u.left :=
            pullback.lift_fst _ _ _
          rw [Category.assoc, Category.assoc]
          change e.functor.map ((Over.pullback f).map u).left ≫
              ((IsPullback.of_hasPullback Y.hom f).map e.functor).isoPullback.hom ≫
                pullback.fst (e.functor.map Y.hom) (e.functor.map f) =
            ((IsPullback.of_hasPullback X.hom f).map e.functor).isoPullback.hom ≫
              ((Over.pullback (e.functor.map f)).map ((Over.post e.functor).map u)).left ≫
                pullback.fst (e.functor.map Y.hom) (e.functor.map f)
          rw [hL, h2, ← e.functor.map_comp, h1, e.functor.map_comp, reassoc_of% hR]
        · have hL : ((IsPullback.of_hasPullback Y.hom f).map e.functor).isoPullback.hom ≫
              pullback.snd (e.functor.map Y.hom) (e.functor.map f) =
              e.functor.map (pullback.snd Y.hom f) :=
            IsPullback.isoPullback_hom_snd _
          have hR : ((IsPullback.of_hasPullback X.hom f).map e.functor).isoPullback.hom ≫
              pullback.snd (e.functor.map X.hom) (e.functor.map f) =
              e.functor.map (pullback.snd X.hom f) :=
            IsPullback.isoPullback_hom_snd _
          have h1 : ((Over.pullback f).map u).left ≫ pullback.snd Y.hom f =
              pullback.snd X.hom f := pullback.lift_snd _ _ _
          have h2 : ((Over.pullback (e.functor.map f)).map ((Over.post e.functor).map u)).left ≫
              pullback.snd (e.functor.map Y.hom) (e.functor.map f) =
              pullback.snd (e.functor.map X.hom) (e.functor.map f) :=
            pullback.lift_snd _ _ _
          rw [Category.assoc, Category.assoc]
          change e.functor.map ((Over.pullback f).map u).left ≫
              ((IsPullback.of_hasPullback Y.hom f).map e.functor).isoPullback.hom ≫
                pullback.snd (e.functor.map Y.hom) (e.functor.map f) =
            ((IsPullback.of_hasPullback X.hom f).map e.functor).isoPullback.hom ≫
              ((Over.pullback (e.functor.map f)).map ((Over.post e.functor).map u)).left ≫
                pullback.snd (e.functor.map Y.hom) (e.functor.map f)
          rw [hL, h2, ← e.functor.map_comp, h1, hR])
  have h1 : PreservesColimitsOfSize.{w, w} (Over.pullback f ⋙ eqT.functor) :=
    ⟨fun {J} _ => preservesColimitsOfShape_of_natIso natIso.symm⟩
  have h2 : PreservesColimitsOfSize.{w, w}
      ((Over.pullback f ⋙ eqT.functor) ⋙ eqT.inverse) :=
    ⟨fun {J} _ => comp_preservesColimitsOfShape (Over.pullback f ⋙ eqT.functor) eqT.inverse⟩
  exact ⟨fun {J} _ => preservesColimitsOfShape_of_natIso
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ eqT.unitIso.symm ≪≫
      Functor.rightUnitor _)⟩

/-- Disjoint binary coproducts are invariant under equivalence of categories. -/
theorem hasDisjointBinaryCoproducts_of_equivalence (e : C ≌ D)
    (hD : HasDisjointBinaryCoproducts D) : HasDisjointBinaryCoproducts C := by
  intro I X Y Z hI f g inl inr hpo
  have hI' : IsInitial (e.functor.obj I) := hI.isInitialObj e.functor
  have hpbD : IsPullback (e.functor.map f) (e.functor.map g)
      (e.functor.map inl) (e.functor.map inr) :=
    hD hI' (hpo.map e.functor)
  exact IsPullback.of_map e.functor hpo.w hpbD

/-- Effective equivalence relations are invariant under equivalence of categories. -/
theorem hasEffectiveEquivalenceRelations_of_equivalence (e : C ≌ D)
    (hD : HasEffectiveEquivalenceRelations D) : HasEffectiveEquivalenceRelations C := by
  intro R X q₁ q₂ hrel
  have hrelD : IsHomEquivalenceRelation (e.functor.map q₁) (e.functor.map q₂) := by
    refine ⟨⟨fun Y a b h₁ h₂ => ?_⟩, fun T => ?_⟩
    · apply e.inverse.map_injective
      have hnat₁ : e.unitIso.inv.app R ≫ q₁ = e.inverse.map (e.functor.map q₁) ≫ e.unitIso.inv.app X :=
        (e.unitIso.inv.naturality q₁).symm
      have hnat₂ : e.unitIso.inv.app R ≫ q₂ = e.inverse.map (e.functor.map q₂) ≫ e.unitIso.inv.app X :=
        (e.unitIso.inv.naturality q₂).symm
      have h1 := hrel.1.right_cancellation (e.inverse.map a ≫ e.unitIso.inv.app R)
        (e.inverse.map b ≫ e.unitIso.inv.app R)
        (by
          rw [Category.assoc, Category.assoc, hnat₁, ← e.inverse.map_comp_assoc, h₁,
            e.inverse.map_comp_assoc])
        (by
          rw [Category.assoc, Category.assoc, hnat₂, ← e.inverse.map_comp_assoc, h₂,
            e.inverse.map_comp_assoc])
      exact (cancel_mono (e.unitIso.inv.app R)).1 h1
    · let eqv (Z : C) : (T ⟶ e.functor.obj Z) ≃ (e.inverse.obj T ⟶ Z) :=
        (e.symm.toAdjunction.homEquiv T Z).symm
      have hnat (Z₁ Z₂ : C) (φ : Z₁ ⟶ Z₂) (a : T ⟶ e.functor.obj Z₁) :
          eqv Z₂ (a ≫ e.functor.map φ) = eqv Z₁ a ≫ φ := by
        dsimp [eqv]
        exact e.symm.toAdjunction.homEquiv_naturality_right_symm a φ
      have hiff (a b : T ⟶ e.functor.obj X) :
          (∃ s : T ⟶ e.functor.obj R, s ≫ e.functor.map q₁ = a ∧ s ≫ e.functor.map q₂ = b) ↔
            ∃ s' : e.inverse.obj T ⟶ R, s' ≫ q₁ = eqv X a ∧ s' ≫ q₂ = eqv X b := by
        constructor
        · rintro ⟨s, rfl, rfl⟩
          exact ⟨eqv R s, (hnat R X q₁ s).symm, (hnat R X q₂ s).symm⟩
        · rintro ⟨s', h₁, h₂⟩
          refine ⟨(eqv R).symm s', (eqv X).injective ?_, (eqv X).injective ?_⟩
          · rw [hnat, Equiv.apply_symm_apply]; exact h₁
          · rw [hnat, Equiv.apply_symm_apply]; exact h₂
      have hT := hrel.2 (e.inverse.obj T)
      exact ⟨fun a => (hiff a a).2 (hT.refl _),
        fun hab => (hiff _ _).2 (hT.symm ((hiff _ _).1 hab)),
        fun hab hbc => (hiff _ _).2 (hT.trans ((hiff _ _).1 hab) ((hiff _ _).1 hbc))⟩
  obtain ⟨Q, π, w, hkp, ⟨hcoeq⟩⟩ := hD (e.functor.map q₁) (e.functor.map q₂) hrelD
  let π' : X ⟶ e.inverse.obj Q := e.unitIso.hom.app X ≫ e.inverse.map π
  have hnat₁ : q₁ ≫ e.unitIso.hom.app X = e.unitIso.hom.app R ≫ e.inverse.map (e.functor.map q₁) :=
    e.unitIso.hom.naturality q₁
  have hnat₂ : q₂ ≫ e.unitIso.hom.app X = e.unitIso.hom.app R ≫ e.inverse.map (e.functor.map q₂) :=
    e.unitIso.hom.naturality q₂
  have hw' : q₁ ≫ π' = q₂ ≫ π' := by
    show q₁ ≫ e.unitIso.hom.app X ≫ e.inverse.map π = q₂ ≫ e.unitIso.hom.app X ≫ e.inverse.map π
    rw [reassoc_of% hnat₁, reassoc_of% hnat₂, ← e.inverse.map_comp, ← e.inverse.map_comp, w]
  refine ⟨e.inverse.obj Q, π', hw', ?_, ⟨?_⟩⟩
  · have hkp' := hkp.map e.inverse
    exact hkp'.of_iso (e.unitIso.app R).symm (e.unitIso.app X).symm (e.unitIso.app X).symm
      (Iso.refl _)
      (by simp)
      (by simp)
      (by simp [π']) (by simp [π'])
  · have hwinv : e.inverse.map (e.functor.map q₁) ≫ e.inverse.map π =
        e.inverse.map (e.functor.map q₂) ≫ e.inverse.map π := by
      rw [← e.inverse.map_comp, ← e.inverse.map_comp, w]
    have hcoeq' : IsColimit (Cofork.ofπ (e.inverse.map π) hwinv) :=
      (isColimitMapCoconeCoforkEquiv e.inverse w).1 (isColimitOfPreserves e.inverse hcoeq)
    have hcond_s (s : Cofork q₁ q₂) :
        e.inverse.map (e.functor.map q₁) ≫ e.unitIso.inv.app X ≫ s.π =
          e.inverse.map (e.functor.map q₂) ≫ e.unitIso.inv.app X ≫ s.π := by
      have h1 : e.inverse.map (e.functor.map q₁) ≫ e.unitIso.inv.app X =
          e.unitIso.inv.app R ≫ q₁ := e.unitIso.inv.naturality q₁
      have h2 : e.inverse.map (e.functor.map q₂) ≫ e.unitIso.inv.app X =
          e.unitIso.inv.app R ≫ q₂ := e.unitIso.inv.naturality q₂
      rw [reassoc_of% h1, reassoc_of% h2, s.condition]
    refine Cofork.IsColimit.mk _
      (fun s => Cofork.IsColimit.desc hcoeq' (e.unitIso.inv.app X ≫ s.π) (hcond_s s))
      (fun s => by
        rw [Cofork.π_ofπ]
        dsimp only [π']
        rw [Category.assoc]
        have hdesc : e.inverse.map π ≫
            Cofork.IsColimit.desc hcoeq' (e.unitIso.inv.app X ≫ s.π) (hcond_s s) =
            e.unitIso.inv.app X ≫ s.π :=
          Cofork.IsColimit.π_desc' hcoeq' (e.unitIso.inv.app X ≫ s.π) (hcond_s s)
        rw [hdesc, Iso.hom_inv_id_app_assoc])
      (fun s m hm => by
        apply Cofork.IsColimit.hom_ext hcoeq'
        have hdesc : e.inverse.map π ≫
            Cofork.IsColimit.desc hcoeq' (e.unitIso.inv.app X ≫ s.π) (hcond_s s) =
            e.unitIso.inv.app X ≫ s.π :=
          Cofork.IsColimit.π_desc' hcoeq' (e.unitIso.inv.app X ≫ s.π) (hcond_s s)
        rw [Cofork.π_ofπ] at hm ⊢
        rw [hdesc, ← cancel_epi (e.unitIso.hom.app X), Iso.hom_inv_id_app_assoc]
        simpa [π', Category.assoc] using hm)

/-- Giraud's axioms are invariant under equivalence of categories. -/
theorem satisfiesGiraudAxioms_of_equivalence (e : C ≌ D)
    (hD : SatisfiesGiraudAxioms.{w} D) : SatisfiesGiraudAxioms.{w} C where
  presentable :=
    letI := hD.presentable
    e.symm.isLocallyPresentable
  universalColimits := hasUniversalOrdinarySmallColimits_of_equivalence e hD.universalColimits
  disjointCoproducts := hasDisjointBinaryCoproducts_of_equivalence e hD.disjointCoproducts
  effectiveEquivalenceRelations :=
    hasEffectiveEquivalenceRelations_of_equivalence e hD.effectiveEquivalenceRelations

end EquivalenceInvariance

/-- **(A) ⇒ (C)** of HTT Proposition 6.1.0.1: every category equivalent to a Grothendieck sheaf
topos satisfies Giraud's axioms. -/
theorem satisfiesGiraudAxioms_of_isEquivSheafCategory {C : Type u} [Category.{v} C]
    (h : IsEquivSheafCategory.{w} C) : SatisfiesGiraudAxioms.{w} C := by
  obtain ⟨C₀, _, J, ⟨e⟩⟩ := h
  exact satisfiesGiraudAxioms_of_equivalence e (satisfiesGiraudAxioms_sheaf J)

/-- Classical accessibility observation of HTT Remark 6.1.0.5: every left exact localization of
a category of presheaves of `w`-small sets on a `w`-small category is automatically locally
presentable (hence accessible). -/
theorem isLocallyPresentable_of_isLeftExactPresheafLocalization {C : Type u} [Category.{v} C]
    (h : IsLeftExactPresheafLocalization.{w} C) : IsLocallyPresentable.{w} C :=
  (satisfiesGiraudAxioms_of_isEquivSheafCategory
    (isEquivSheafCategory_of_isLeftExactPresheafLocalization h)).presentable

end HigherToposTheory
