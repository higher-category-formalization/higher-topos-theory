module

import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.HomotopyPullbackColimits
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter6.CatInfinityStrictLimits
import HigherToposTheory.Chapter6.LTopLimits
import HigherToposTheory.Chapter6.LTopProducts
import HigherToposTheory.Chapter6.LTopSubcategory
import HigherToposTheory.Chapter6.SmallLimitReduction

/-!
# Moving examples for `LTop` products, homotopy pullbacks, and limit assembly

This file exercises the main results of the `LTop` limit formalization on concrete, non-constant
examples and a non-example:

1. **Non-constant family of ∞-topoi (HTT Proposition 6.3.2.1):**
   Using the three distinct presheaf ∞-topoi `P₀ = P(Δ⁰)`, `P₁ = P(Δ¹)`, and `P₂ = P(Δ²)`, we form
   non-constant binary products `X = P₀ × P₁` and `B = P₀ × P₂`, witness that both are ∞-topoi via
   `isInfinityTopos_pi`, verify projection morphisms and universal detection via
   `isLTopMorphism_pi_proj` and `isLTopMorphism_into_pi_iff`, and exercise `admitsSmallProducts_LTop`
   and `preservesSmallProducts_LTop_ι`. The product `P₀ × P₁` with its two projections is a
   product cone in `LTop` (`exists_isLimitDiagram_LTop_productCone`).
2. **Non-constant moving Joyal homotopy pullback (HTT Lemmas 5.4.5.4, 5.4.5.5, and 6.3.2.2):**
   The projection `p : P₀ × P₁ ⟶ P₀` is both a categorical fibration and an `LTop`-morphism, and
   `q : P₀ × P₂ ⟶ P₀` is an `LTop`-morphism. Their strict pullback square over `P₀` is Joyal
   homotopy Cartesian, gives a pullback limit cone in `largeCatInfinity.{0}` via
   `isLimitDiagram_largeCatInfinityPullbackCone`, induces Joyal homotopy Cartesian squares of
   undercategories (`IsJoyalHomotopyCartesian.undercategory`), and has `LTop`-morphism
   projections detecting `LTop`-morphisms into the pullback (`isLTopMorphism_pullback_legs`,
   `isLTopMorphism_into_pullback_iff`).
3. **Non-example for `IsLTopMorphism`:**
   The inclusion `δ₁ : Δ[0] ⟶ Δ[1]` sending the terminal object of `Δ[0]` to the initial vertex `0`
   of `Δ[1]` fails to preserve the empty limit (`⊥_ SSet.{1}`), so it is not an `LTop`-morphism.
-/

open CategoryTheory Limits MonoidalClosed Opposite SSet HigherToposTheory
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

private theorem adjunction_of_iso {X Y : SSet.{1}} [Y.Quasicategory] (e : X ≅ Y) :
    IsQuasicategoryLeftAdjoint e.hom e.inv := by
  let : InnerFibration e.hom := (isCartesianFibration_of_isIso e.hom).innerFibration
  let : X.Quasicategory := SSet.quasicategory_of_innerFibration e.hom
  exact isQuasicategoryLeftAdjoint_section_trivial
    (trivialKanFibrations.of_isIso e.inv) e.hom e.hom_inv_id

private theorem leftExact_of_iso {X Y : SSet.{1}} [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) [IsIso f] : IsLeftExact f := by
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  exact (isKappaLeftExact_iff_op _ _).2
    (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (SSet.opFunctor.map f))

private theorem isInfinityTopos_printedPresheaves (C : SSet.{0}) [C.Quasicategory] :
    IsInfinityTopos.{0, 1} (printedPresheaves C) := by
  let P : SSet.{1} := printedPresheaves C
  let e : PresheafAmbient.presheaves.{0, 1} C ≅ P := uliftFunctorSelfIso.{1} P
  refine ⟨C, inferInstance, e.hom, e.inv, adjunction_of_iso e, ?_,
    leftExact_of_iso e.hom, Cardinal.aleph0, ?_⟩
  · exact ((SimplicialFunctor.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv)).1
  · rw [e.hom_inv_id]
    refine ⟨inferInstance, inferInstance, Cardinal.isRegular_aleph0, ?_, ?_⟩
    · intro K _ _ d
      obtain ⟨c, hc, hCol⟩ := exists_colimitDiagram_functorSpaces (d ≫ e.hom)
      change simplicialRightCone K ⟶ P at c
      change simplicialRightConeDiagram.app K ≫ c = d ≫ e.hom at hc
      refine ⟨c ≫ e.inv, ?_, (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv) c).2 hCol⟩
      rw [← Category.assoc, hc, Category.assoc, e.hom_inv_id, Category.comp_id]
    · intro K _ _ c hc
      exact (congrArg (IsColimitDiagram (K := K)) (Category.comp_id c)).mpr hc

/-- Three distinct small presheaf ∞-topoi `P(Δ⁰)`, `P(Δ¹)`, `P(Δ²)`. -/
private abbrev P0 : SSet.{1} := printedPresheaves (Δ[0] : SSet.{0})
private abbrev P1 : SSet.{1} := printedPresheaves (Δ[1] : SSet.{0})
private abbrev P2 : SSet.{1} := printedPresheaves (Δ[2] : SSet.{0})

private abbrev family01 (i : Fin 2) : SSet.{1} :=
  match i with
  | 0 => P0
  | 1 => P1

private abbrev family02 (i : Fin 2) : SSet.{1} :=
  match i with
  | 0 => P0
  | 1 => P2

private theorem family01_quasicategory (i : Fin 2) : (family01 i).Quasicategory := by
  fin_cases i <;> infer_instance

private theorem family02_quasicategory (i : Fin 2) : (family02 i).Quasicategory := by
  fin_cases i <;> infer_instance

private theorem family01_topos (i : Fin 2) : IsInfinityTopos.{0, 1} (family01 i) := by
  fin_cases i
  · exact isInfinityTopos_printedPresheaves (Δ[0] : SSet.{0})
  · exact isInfinityTopos_printedPresheaves (Δ[1] : SSet.{0})

private theorem family02_topos (i : Fin 2) : IsInfinityTopos.{0, 1} (family02 i) := by
  fin_cases i
  · exact isInfinityTopos_printedPresheaves (Δ[0] : SSet.{0})
  · exact isInfinityTopos_printedPresheaves (Δ[2] : SSet.{0})

private abbrev Prod01 : SSet.{1} := ∏ᶜ (fun j : ULift.{1} (Fin 2) ↦ family01 j.down)
private abbrev Prod02 : SSet.{1} := ∏ᶜ (fun j : ULift.{1} (Fin 2) ↦ family02 j.down)

private theorem pi_proj_zero_categoricalFibration {F : ULift.{1} (Fin 2) → SSet.{1}}
    (hF : ∀ j, (F j).Quasicategory) :
    SSet.categoricalFibrations (Pi.π F (ULift.up 0)) := by
  let : (∏ᶜ F).Quasicategory := quasicategory_pi_of_factors hF
  let : (F (ULift.up 0)).Quasicategory := hF (ULift.up 0)
  let : (F (ULift.up 1)).Quasicategory := hF (ULift.up 1)
  have hpb : IsPullback (Pi.π F (ULift.up 0)) (Pi.π F (ULift.up 1))
      (terminal.from (F (ULift.up 0))) (terminal.from (F (ULift.up 1))) := by
    apply IsPullback.mk' (terminal.hom_ext _ _)
    · intro U a b h₀ h₁
      apply Limits.Pi.hom_ext
      rintro ⟨j⟩
      fin_cases j
      · exact h₀
      · exact h₁
    · intro U a b _
      let g : ∀ j : ULift.{1} (Fin 2), U ⟶ F j := fun ⟨j⟩ ↦
        match j with
        | 0 => a
        | 1 => b
      refine ⟨Pi.lift g, by simp [g], by simp [g]⟩
  exact (categoricalFibrations_iff_quasicategoryIsofibrations _).2
    (quasicategoryIsofibrations.of_isPullback hpb.flip
      (SSet.quasicategoryIsofibrations_terminal_from (F (ULift.up 1))))

/-- **Moving Example 1 (HTT Proposition 6.3.2.1):**
The non-constant binary products `P(Δ⁰) × P(Δ¹)` and `P(Δ⁰) × P(Δ²)` are ∞-topoi, their
projections are `LTop`-morphisms, a functor into `P(Δ⁰) × P(Δ¹)` is an `LTop`-morphism iff both
coordinate projections are, and `LTop` admits and preserves small products. -/
example :
    IsInfinityTopos.{0, 1} Prod01 ∧
    IsInfinityTopos.{0, 1} Prod02 ∧
    IsLTopMorphism.{0} (Pi.π (fun j : ULift.{1} (Fin 2) ↦ family01 j.down) (ULift.up 0)) ∧
    IsLTopMorphism.{0} (Pi.π (fun j : ULift.{1} (Fin 2) ↦ family01 j.down) (ULift.up 1)) ∧
    (∀ (Z : SSet.{1}) (f : Z ⟶ Prod01),
      IsLTopMorphism.{0} f ↔
        ∀ j : ULift.{1} (Fin 2),
          IsLTopMorphism.{0} (f ≫ Pi.π (fun k : ULift.{1} (Fin 2) ↦ family01 k.down) j)) ∧
    AdmitsSmallProducts.{0} (LTop.{0} : SSet.{2}) ∧
    PreservesSmallProducts.{0} LTop.{0}.ι := by
  refine ⟨isInfinityTopos_pi (X := fun j : ULift.{1} (Fin 2) ↦ family01 j.down) (fun j ↦ family01_topos j.down),
    isInfinityTopos_pi (X := fun j : ULift.{1} (Fin 2) ↦ family02 j.down) (fun j ↦ family02_topos j.down),
    isLTopMorphism_pi_proj (fun j : ULift.{1} (Fin 2) ↦ family01 j.down) (ULift.up 0),
    isLTopMorphism_pi_proj (fun j : ULift.{1} (Fin 2) ↦ family01 j.down) (ULift.up 1),
    fun Z f ↦ isLTopMorphism_into_pi_iff (fun j : ULift.{1} (Fin 2) ↦ family01 j.down) f,
    admitsSmallProducts_LTop.{0},
    preservesSmallProducts_LTop_ι.{0}⟩

/-- **Moving Example 1′ (HTT Proposition 6.3.2.1, last sentence):**
The non-constant product `P(Δ⁰) × P(Δ¹)` together with its projections, as the strict product cone
in `largeCatInfinity.{0}`, factors through `LTop.{0}` and is a product diagram there. -/
example :
    let C : ULift.{1} (Fin 2) → SmallQuasicategory.{1} := fun j ↦
      ⟨family01 j.down, family01_quasicategory j.down⟩
    ∃ q : simplicialLeftCone (nerve (Discrete (ULift.{2} (ULift.{1} (Fin 2))))) ⟶ LTop.{0},
      q ≫ LTop.{0}.ι = largeCatInfinityProductCone C ∧ IsLimitDiagram q :=
  exists_isLimitDiagram_LTop_productCone _ (fun j ↦ family01_topos j.down)

/-- Reindex the same non-constant family by the prescribed small type, exercising the
transport of both its limit cone in `LTop` and its image in `largeCatInfinity`. -/
example :
    let X : ULift.{2} (Fin 2) → (LTop.{0} : SSet.{2}) _⦋0⦌ := fun i ↦
      ⟨catInfinity.vertexEquiv.symm ⟨family01 i.down, family01_quasicategory i.down⟩,
        (mem_LTop_vertex_iff _).2 (by rw [Equiv.apply_symm_apply]; exact family01_topos i.down)⟩
    ∃ q : simplicialLeftCone (nerve (Discrete (ULift.{2} (Fin 2)))) ⟶ LTop.{0},
      simplicialLeftConeDiagram.app _ ≫ q = discreteDiagram X ∧
        IsLimitDiagram q ∧ IsLimitDiagram (q ≫ LTop.{0}.ι) := by
  let : Small.{0} (ULift.{2} (Fin 2)) := small_of_injective ULift.down_injective
  exact exists_preserved_smallProduct_LTop _ _

/-- **Moving Example 2 (HTT Lemmas 5.4.5.4 & 5.4.5.5, Cat̂∞ pullbacks, and 6.3.2.2 detection):**
The pullback of the non-constant projections `P(Δ⁰) × P(Δ¹) ⟶ P(Δ⁰)` (a categorical fibration and
`LTop`-morphism) and `P(Δ⁰) × P(Δ²) ⟶ P(Δ⁰)` (an `LTop`-morphism) over `P(Δ⁰)` is a Joyal homotopy
Cartesian square whose projections are `LTop`-morphisms, detects `LTop`-morphisms into the pullback,
gives a pullback cone in `largeCatInfinity.{0}`, and satisfies the undercategory lemma 5.4.5.4. -/
example :
    let p : Prod01 ⟶ P0 := Pi.π (fun j : ULift.{1} (Fin 2) ↦ family01 j.down) (ULift.up 0)
    let q : Prod02 ⟶ P0 := Pi.π (fun j : ULift.{1} (Fin 2) ↦ family02 j.down) (ULift.up 0)
    ∃ (hp : SSet.categoricalFibrations p),
      let X : SmallQuasicategory.{1} :=
        ⟨Prod01, quasicategory_pi_of_factors (fun j ↦ family01_quasicategory j.down)⟩
      let B : SmallQuasicategory.{1} :=
        ⟨Prod02, quasicategory_pi_of_factors (fun j ↦ family02_quasicategory j.down)⟩
      let Y : SmallQuasicategory.{1} := ⟨P0, inferInstance⟩
      IsJoyalHomotopyCartesian (pullback.fst p q) (pullback.snd p q) p q ∧
      IsLimitDiagram (largeCatInfinityPullbackCone (X := X) (B := B) (Y := Y) p q hp) ∧
      IsLTopMorphism.{0} (pullback.fst p q) ∧
      IsLTopMorphism.{0} (pullback.snd p q) ∧
      (∀ (Z : SSet.{1}) [Z.Quasicategory] (f : Z ⟶ pullback p q),
        IsLTopMorphism.{0} f ↔
          IsLTopMorphism.{0} (f ≫ pullback.fst p q) ∧
            IsLTopMorphism.{0} (f ≫ pullback.snd p q)) ∧
      (∀ (K : SSet.{1}) (d : K ⟶ pullback p q),
        IsJoyalHomotopyCartesian
          (simplicialUndercategoryPostcompTo d (pullback.fst p q) rfl)
          (simplicialUndercategoryPostcompTo d (pullback.snd p q) rfl)
          (simplicialUndercategoryPostcompTo (d ≫ pullback.fst p q) p rfl)
          (simplicialUndercategoryPostcompTo (d ≫ pullback.snd p q) q
            (by rw [Category.assoc, Category.assoc, pullback.condition]))) := by
  intro p q
  have hQ01 : Prod01.Quasicategory :=
    quasicategory_pi_of_factors (fun j ↦ family01_quasicategory j.down)
  have hQ02 : Prod02.Quasicategory :=
    quasicategory_pi_of_factors (fun j ↦ family02_quasicategory j.down)
  have hp : SSet.categoricalFibrations p :=
    pi_proj_zero_categoricalFibration (fun j ↦ family01_quasicategory j.down)
  have hXTop : IsInfinityTopos.{0, 1} Prod01 := isInfinityTopos_pi (X := fun j : ULift.{1} (Fin 2) ↦ family01 j.down) (fun j ↦ family01_topos j.down)
  have hBTop : IsInfinityTopos.{0, 1} Prod02 := isInfinityTopos_pi (X := fun j : ULift.{1} (Fin 2) ↦ family02 j.down) (fun j ↦ family02_topos j.down)
  have hpL : IsLTopMorphism.{0} p :=
    isLTopMorphism_pi_proj (fun j : ULift.{1} (Fin 2) ↦ family01 j.down) (ULift.up 0)
  have hqL : IsLTopMorphism.{0} q :=
    isLTopMorphism_pi_proj (fun j : ULift.{1} (Fin 2) ↦ family02 j.down) (ULift.up 0)
  have hCart : IsJoyalHomotopyCartesian (pullback.fst p q) (pullback.snd p q) p q :=
    isJoyalHomotopyCartesian_pullback_of_categoricalFibration p q hp
  let : (pullback p q).Quasicategory := quasicategory_pullback_of_categoricalFibration p q hp
  have ⟨hFstL, hSndL⟩ := isLTopMorphism_pullback_legs p q hp hXTop hBTop hpL hqL
  refine ⟨hp, hCart,
    isLimitDiagram_largeCatInfinityPullbackCone
      (X := ⟨Prod01, hQ01⟩) (B := ⟨Prod02, hQ02⟩) (Y := ⟨P0, inferInstance⟩) p q hp,
    hFstL, hSndL,
    fun Z _ f ↦ isLTopMorphism_into_pullback_iff p q hp hXTop hBTop hpL hqL f,
    fun K d ↦ hCart.undercategory d⟩

private theorem isLimitDiagram_of_isTerminal {K X : SSet.{1}} (hX : IsTerminal X)
    (qBar : simplicialJoin (Δ[0] : SSet.{1}) K ⟶ X) :
    IsLimitDiagram qBar := by
  rw [IsLimitDiagram, isInfinityLimit_iff_trivialKanFibrations, trivialKanFibrations_iff]
  intro n
  refine ⟨fun {a b} sq ↦ ?_⟩
  let p := simplicialJoinInr (Δ[0] : SSet.{1}) K ≫ qBar
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨qBar, rfl⟩
  let u : simplicialJoin (Δ[n] : SSet.{1}) (Δ[0] : SSet.{1}) ⟶ simplicialOvercategory p :=
    (simplicialOvercategoryHomEquiv p (simplicialJoin (Δ[n] : SSet.{1}) (Δ[0] : SSet.{1}))).symm
      ⟨hX.from _, hX.hom_ext _ _⟩
  let ℓ : (Δ[n] : SSet.{1}) ⟶
      simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{1}) ⟶ simplicialOvercategory p) :=
    (simplicialOvercategoryHomEquiv (SSet.const c) (Δ[n] : SSet.{1})).symm
      ⟨u, by
        apply (simplicialOvercategoryHomEquiv p (Δ[0] : SSet.{1})).injective
        apply Subtype.ext
        exact hX.hom_ext _ _⟩
  refine CommSq.HasLift.mk' ⟨ℓ, ?_, ?_⟩
  · apply (simplicialOvercategoryHomEquiv (SSet.const c) _).injective
    apply Subtype.ext
    apply (simplicialOvercategoryHomEquiv p _).injective
    apply Subtype.ext
    exact hX.hom_ext _ _
  · apply (simplicialOvercategoryHomEquiv p (Δ[n] : SSet.{1})).injective
    apply Subtype.ext
    exact hX.hom_ext _ _

private def isInitial_boundary_zero :
    IsInitial ((boundary (0 : ℕ) : Subcomplex (Δ[0] : SSet.{1})) : SSet.{1}) := by
  have hbot : (boundary (0 : ℕ) : Subcomplex (Δ[0] : SSet.{1})) = ⊥ := by
    ext d x
    refine ⟨fun hx ↦ ?_, fun hx ↦ False.elim hx⟩
    exact hx (fun i ↦ ⟨0, by omega⟩)
  exact SSet.Subcomplex.isInitialBot.ofIso (SSet.Subcomplex.eqToIso hbot.symm)

/-- **Non-example for `IsLTopMorphism`:**
The inclusion `δ₁ : Δ[0] ⟶ Δ[1]` sending the terminal object of `Δ[0]` to the initial vertex `0`
of `Δ[1]` fails to preserve the empty limit (`⊥_ SSet.{1}`), so it is neither
finite-limit-preserving nor an `LTop`-morphism. -/
example :
    let f : (Δ[0] : SSet.{1}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
    ¬ PreservesFiniteLimits f ∧ ¬ IsLTopMorphism.{0} f := by
  intro f
  have hNotFin : ¬ PreservesFiniteLimits f := by
    intro hFin
    let K : SSet.{1} := ((⊥ : Subcomplex (Δ[0] : SSet.{1})) : SSet.{1})
    have : IsEmpty K.N := ⟨fun x ↦ x.simplex.2⟩
    let : K.Finite := ⟨inferInstance⟩
    let emptyCone : simplicialLeftCone K ⟶ (Δ[0] : SSet.{1}) :=
      stdSimplex.isTerminalObj₀.from _
    have hlim : IsLimitDiagram emptyCone :=
      isLimitDiagram_of_isTerminal stdSimplex.isTerminalObj₀ emptyCone
    have hpres : IsLimitDiagram (emptyCone ≫ f) := hFin K emptyCone hlim
    rw [IsLimitDiagram, isInfinityLimit_iff_trivialKanFibrations, trivialKanFibrations_iff] at hpres
    let p := simplicialLeftConeDiagram.app K ≫ (emptyCone ≫ f)
    let c := (simplicialOvercategoryVertexEquiv p).symm ⟨emptyCone ≫ f, rfl⟩
    let v1O : (Δ[0] : SSet.{1}) ⟶ simplicialOvercategory p :=
      (simplicialOvercategoryHomEquiv p (Δ[0] : SSet.{1})).symm
        ⟨stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm 1),
          SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
    let sq : CommSq (isInitial_boundary_zero.to _) (boundary (0 : ℕ)).ι
        (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{1}) ⟶
          simplicialOvercategory p)) v1O :=
      ⟨isInitial_boundary_zero.hom_ext _ _⟩
    have : HasLiftingProperty (boundary (0 : ℕ)).ι
        (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{1}) ⟶
          simplicialOvercategory p)) := hpres 0
    obtain ⟨⟨l⟩⟩ := HasLiftingProperty.sq_hasLift sq
    let edgeO : (Δ[1] : SSet.{1}) ⟶ simplicialOvercategory p :=
      (simplicialJoinStdIso 0 0).inv ≫
        (simplicialOvercategoryHomEquiv (SSet.const c) (Δ[0] : SSet.{1}) l.l).val
    let edge : (Δ[1] : SSet.{1}) ⟶ Δ[1] := edgeO ≫ simplicialOvercategoryProjection p
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ edge = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
      have h1O : stdSimplex.δ (1 : Fin 2) ≫ edgeO = v1O := by
        dsimp only [edgeO]
        rw [← Category.assoc]
        have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
            simplicialJoinInl (Δ[0] : SSet.{1}) (Δ[0] : SSet.{1}) := by
          rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
          apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl
        rw [hδ1, ← simplicialOvercategoryProjection_homEquiv, l.fac_right]
      dsimp only [edge]
      rw [← Category.assoc, h1O, simplicialOvercategoryProjection_homEquiv]
      dsimp only [v1O]
      rw [Equiv.apply_symm_apply]
      change simplicialJoinInl (Δ[0] : SSet.{1}) K ≫
          (stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm 1)) = _
      rw [← Category.assoc, SSet.comp_const]
    have h0 : stdSimplex.δ (0 : Fin 2) ≫ edge = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      have h0O : stdSimplex.δ (0 : Fin 2) ≫ edgeO = SSet.const c := by
        dsimp only [edgeO]
        rw [← Category.assoc]
        have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
            simplicialJoinInr (Δ[0] : SSet.{1}) (Δ[0] : SSet.{1}) := by
          rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
          apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl
        rw [hδ0, (simplicialOvercategoryHomEquiv (SSet.const c) (Δ[0] : SSet.{1}) l.l).property]
      dsimp only [edge]
      rw [← Category.assoc, h0O, simplicialOvercategoryProjection_homEquiv, ← SSet.yonedaEquiv_symm_zero,
        ← simplicialOvercategoryVertexEquiv_apply_val]
      dsimp only [c]
      rw [Equiv.apply_symm_apply]
      change (simplicialJoinInl (Δ[0] : SSet.{1}) K ≫ emptyCone) ≫ f = _
      have hLeft : simplicialJoinInl (Δ[0] : SSet.{1}) K ≫ emptyCone = 𝟙 (Δ[0] : SSet.{1}) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hLeft, Category.id_comp]
      apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl
    let d := stdSimplex.fullyFaithful.preimage edge
    have hd : stdSimplex.map d = edge := stdSimplex.fullyFaithful.map_preimage edge
    have hVal0 : d.toOrderHom 0 = 1 := by
      have hEq : stdSimplex.map (SimplexCategory.δ (1 : Fin 2) ≫ d) =
          stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) := by
        rw [Functor.map_comp, hd]
        change stdSimplex.δ (1 : Fin 2) ≫ edge = _
        rw [h1]
        apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl
      exact congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ ↦ φ.toOrderHom 0) (stdSimplex.fullyFaithful.map_injective hEq)
    have hVal1 : d.toOrderHom 1 = 0 := by
      have hEq : stdSimplex.map (SimplexCategory.δ (0 : Fin 2) ≫ d) =
          stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) := by
        rw [Functor.map_comp, hd]
        change stdSimplex.δ (0 : Fin 2) ≫ edge = _
        rw [h0]
        apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl
      exact congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ ↦ φ.toOrderHom 0) (stdSimplex.fullyFaithful.map_injective hEq)
    have hMon := d.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
    rw [hVal0, hVal1] at hMon
    exact absurd hMon (by decide)
  exact ⟨hNotFin, fun hL ↦ hNotFin hL.2⟩
