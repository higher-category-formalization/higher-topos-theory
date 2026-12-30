module

public import HigherToposTheory.Chapter5.LimitClosedSectionCategories
public import HigherToposTheory.Chapter5.AccessibleFunctorsDefinition
public import HigherToposTheory.Chapter5.InitialObjectsHomotopyPullbacks
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter5.AccessibleProducts
import HigherToposTheory.Chapter6.LiteralAccessibility
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import LeanFormalizations.Quasicategories.CocartesianBaseChange

/-!
# Accessible categories of sections

[HTT Corollary 5.4.7.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=474)
(April 2017, printed p. 456). Let `p : X ⟶ S` be a coCartesian fibration over a small
simplicial set `S` whose fibers `X_s` are accessible and whose associated functors
`X_s ⟶ X_{s'}` are accessible. Then `Map_S(S, X)` is accessible, and a functor from an
accessible ∞-category into `Map_S(S, X)` is accessible if and only if each of its
evaluations `C ⟶ X_s` is accessible.

The printed proof is the second example of HTT Remark 5.4.7.13: the accessible
∞-categories and accessible functors form a subcategory of `Ĉat∞` satisfying conditions
(a)–(c) of HTT Proposition 5.4.7.11, which then gives the corollary for `E = ∅`.

Accessibility is the literal predicate `AccessibleFunctorsDefinition.IsAccessible`
(HTT Definition 5.4.2.1), and accessible functors are
`AccessibleFunctorsDefinition.IsAccessibleFunctor` (HTT Definition 5.4.2.5).

## What is proved, and what is assumed

`accessibleCatSubcategory` presents the accessible ∞-categories and accessible functors as a
`LimitClosedCatSubcategory`, the Lean form of the subcategory in HTT Proposition 5.4.7.11.

Proved in this module:

* small products: HTT Lemma 5.4.7.2 with the literal predicates
  (`literalAccessibleProductsStatement`), from `AccessibleProducts.accessibleProducts_lemma`;
* repleteness: accessibility of ∞-categories and of functors is invariant under categorical
  equivalence and natural equivalence;
* condition (c): a functor `Z ⟶ Fun(Δ¹, Y)` between accessible ∞-categories is accessible if
  and only if both evaluations are. This comes from the pointwise criterion for colimits in
  functor ∞-categories (HTT Corollary 5.1.2.3, `isColimitDiagram_functorSimplicialSet_iff`).
* the field for pullbacks along categorical fibrations, derived from the printed
  Proposition 5.4.6.6: a strict pullback along a categorical fibration is Joyal homotopy
  Cartesian (`IsJoyalHomotopyCartesian.of_isPullback`).

The following inputs of the printed argument are `planned` rows on the Book base. They are
explicit hypotheses here, stated with the literal predicates:

* `LiteralAccessibleJoyalPullbackStatement`: HTT Proposition 5.4.6.6 (Joyal homotopy
  pullbacks), with the projection test of source erratum Hub #3053;
* `LiteralAccessibleTowerStatement`: the case of HTT Proposition 5.4.7.3 for limits of towers
  of categorical fibrations (strict models of sequential limits, HTT Theorem 4.2.4.1);
* `LiteralAccessibleArrowStatement`: the case `K = Δ¹` of HTT Proposition 5.4.4.3.

So `accessibleSectionsStatement_of_inputs` proves the printed coCartesian statement of
5.4.7.17 from these three inputs. The Cartesian variant needs the dual of 5.4.7.11
(HTT Remark 5.4.7.14), which is not formalized, and it is not covered here.

## Fibers

As in `LimitClosedSectionCategories`, the fiber `X_s` is the section space
`vertexSections p s = Map_S(Δ⁰, X)`, which is canonically isomorphic to the strict fiber
`X ×_S {s}`. The associated functor of an edge `e` is any functor associated to the
coCartesian fibration `Δ¹ ×_S X ⟶ Δ¹`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Evaluation at a vertex of `Δ¹` -/

/-- Evaluation `Fun(Δ¹, Y) ⟶ Y` at a vertex `v` is the evaluation at the vertex
`yonedaEquiv v`. -/
theorem arrowEvaluation_eq_evalAtVertex (v : (Δ[0] : SSet.{u}) ⟶ Δ[1])
    (Y : SSet.{u}) : arrowEvaluation v Y = evalAtVertex (yonedaEquiv v) Y := by
  rw [arrowEvaluation, pointCotensorNatIso_hom_app, evalAtVertex,
    PointwiseIsomorphisms.evaluation]
  have h₁ : (pre v).app Y ≫ CartesianMonoidalCategory.lift
      (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) =
      CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        (Δ[0] : SSet.{u}) ◁ (pre v).app Y := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [← Category.assoc, h₁, Category.assoc, id_tensor_pre_app_comp_ev, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [CartesianMonoidalCategory.lift_whiskerRight, CartesianMonoidalCategory.lift_fst]
    have hs : (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌) =
        SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    rw [hs, SSet.const_comp, ← SSet.yonedaEquiv_comp, Category.id_comp]
  · simp

/-! ### The inputs of the printed argument, stated with the literal predicates -/

/-- The printed statement of
[HTT Lemma 5.4.7.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=467)
(printed p. 449), with the literal predicates of HTT Definitions 5.4.2.1 and 5.4.2.5. The
product of a `u`-small family of accessible ∞-categories is accessible. A functor from an
accessible ∞-category into the product is accessible if and only if each of its components
is accessible. -/
def LiteralAccessibleProductsStatement : Prop :=
  ∀ {I : Type (u + 1)} [Small.{u} I] {D : I → SSet.{u + 1}} {c : Fan D}, IsLimit c →
    (∀ i, AccessibleFunctorsDefinition.IsAccessible.{u} (D i)) →
      AccessibleFunctorsDefinition.IsAccessible.{u} c.pt ∧
        ∀ {Z : SSet.{u + 1}}, AccessibleFunctorsDefinition.IsAccessible.{u} Z →
          ∀ f : Z ⟶ c.pt, AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} f ↔
            ∀ i, AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (f ≫ c.proj i)

/-- The printed statement of
[HTT Proposition 5.4.6.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=465)
(printed p. 447), with the functor tested against the pullback as corrected in source erratum
Hub #3053, and with the literal predicates of HTT Definitions 5.4.2.1 and 5.4.2.5. For a Joyal
homotopy Cartesian square with `X`, `B`, `Y` accessible and `p`, `q` accessible, the corner
`P` is accessible, and a functor from an accessible ∞-category into `P` is accessible exactly
when its composites with both projections are. -/
def LiteralAccessibleJoyalPullbackStatement : Prop :=
  ∀ {P X B Y : SSet.{u + 1}} [P.Quasicategory] [X.Quasicategory] [B.Quasicategory]
    [Y.Quasicategory] {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y},
    IsJoyalHomotopyCartesian a b p q →
    AccessibleFunctorsDefinition.IsAccessible.{u} X →
    AccessibleFunctorsDefinition.IsAccessible.{u} B →
    AccessibleFunctorsDefinition.IsAccessible.{u} Y →
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} p →
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} q →
    AccessibleFunctorsDefinition.IsAccessible.{u} P ∧
      ∀ {C : SSet.{u + 1}}, AccessibleFunctorsDefinition.IsAccessible.{u} C → ∀ f : C ⟶ P,
        (AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} f ↔
          AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (f ≫ a) ∧
            AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (f ≫ b))

/-- The case of
[HTT Proposition 5.4.7.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=467)
(printed p. 449) for sequential limits, in their strict model: the limit of a tower of
categorical fibrations between accessible ∞-categories, with accessible transition functors,
is accessible, and a functor from an accessible ∞-category into it is accessible if and only
if its composites with all projections are. The strict limit of such a tower is a homotopy
limit in the Joyal model structure, hence a limit in `Ĉat∞` (HTT Theorem 4.2.4.1), so this is
what Proposition 5.4.7.3 says about it. -/
def LiteralAccessibleTowerStatement : Prop :=
  ∀ {F : ℕᵒᵖ ⥤ SSet.{u + 1}} {c : Cone F}, IsLimit c →
    (∀ n, AccessibleFunctorsDefinition.IsAccessible.{u} (F.obj (op n))) →
    (∀ n, categoricalFibrations (F.map (homOfLE (Nat.le_succ n)).op)) →
    (∀ n, AccessibleFunctorsDefinition.IsAccessibleFunctor.{u}
      (F.map (homOfLE (Nat.le_succ n)).op)) →
      AccessibleFunctorsDefinition.IsAccessible.{u} c.pt ∧
        ∀ {Z : SSet.{u + 1}}, AccessibleFunctorsDefinition.IsAccessible.{u} Z →
          ∀ h : Z ⟶ c.pt, AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} h ↔
            ∀ n, AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (h ≫ c.π.app (op n))

/-- The case `K = Δ¹` of
[HTT Proposition 5.4.4.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=452)
(printed p. 434): if `X` is accessible, then so is `Fun(Δ¹, X)`. -/
def LiteralAccessibleArrowStatement : Prop :=
  ∀ {X : SSet.{u + 1}}, AccessibleFunctorsDefinition.IsAccessible.{u} X →
    AccessibleFunctorsDefinition.IsAccessible.{u} ((ihom (Δ[1] : SSet.{u + 1})).obj X)

/-! ### Elementary properties of the literal predicates -/

namespace AccessibleFunctorsDefinition

/-- An accessible ∞-category is a quasicategory. -/
theorem IsAccessible.quasicategory {C : SSet.{u + 1}} (hC : IsAccessible.{u} C) :
    C.Quasicategory :=
  hC.choose_spec.1

/-- The target of an accessible functor is a quasicategory. -/
theorem IsAccessibleFunctor.quasicategory_codomain {C D : SSet.{u + 1}} {F : C ⟶ D}
    (hF : IsAccessibleFunctor.{u} F) : D.Quasicategory :=
  hF.2.choose_spec.codomain

end AccessibleFunctorsDefinition

open AccessibleFunctorsDefinition in
/-- A vertex of `Δ¹` is one of its two cofaces. -/
private theorem stdSimplex_zero_hom_one_cases' (x : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :
    x = stdSimplex.δ 0 ∨ x = stdSimplex.δ 1 := by
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) (stdSimplex.obj₀Equiv (yonedaEquiv x)) with h | h
  · right
    apply yonedaEquiv.injective
    apply stdSimplex.obj₀Equiv.injective
    rw [h]
    rfl
  · left
    apply yonedaEquiv.injective
    apply stdSimplex.obj₀Equiv.injective
    rw [h]
    rfl

/-- **Pointwise colimits in `Fun(Δ¹, Y)`** (HTT Corollary 5.1.2.3). If `Y` admits small
`κ`-filtered colimits, a cone over a small `κ`-filtered diagram in `Fun(Δ¹, Y)` is a colimit
diagram if and only if both of its evaluations are. -/
theorem isColimitDiagram_arrow_iff {Y K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    {κ : Cardinal.{u}} (hY : HasSmallKappaFilteredColimits.{u + 1, u, u} Y κ)
    (hK : IsKappaFiltered K κ) (c : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Y) :
    IsColimitDiagram c ↔
      ∀ v : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1], IsColimitDiagram (c ≫ arrowEvaluation v Y) := by
  let := hY.quasicategory
  refine (isColimitDiagram_functorSimplicialSet_iff (S := Δ[1]) (D := Y) c
    (fun _ ↦ hY.exists_colimit hK _)).trans ?_
  constructor
  · intro h v
    rw [arrowEvaluation_eq_evalAtVertex]
    exact h _
  · intro h s
    have := h (yonedaEquiv.symm s)
    rwa [arrowEvaluation_eq_evalAtVertex, Equiv.apply_symm_apply] at this

open AccessibleFunctorsDefinition in
/-- **Condition (c) of HTT Proposition 5.4.7.11 for accessible functors** (HTT Remark
5.4.7.13). A functor `Z ⟶ Fun(Δ¹, Y)` between accessible ∞-categories is accessible if and only
if both of its evaluations `Z ⟶ Y` are accessible. -/
theorem isAccessibleFunctor_arrow_iff {Z Y : SSet.{u + 1}} (hZ : IsAccessible.{u} Z)
    (hY : IsAccessible.{u} Y) (f : Z ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Y) :
    IsAccessibleFunctor.{u} f ↔
      ∀ v : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1], IsAccessibleFunctor.{u} (f ≫ arrowEvaluation v Y) := by
  obtain ⟨κY, hκY⟩ := hY.exists_hasSmallKappaFilteredColimits
  let := hY.quasicategory
  constructor
  · rintro ⟨-, κ, hf⟩ v
    have hreg : (max κ κY).IsRegular := by
      rcases le_total κ κY with h | h
      · rw [max_eq_right h]; exact hκY.isRegular
      · rw [max_eq_left h]; exact hf.domain.isRegular
    have hf' := isSmallKappaContinuous_of_le hf hreg (le_max_left κ κY)
    refine ⟨hZ, max κ κY, hf'.domain, inferInstance, fun {K} _ hK c hc ↦ ?_⟩
    have h₁ := hf'.preserves_colimit hK c hc
    have h₂ := ((isColimitDiagram_arrow_iff (hκY.of_le hreg (le_max_right κ κY)) hK
      (c ≫ f)).1 h₁) v
    exact (congrArg (IsColimitDiagram (K := K)) (Category.assoc c f _)).mp h₂
  · intro h
    obtain ⟨-, κ₀, h₀⟩ := h (stdSimplex.δ 0)
    obtain ⟨-, κ₁, h₁⟩ := h (stdSimplex.δ 1)
    let τ := max (max κ₀ κ₁) κY
    have reg2 {a b : Cardinal.{u}} (ha : a.IsRegular) (hb : b.IsRegular) : (max a b).IsRegular := by
      rcases le_total a b with h | h
      · rw [max_eq_right h]; exact hb
      · rw [max_eq_left h]; exact ha
    have hτ : τ.IsRegular :=
      reg2 (reg2 h₀.domain.isRegular h₁.domain.isRegular) hκY.isRegular
    have h₀' := isSmallKappaContinuous_of_le h₀ hτ
      ((le_max_left κ₀ κ₁).trans (le_max_left _ κY))
    have h₁' := isSmallKappaContinuous_of_le h₁ hτ
      ((le_max_right κ₀ κ₁).trans (le_max_left _ κY))
    refine ⟨hZ, τ, h₀'.domain, inferInstance, fun {K} _ hK c hc ↦ ?_⟩
    refine (isColimitDiagram_arrow_iff (hκY.of_le hτ (le_max_right _ κY)) hK (c ≫ f)).2
      fun v ↦ (congrArg (IsColimitDiagram (K := K)) (Category.assoc c f _)).mpr ?_
    rcases stdSimplex_zero_hom_one_cases' v with rfl | rfl
    · exact h₀'.preserves_colimit hK c hc
    · exact h₁'.preserves_colimit hK c hc

/-! ### Small products -/

open AccessibleFunctorsDefinition in
/-- [HTT Lemma 5.4.7.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=467)
(printed p. 449), with the literal predicates of HTT Definitions 5.4.2.1 and 5.4.2.5: the
statement `LiteralAccessibleProductsStatement` holds. -/
theorem literalAccessibleProductsStatement : LiteralAccessibleProductsStatement.{u} := by
  intro I _ D c hc hD
  have hq : ∀ i, (D i).Quasicategory := fun i ↦ (hD i).quasicategory
  have hD' : ∀ i, IsAccessibleQuasicategory.{u, u + 1} (D i) := fun i ↦
    isIndAccessible_iff.1 (isAccessible_iff_isIndAccessible.1 (hD i))
  obtain ⟨hP, hdet⟩ := AccessibleProducts.accessibleProducts_lemma hD'
  let e : c.pt ≅ ∏ᶜ D := hc.conePointUniqueUpToIso (limit.isLimit _)
  have hPq : (∏ᶜ D).Quasicategory := hP.2.choose_spec.1.quasicategory
  have hPacc : IsAccessible.{u} (∏ᶜ D) :=
    isAccessible_iff_isIndAccessible.2 (isIndAccessible_iff.2 hP)
  have hcq : c.pt.Quasicategory := by
    refine (SSet.quasicategory_iff_categoricalFibrations_terminal_from c.pt).2 ?_
    rw [show terminal.from c.pt = e.hom ≫ terminal.from _ from Subsingleton.elim _ _]
    exact SSet.categoricalFibrations.comp_mem _ _ (SSet.categoricalFibrations.of_isIso _)
      ((SSet.quasicategory_iff_categoricalFibrations_terminal_from _).1 inferInstance)
  have hcacc : IsAccessible.{u} c.pt :=
    IsAccessible.of_categoricalEquivalences (SSet.categoricalEquivalences.of_isIso e.inv) hPacc
  have heh : IsAccessibleFunctor.{u} e.hom :=
    IsAccessibleFunctor.of_categoricalEquivalences (SSet.categoricalEquivalences.of_isIso _) hcacc
  have hei : IsAccessibleFunctor.{u} e.inv :=
    IsAccessibleFunctor.of_categoricalEquivalences (SSet.categoricalEquivalences.of_isIso _) hPacc
  refine ⟨hcacc, fun {Z} hZ f ↦ ?_⟩
  have hZq : Z.Quasicategory := hZ.quasicategory
  have hZ' : IsAccessibleQuasicategory.{u, u + 1} Z :=
    isIndAccessible_iff.1 (isAccessible_iff_isIndAccessible.1 hZ)
  have hproj : ∀ i, e.hom ≫ Pi.π D i = c.proj i := fun i ↦
    hc.conePointUniqueUpToIso_hom_comp (limit.isLimit _) ⟨i⟩
  have key : ∀ g : Z ⟶ ∏ᶜ D, IsAccessibleFunctor.{u} g ↔
      AccessibleProducts.IsAccessibleFunctor.{u, u + 1} g :=
    fun g ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hZ, h⟩⟩
  have key' : ∀ {W : SSet.{u + 1}} (g : Z ⟶ W), IsAccessibleFunctor.{u} g ↔
      AccessibleProducts.IsAccessibleFunctor.{u, u + 1} g :=
    fun g ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hZ, h⟩⟩
  constructor
  · intro hf i
    rw [← hproj i, ← Category.assoc, key']
    exact ((hdet hZ' (f ≫ e.hom)).1 ((key _).1 (hf.comp heh))) i
  · intro hf
    have : IsAccessibleFunctor.{u} (f ≫ e.hom) := (key _).2 ((hdet hZ' (f ≫ e.hom)).2 fun i ↦ by
      rw [Category.assoc, hproj i, ← key']; exact hf i)
    simpa using this.comp hei

/-! ### The subcategory of accessible ∞-categories -/

open AccessibleFunctorsDefinition in
/-- **HTT Remark 5.4.7.13, second example.** The accessible ∞-categories and the accessible
functors form a replete subcategory of `Ĉat∞` satisfying conditions (a)–(c) of HTT Proposition
5.4.7.11, given the planned inputs on Joyal homotopy pullbacks
(Proposition 5.4.6.6), towers (Proposition 5.4.7.3) and `Fun(Δ¹, -)` (Proposition 5.4.4.3).
Small products (Lemma 5.4.7.2), condition (c) and repleteness are proved. -/
def accessibleCatSubcategory
    (hpb : LiteralAccessibleJoyalPullbackStatement.{u})
    (htow : LiteralAccessibleTowerStatement.{u}) (harr : LiteralAccessibleArrowStatement.{u}) :
    LimitClosedCatSubcategory.{u, u + 1} where
  Obj X := IsAccessible.{u} X
  Mor f := IsAccessibleFunctor.{u} f
  quasicategory_of_obj hX := hX.quasicategory
  mor_id hX := IsAccessibleFunctor.id hX
  mor_comp hf hg := hf.comp hg
  obj_of_categoricalEquivalence f hX hY hf := by
    let : _ := hY
    exact hX.of_categoricalEquivalences hf
  mor_of_categoricalEquivalence f hX hY hf := by
    let := hY.quasicategory
    exact IsAccessibleFunctor.of_categoricalEquivalences hf hX
  mor_congr h hf := hf.of_areHomotopic ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h)
  product hc hD := by
    obtain ⟨hpt, hdet⟩ := literalAccessibleProductsStatement hc hD
    refine ⟨hpt, fun i ↦ ?_, fun hZ f ↦ hdet hZ f⟩
    have := (hdet hpt (𝟙 _)).1 (IsAccessibleFunctor.id hpt) i
    rwa [Category.id_comp] at this
  pullback {P A B Q fst snd f g} sq hg hA hB hQ hf hgM := by
    let := hA.quasicategory
    let := hB.quasicategory
    let := hQ.quasicategory
    have hfst : categoricalFibrations fst := MorphismProperty.of_isPullback sq.flip hg
    have : P.Quasicategory := by
      refine (quasicategory_iff_categoricalFibrations_terminal_from P).2 ?_
      rw [show terminal.from P = fst ≫ terminal.from A from Subsingleton.elim _ _]
      exact categoricalFibrations.comp_mem _ _ hfst
        ((quasicategory_iff_categoricalFibrations_terminal_from A).1 inferInstance)
    obtain ⟨hP, hdet⟩ := hpb (IsJoyalHomotopyCartesian.of_isPullback sq.flip hg) hB hA hQ hgM hf
    have hdet' : ∀ {Z : SSet.{u + 1}}, IsAccessible.{u} Z → ∀ h : Z ⟶ P,
        IsAccessibleFunctor.{u} h ↔ IsAccessibleFunctor.{u} (h ≫ fst) ∧
          IsAccessibleFunctor.{u} (h ≫ snd) :=
      fun hZ h ↦ (hdet hZ h).trans and_comm
    have hid := (hdet' hP (𝟙 _)).1 (IsAccessibleFunctor.id hP)
    rw [Category.id_comp, Category.id_comp] at hid
    exact ⟨hP, hid.1, hid.2, fun hZ h ↦ hdet' hZ h⟩
  tower hc hF hfib hmor := by
    obtain ⟨hpt, hdet⟩ := htow hc hF hfib hmor
    refine ⟨hpt, fun n ↦ ?_, fun hZ h ↦ hdet hZ h⟩
    have := (hdet hpt (𝟙 _)).1 (IsAccessibleFunctor.id hpt) n
    rwa [Category.id_comp] at this
  obj_arrow hX := harr hX
  mor_arrow_iff hX hY f := isAccessibleFunctor_arrow_iff hX hY f

/-! ### HTT Corollary 5.4.7.17 -/

open AccessibleFunctorsDefinition in
/-- [HTT Corollary 5.4.7.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=474)
(printed p. 456), coCartesian case, with the literal predicates of HTT Definitions 5.4.2.1 and
5.4.2.5. Let `p : X ⟶ S` be a coCartesian fibration with (1) `S` small, (2) every fiber `X_s`
accessible, and (3) every functor associated to an edge of `S` accessible. Then
`Map_S(S, X)` is accessible, and a functor from an accessible ∞-category into `Map_S(S, X)` is
accessible if and only if all of its evaluations at vertices of `S` are. -/
def AccessibleSectionsStatement : Prop :=
  ∀ {X S : SSet.{u + 1}} (p : X ⟶ S), (∀ n : SimplexCategoryᵒᵖ, Small.{u} (S.obj n)) →
    IsCocartesianFibration p →
    (∀ s : S _⦋0⦌, IsAccessible.{u} (vertexSections p s)) →
    (∀ (e : (Δ[1] : SSet.{u + 1}) ⟶ S) (F : correspondenceFiber (pullback.snd p e) 0 ⟶
        correspondenceFiber (pullback.snd p e) 1),
      (strictSectionIntervalCorrespondence (pullback.snd p e)).IsAssociatedLeft F →
        IsAccessibleFunctor.{u} F) →
    IsAccessible.{u} (sectionSpace p (𝟙 S)) ∧
      ∀ {Z : SSet.{u + 1}}, IsAccessible.{u} Z → ∀ f : Z ⟶ sectionSpace p (𝟙 S),
        IsAccessibleFunctor.{u} f ↔
          ∀ s : S _⦋0⦌, IsAccessibleFunctor.{u} (f ≫ sectionVertexEvaluation p (𝟙 S) s)

/-- **HTT Corollary 5.4.7.17**, coCartesian case, from the planned inputs
Proposition 5.4.6.6 (corrected as in Hub #3053), the tower case of Proposition 5.4.7.3, and the
case `K = Δ¹` of Proposition 5.4.4.3. The proof is the printed one: HTT Proposition 5.4.7.11 for
`E = ∅` applied to `accessibleCatSubcategory`. -/
theorem accessibleSectionsStatement_of_inputs
    (hpb : LiteralAccessibleJoyalPullbackStatement.{u})
    (htow : LiteralAccessibleTowerStatement.{u}) (harr : LiteralAccessibleArrowStatement.{u}) :
    AccessibleSectionsStatement.{u} := by
  intro X S p hS hp hfib hF
  let C := accessibleCatSubcategory hpb htow harr
  have hlc : IsLocallyCocartesianFibration p :=
    ⟨((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1, fun e ↦
      (isCocartesianFibration_iff_shared _).2
        (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback
          (IsPullback.of_hasPullback p e) ((isCocartesianFibration_iff_shared p).1 hp))⟩
  have hedge : ∀ σ : (Δ[1] : SSet.{u + 1}) ⟶ S, C.SectionsIn p σ :=
    fun σ ↦ C.sectionsIn_edge hlc hfib hF σ
  have : ∀ n : SimplexCategoryᵒᵖ, Small.{u} (S.obj n) := hS
  exact LimitClosedCatSubcategory.sectionsIn_of_edges
    hp.categoricalFibrations_of_arbitrary_base hfib hedge S (𝟙 S)

end

end HigherToposTheory
