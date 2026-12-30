module

public import HigherToposTheory.Chapter5.AccessibleSectionCategories
public import HigherToposTheory.Chapter5.AccessibleCategoryLimits
public import HigherToposTheory.Chapter5.PresentableFunctorQuasicategories
public import HigherToposTheory.Chapter5.PresentableJoyalPullbacks
public import HigherToposTheory.Chapter5.IntervalCorrespondenceOpposite
public import HigherToposTheory.Chapter5.OppositeFunctorHomotopies
public import HigherToposTheory.Chapter4.OppositeSectionSpaces
public import HigherToposTheory.Chapter6.FiniteLimitCompletion
public import HigherToposTheory.Chapter6.ToposSectionLimits

import all HigherToposTheory.Chapter6.ToposSectionLimits
import all HigherToposTheory.Chapter6.FiniteLimitCompletion
import all HigherToposTheory.Chapter5.IntervalCorrespondenceOpposite
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import HigherToposTheory.Chapter6.LiteralAccessibility
import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionLeftExact
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.CocartesianBaseChange

/-!
# Unconditional accessibility of section categories (HTT Corollary 5.4.7.17)

[HTT Corollary 5.4.7.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=474)
(April 9, 2017, printed p. 456). Let `p : X ⟶ S` be a coCartesian fibration (or a Cartesian
fibration) of simplicial sets such that:

1. `S` is small;
2. for each vertex `s` of `S`, the fiber `X_s = X ×_S {s}` is accessible;
3. for each edge `e : s ⟶ s'` of `S`, the associated functor `X_s ⟶ X_{s'}` (or `X_{s'} ⟶ X_s`)
   is accessible.

Then `Map_S(S, X)` is an accessible ∞-category, and if `Z` is accessible, a functor
`Z ⟶ Map_S(S, X)` is accessible if and only if every vertex evaluation `Z ⟶ X_s` is accessible.

## Main results

* `literalAccessibleArrowStatement`, `literalAccessibleTowerStatement`: unconditional proofs of
  two of the three planned inputs of `HigherToposTheory.Chapter5.AccessibleSectionCategories`
  (HTT Proposition 5.4.4.3 and the tower case of 5.4.7.3); the third,
  `literalAccessibleJoyalPullbackStatement` (HTT Proposition 5.4.6.6), comes from
  `HigherToposTheory.Chapter5.PresentableJoyalPullbacks`.
* `accessibleSectionsStatement`: unconditional proof of the **coCartesian** case of
  HTT Corollary 5.4.7.17 (`AccessibleSectionsStatement`).
* `CartesianAccessibleSectionsStatement`, `cartesianAccessibleSectionsStatement`: unconditional
  proof of the **Cartesian** case of HTT Corollary 5.4.7.17 via opposition duality
  (HTT Remark 5.4.7.14 applied to the opposite of the accessible subcategory).
* `accessibleSections_cocartesian_and_cartesian`: the complete printed statement of
  HTT Corollary 5.4.7.17 combining both coCartesian and Cartesian cases.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.AccessibleFunctorsDefinition
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Discharging the Joyal pullback and arrow inputs -/

/-- **HTT Proposition 5.4.4.3** for any degreewise `u`-small shape `K` in the literal
`AccessibleFunctorsDefinition.IsAccessible` predicate. -/
theorem isAccessible_functorQuasicategory {K X : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (hX : AccessibleFunctorsDefinition.IsAccessible.{u} X) :
    AccessibleFunctorsDefinition.IsAccessible.{u} ((ihom K).obj X) := by
  let : X.Quasicategory := hX.quasicategory
  let : ((ihom K).obj X).Quasicategory := functorSimplicialSet_quasicategory K X
  exact isAccessible_iff_isIndAccessible.2
    ((isAccessible_iff_isIndAccessible.1 hX).functorQuasicategory (K := K))

private theorem small_stdSimplex_one : FunctorToTypes.Small.{u} (Δ[1] : SSet.{u + 1}) := by
  intro ⟨n⟩
  refine small_of_injective (f := fun x : (Δ[1] : SSet.{u + 1}).obj (op n) ↦
    fun i : Fin (n.len + 1) ↦ (stdSimplex.objEquiv x).toOrderHom i) ?_
  intro x y h
  apply stdSimplex.objEquiv.injective
  ext i
  exact congrArg Fin.val (congrFun h i)

/-- **HTT Proposition 5.4.4.3** for `K = Δ¹`, discharging `LiteralAccessibleArrowStatement`. -/
theorem literalAccessibleArrowStatement : LiteralAccessibleArrowStatement.{u} := by
  intro X hX
  have : FunctorToTypes.Small.{u} (Δ[1] : SSet.{u + 1}) := small_stdSimplex_one
  exact isAccessible_functorQuasicategory hX

/-! ### Section 2: Pointwise accessibility into `Fun(K, Y)` and the tower input -/

/-- Evaluation `evalAtVertex x Y : Fun(K, Y) ⟶ Y` at any vertex of a small shape `K` is an
accessible functor whenever `Y` is accessible. -/
theorem isAccessibleFunctor_evalAtVertex {K Y : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (hY : AccessibleFunctorsDefinition.IsAccessible.{u} Y) (x : K _⦋0⦌) :
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (evalAtVertex x Y) := by
  let : Y.Quasicategory := hY.quasicategory
  have hKY : AccessibleFunctorsDefinition.IsAccessible.{u} ((ihom K).obj Y) :=
    isAccessible_functorQuasicategory hY
  obtain ⟨κ, hκ⟩ := hY.exists_hasSmallKappaFilteredColimits
  have hKYcol : HasSmallKappaFilteredColimits.{u + 1, u, u} ((ihom K).obj Y) κ :=
    ⟨functorSimplicialSet_quasicategory K Y, hκ.isRegular, fun {L} _ hL p ↦
      exists_colimitDiagram_functorSimplicialSet p fun s ↦ hκ.exists_colimit hL _⟩
  refine ⟨hKY, κ, hKYcol, inferInstance, fun {L} _ hL c hc ↦ ?_⟩
  exact (isColimitDiagram_functorSimplicialSet_iff c
    (fun _ ↦ hκ.exists_colimit hL _)).1 hc x

/-- The constant-diagram functor `curry (snd K Y) : Y ⟶ Fun(K, Y)` is accessible whenever `Y`
is accessible. -/
theorem isAccessibleFunctor_constDiagram {K Y : SSet.{u + 1}}
    (hY : AccessibleFunctorsDefinition.IsAccessible.{u} Y) :
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (curry (snd K Y)) := by
  let : Y.Quasicategory := hY.quasicategory
  obtain ⟨κ, hκ⟩ := hY.exists_hasSmallKappaFilteredColimits
  refine ⟨hY, κ, hκ, functorSimplicialSet_quasicategory K Y, fun {L} _ hL c hc ↦ ?_⟩
  refine (isColimitDiagram_functorSimplicialSet_iff (c ≫ curry (snd K Y))
    (fun _ ↦ hκ.exists_colimit hL _)).2 fun s ↦ ?_
  have he : curry (snd K Y) ≫ evalAtVertex s Y = 𝟙 Y := by
    rw [comp_evalAtVertex, uncurry_curry, lift_snd]
  rwa [Category.assoc, he, Category.comp_id]

/-- Binary product of accessible ∞-categories with accessibility detection by both projections. -/
private theorem accessible_tensor_and_detect {X Y : SSet.{u + 1}}
    (hX : AccessibleFunctorsDefinition.IsAccessible.{u} X)
    (hY : AccessibleFunctorsDefinition.IsAccessible.{u} Y) :
    AccessibleFunctorsDefinition.IsAccessible.{u} (X ⊗ Y) ∧
      ∀ {Z : SSet.{u + 1}}, AccessibleFunctorsDefinition.IsAccessible.{u} Z →
        ∀ f : Z ⟶ X ⊗ Y, AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} f ↔
          AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (f ≫ fst X Y) ∧
            AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (f ≫ snd X Y) := by
  let D : ULift.{u + 1} Bool → SSet.{u + 1} := fun b ↦ if b.down then X else Y
  let proj : ∀ b : ULift.{u + 1} Bool, X ⊗ Y ⟶ D b := fun ⟨b⟩ ↦
    match b with
    | true => fst X Y
    | false => snd X Y
  let c : Fan D := Fan.mk (X ⊗ Y) proj
  have hc : IsLimit c :=
    { lift := fun s ↦ lift (s.π.app ⟨⟨true⟩⟩) (s.π.app ⟨⟨false⟩⟩)
      fac := fun s ⟨⟨b⟩⟩ ↦ by
        cases b
        · exact CartesianMonoidalCategory.lift_snd _ _
        · exact CartesianMonoidalCategory.lift_fst _ _
      uniq := fun s m hm ↦ by
        apply CartesianMonoidalCategory.hom_ext
        · simpa [c, proj] using hm ⟨⟨true⟩⟩
        · simpa [c, proj] using hm ⟨⟨false⟩⟩ }
  have hD : ∀ b, AccessibleFunctorsDefinition.IsAccessible.{u} (D b) := fun ⟨b⟩ ↦ by
    cases b <;> assumption
  have : Small.{u} (ULift.{u + 1} Bool) :=
    small_of_injective (f := fun b : ULift.{u + 1} Bool ↦ ULift.up.{u} b.down)
      (fun a b h ↦ by cases a; cases b; simp at h; rw [h])
  obtain ⟨hpt, hdet⟩ := literalAccessibleProductsStatement hc hD
  refine ⟨hpt, fun {Z} hZ f ↦ (hdet hZ f).trans ?_⟩
  constructor
  · intro h
    exact ⟨by simpa [c, proj] using h ⟨true⟩, by simpa [c, proj] using h ⟨false⟩⟩
  · rintro ⟨h1, h2⟩ ⟨b⟩
    cases b
    · simpa [c, proj] using h2
    · simpa [c, proj] using h1

/-- **Tower case of HTT Proposition 5.4.7.3** in the literal predicate form
`LiteralAccessibleTowerStatement`.

Proved by identifying the strict limit of a tower of categorical fibrations with its Joyal
homotopy equalizer `towerHomotopyEqualizer F = pullback (towerDiagShift F) (towerCoherentEval F)`
(`ToposSectionLimits.exists_categoricalEquivalence_towerLimit_homotopyEqualizer`), then combining
small products (HTT Lemma 5.4.7.2), `Fun(J, -)` (HTT Proposition 5.4.4.3 for `J = coherentIso`),
and the strict Joyal pullback (HTT Proposition 5.4.6.6). -/
theorem literalAccessibleTowerStatement : LiteralAccessibleTowerStatement.{u} := by
  intro F c hc hF hfib hmor
  have hq : ∀ n : ℕ, (F.obj (op n)).Quasicategory := fun n ↦ (hF n).quasicategory
  -- Step 1: Accessibility and projection detection for `P = towerProduct F`.
  let D : ULift.{u + 1} ℕ → SSet.{u + 1} := fun n ↦ F.obj (op n.down)
  let cP : Fan D := Fan.mk (towerProduct F)
    (fun n : ULift.{u + 1} ℕ ↦ Pi.π (fun m : ULift.{u} ℕ ↦ F.obj (op m.down)) ⟨n.down⟩)
  have : Small.{u} (ULift.{u + 1} ℕ) :=
    small_of_injective (f := fun n : ULift.{u + 1} ℕ ↦ ULift.up.{u} n.down)
      (fun a b h ↦ by cases a; cases b; simp at h; rw [h])
  have hP_fan : IsLimit cP :=
    { lift := fun s ↦ Pi.lift (f := fun m : ULift.{u} ℕ ↦ F.obj (op m.down))
        fun m : ULift.{u} ℕ ↦ s.π.app ⟨⟨m.down⟩⟩
      fac := fun s ⟨⟨n⟩⟩ ↦ by
        change (Pi.lift (f := fun m : ULift.{u} ℕ ↦ F.obj (op m.down))
            fun m : ULift.{u} ℕ ↦ s.π.app ⟨⟨m.down⟩⟩) ≫
            Pi.π (fun m : ULift.{u} ℕ ↦ F.obj (op m.down)) ⟨n⟩ = s.π.app ⟨⟨n⟩⟩
        exact Pi.lift_comp_π (f := fun m : ULift.{u} ℕ ↦ F.obj (op m.down))
          (fun m : ULift.{u} ℕ ↦ s.π.app ⟨⟨m.down⟩⟩) ⟨n⟩
      uniq := fun s m hm ↦ by
        exact (limit.isLimit (Discrete.functor fun k : ULift.{u} ℕ ↦ F.obj (op k.down))).hom_ext
          fun ⟨⟨n⟩⟩ ↦ by
            change m ≫ cP.π.app ⟨⟨n⟩⟩ =
              (Pi.lift (f := fun k : ULift.{u} ℕ ↦ F.obj (op k.down))
                fun k : ULift.{u} ℕ ↦ s.π.app ⟨⟨k.down⟩⟩) ≫
                Pi.π (fun k : ULift.{u} ℕ ↦ F.obj (op k.down)) ⟨n⟩
            rw [hm ⟨⟨n⟩⟩]
            exact (Pi.lift_comp_π (f := fun k : ULift.{u} ℕ ↦ F.obj (op k.down))
              (fun k : ULift.{u} ℕ ↦ s.π.app ⟨⟨k.down⟩⟩) ⟨n⟩).symm }
  obtain ⟨hP', hP_det⟩ := literalAccessibleProductsStatement hP_fan (fun n ↦ hF n.down)
  have hP : AccessibleFunctorsDefinition.IsAccessible.{u} (towerProduct F) := hP'
  have hP_proj (n : ℕ) : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u}
      (Pi.π (fun m : ULift.{u} ℕ ↦ F.obj (op m.down)) ⟨n⟩) := by
    have := (hP_det hP (𝟙 _)).1 (AccessibleFunctorsDefinition.IsAccessibleFunctor.id hP) ⟨n⟩
    change AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (cP.proj ⟨n⟩)
    rwa [Category.id_comp] at this
  have hP_det' {Z : SSet.{u + 1}} (hZ : AccessibleFunctorsDefinition.IsAccessible.{u} Z)
      (g : Z ⟶ towerProduct F) :
      AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} g ↔
        ∀ n : ℕ, AccessibleFunctorsDefinition.IsAccessibleFunctor.{u}
          (g ≫ Pi.π (fun m : ULift.{u} ℕ ↦ F.obj (op m.down)) ⟨n⟩) :=
    (hP_det hZ g).trans ⟨fun h n ↦ by simpa [cP, Fan.proj] using h ⟨n⟩,
      fun h ⟨n⟩ ↦ by simpa [cP, Fan.proj] using h n⟩
  -- Step 2: Accessibility of `P ⊗ P`, `Fun(J, P)`, `towerDiagShift F`, `towerCoherentEval F`.
  obtain ⟨hPP, hPP_det⟩ := accessible_tensor_and_detect hP hP
  have : FunctorToTypes.Small.{u} SSet.coherentIso.{u + 1} := small_coherentIso
  have hJP : AccessibleFunctorsDefinition.IsAccessible.{u}
      ((ihom SSet.coherentIso.{u + 1}).obj (towerProduct F)) :=
    isAccessible_functorQuasicategory hP
  have hShift : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (towerShift F) := by
    refine (hP_det' hP (towerShift F)).2 fun n ↦ ?_
    rw [towerShift, Pi.lift_comp_π]
    exact (hP_proj (n + 1)).comp (hmor n)
  have hDiag : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (towerDiagShift F) := by
    refine (hPP_det hP (towerDiagShift F)).2 ⟨?_, ?_⟩
    · rw [towerDiagShift, lift_fst]; exact AccessibleFunctorsDefinition.IsAccessibleFunctor.id hP
    · rw [towerDiagShift, lift_snd]; exact hShift
  have hEval : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (towerCoherentEval F) := by
    refine (hPP_det hJP (towerCoherentEval F)).2 ⟨?_, ?_⟩
    · rw [towerCoherentEval, lift_fst]; exact isAccessibleFunctor_evalAtVertex hP _
    · rw [towerCoherentEval, lift_snd]; exact isAccessibleFunctor_evalAtVertex hP _
  -- Step 3: Accessibility and detection for `E = towerHomotopyEqualizer F` via 5.4.6.6.
  let : (towerProduct F).Quasicategory := hP.quasicategory
  let : (towerProduct F ⊗ towerProduct F).Quasicategory := hPP.quasicategory
  let : ((ihom SSet.coherentIso.{u + 1}).obj (towerProduct F)).Quasicategory := hJP.quasicategory
  have hEvalFib : categoricalFibrations (towerCoherentEval F) :=
    categoricalFibrations_towerCoherentEval F
  have hFstFib : categoricalFibrations
      (pullback.fst (towerDiagShift F) (towerCoherentEval F)) :=
    categoricalFibrations.of_isPullback (IsPullback.of_hasPullback _ _).flip hEvalFib
  have hEQ : (towerHomotopyEqualizer F).Quasicategory := by
    refine (quasicategory_iff_categoricalFibrations_terminal_from _).2 ?_
    rw [show terminal.from _ = pullback.fst (towerDiagShift F) (towerCoherentEval F) ≫
        terminal.from _ from Subsingleton.elim _ _]
    exact categoricalFibrations.comp_mem _ _ hFstFib
      ((quasicategory_iff_categoricalFibrations_terminal_from _).1 inferInstance)
  let : (towerHomotopyEqualizer F).Quasicategory := hEQ
  obtain ⟨hE, hE_det⟩ := literalAccessibleJoyalPullbackStatement
    (IsJoyalHomotopyCartesian.of_isPullback (IsPullback.of_hasPullback _ _).flip hEvalFib)
    hJP hP hPP hEval hDiag
  -- Step 4: Transport from `E` to `limit F` along `u = towerToHomotopyEqualizer F`.
  have hLimQ : (limit F).Quasicategory := by
    refine ⟨fun n i σ hi0 hin ↦ ?_⟩
    let liftStep (m : ℕ) (w : (Δ[n + 2] : SSet.{u + 1}) ⟶ F.obj (op m))
        (hw : (horn (n + 2) i).ι ≫ w = σ ≫ limit.π F (op m)) :
        { w' : (Δ[n + 2] : SSet.{u + 1}) ⟶ F.obj (op (m + 1)) //
          (horn (n + 2) i).ι ≫ w' = σ ≫ limit.π F (op (m + 1)) ∧
          w' ≫ F.map (homOfLE (Nat.le_succ m)).op = w } := by
      have sq : CommSq (σ ≫ limit.π F (op (m + 1))) (horn (n + 2) i).ι
          (F.map (homOfLE (Nat.le_succ m)).op) w :=
        ⟨by rw [hw, Category.assoc, limit.w]⟩
      have : HasLiftingProperty (horn (n + 2) i).ι (F.map (homOfLE (Nat.le_succ m)).op) :=
        hfib m (horn (n + 2) i).ι
          ⟨inferInstance, (SSet.innerAnodyneExtensions.horn_ι hi0 hin).categoricalEquivalence⟩
      exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
    obtain ⟨w₀, hw₀⟩ := (hq 0).hornFilling hi0 hin (σ ≫ limit.π F (op 0))
    let seq : ∀ m : ℕ, { w : (Δ[n + 2] : SSet.{u + 1}) ⟶ F.obj (op m) //
        (horn (n + 2) i).ι ≫ w = σ ≫ limit.π F (op m) } :=
      Nat.rec ⟨w₀, hw₀.symm⟩ fun m w ↦
        ⟨(liftStep m w.val w.property).val, (liftStep m w.val w.property).property.1⟩
    have hseq_step (m : ℕ) :
        (seq (m + 1)).val ≫ F.map (homOfLE (Nat.le_succ m)).op = (seq m).val :=
      (liftStep m (seq m).val (seq m).property).property.2
    have hseq_nat : ∀ {a b : ℕ} (hab : a ≤ b),
        (seq b).val ≫ F.map (homOfLE hab).op = (seq a).val := by
      intro a b hab
      induction hab with
      | refl => rw [show (homOfLE (le_refl a)).op = 𝟙 (op a) from rfl, F.map_id, Category.comp_id]
      | @step k hak ih =>
        have hfac : homOfLE (Nat.le_succ_of_le hak) = homOfLE hak ≫ homOfLE (Nat.le_succ k) := rfl
        rw [hfac, op_comp, F.map_comp, ← Category.assoc, hseq_step k, ih]
    let τ : (Δ[n + 2] : SSet.{u + 1}) ⟶ limit F := limit.lift F
      { pt := Δ[n + 2]
        π :=
          { app := fun ⟨m⟩ ↦ (seq m).val
            naturality := fun ⟨a⟩ ⟨b⟩ φ ↦ by
              simp only [Functor.const_obj_map]
              exact (Category.id_comp _).trans (hseq_nat (leOfHom φ.unop)).symm } }
    refine ⟨τ, ?_⟩
    apply limit.hom_ext; intro ⟨m⟩
    rw [Category.assoc, limit.lift_π]
    exact (seq m).property.symm
  let : (limit F).Quasicategory := hLimQ
  have hu : categoricalEquivalences (towerToHomotopyEqualizer F) :=
    exists_categoricalEquivalence_towerLimit_homotopyEqualizer F hfib
  obtain ⟨r, hur, hru⟩ := (categoricalEquivalences_iff_exists_inverse _).1 hu
  have hr : categoricalEquivalences r :=
    (categoricalEquivalences_iff_exists_inverse r).2 ⟨towerToHomotopyEqualizer F, hru, hur⟩
  have hLimAcc : AccessibleFunctorsDefinition.IsAccessible.{u} (limit F) :=
    hE.of_categoricalEquivalences hr
  -- Step 5: Transport along `eLim : c.pt ≅ limit F`.
  let eLim : c.pt ≅ limit F := hc.conePointUniqueUpToIso (limit.isLimit F)
  have hcQ : c.pt.Quasicategory := by
    refine (quasicategory_iff_categoricalFibrations_terminal_from _).2 ?_
    rw [show terminal.from c.pt = eLim.hom ≫ terminal.from _ from Subsingleton.elim _ _]
    exact categoricalFibrations.comp_mem _ _ (categoricalFibrations.of_isIso _)
      ((quasicategory_iff_categoricalFibrations_terminal_from _).1 hLimQ)
  have hcAcc : AccessibleFunctorsDefinition.IsAccessible.{u} c.pt :=
    hLimAcc.of_categoricalEquivalences (categoricalEquivalences.of_isIso eLim.inv)
  refine ⟨hcAcc, fun {Z} hZ h ↦ ?_⟩
  let u := towerToHomotopyEqualizer F
  have huAcc : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} u :=
    AccessibleFunctorsDefinition.IsAccessibleFunctor.of_categoricalEquivalences hu hLimAcc
  have hrAcc : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} r :=
    AccessibleFunctorsDefinition.IsAccessibleFunctor.of_categoricalEquivalences hr hE
  have heLimHom : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} eLim.hom :=
    AccessibleFunctorsDefinition.IsAccessibleFunctor.of_categoricalEquivalences
      (categoricalEquivalences.of_isIso _) hcAcc
  have heLimInv : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} eLim.inv :=
    AccessibleFunctorsDefinition.IsAccessibleFunctor.of_categoricalEquivalences
      (categoricalEquivalences.of_isIso _) hLimAcc
  have hEqv (g : Z ⟶ limit F) :
      AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} g ↔
        AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (g ≫ u) := by
    refine ⟨fun hg ↦ hg.comp huAcc, fun hg ↦ ?_⟩
    have hgr : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} ((g ≫ u) ≫ r) :=
      hg.comp hrAcc
    have hhom : AreHomotopic ((g ≫ u) ≫ r) g := by
      rw [areHomotopic_iff_functionSpaceIsoClass_eq, Category.assoc,
        ← pre_functionSpaceIsoClass, hur, pre_functionSpaceIsoClass, Category.comp_id]
    exact hgr.of_areHomotopic hhom
  have hIso (g : Z ⟶ c.pt) :
      AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} g ↔
        AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (g ≫ eLim.hom) :=
    ⟨fun hg ↦ hg.comp heLimHom, fun hg ↦ by simpa using hg.comp heLimInv⟩
  rw [hIso h, hEqv (h ≫ eLim.hom), Category.assoc, hE_det hZ (h ≫ eLim.hom ≫ u)]
  have hFst : (h ≫ eLim.hom ≫ u) ≫ pullback.fst (towerDiagShift F) (towerCoherentEval F) =
      h ≫ eLim.hom ≫ Pi.lift (fun n : ULift.{u} ℕ ↦ limit.π F (op n.down)) := by
    rw [Category.assoc, Category.assoc, show u ≫ pullback.fst _ _ = _ from pullback.lift_fst _ _ _]
  have hSnd : (h ≫ eLim.hom ≫ u) ≫ pullback.snd (towerDiagShift F) (towerCoherentEval F) =
      ((h ≫ eLim.hom ≫ u) ≫ pullback.fst (towerDiagShift F) (towerCoherentEval F)) ≫
        curry (snd SSet.coherentIso.{u + 1} (towerProduct F)) := by
    rw [hFst, Category.assoc, Category.assoc, Category.assoc,
      show u ≫ pullback.snd _ _ = _ from pullback.lift_snd _ _ _]
    simp only [Category.assoc]
  have hAnd : (AccessibleFunctorsDefinition.IsAccessibleFunctor.{u}
        ((h ≫ eLim.hom ≫ u) ≫ pullback.snd (towerDiagShift F) (towerCoherentEval F)) ∧
      AccessibleFunctorsDefinition.IsAccessibleFunctor.{u}
        ((h ≫ eLim.hom ≫ u) ≫ pullback.fst (towerDiagShift F) (towerCoherentEval F))) ↔
      AccessibleFunctorsDefinition.IsAccessibleFunctor.{u}
        ((h ≫ eLim.hom ≫ u) ≫ pullback.fst (towerDiagShift F) (towerCoherentEval F)) :=
    ⟨fun ⟨_, h1⟩ ↦ h1, fun h1 ↦ ⟨hSnd ▸ h1.comp (isAccessibleFunctor_constDiagram hP), h1⟩⟩
  rw [hAnd, hFst, hP_det' hZ]
  refine forall_congr' fun n ↦ ?_
  have hπ : eLim.hom ≫ limit.π F (op n) = c.π.app (op n) :=
    hc.conePointUniqueUpToIso_hom_comp (limit.isLimit F) (op n)
  rw [Category.assoc, Category.assoc, Pi.lift_comp_π]
  dsimp only
  rw [hπ]

/-! ### Section 3: Unconditional coCartesian case of HTT Corollary 5.4.7.17 -/

/-- The replete limit-closed subcategory of accessible ∞-categories and accessible functors
(HTT Remark 5.4.7.13, second example), completely unconditional. -/
def accessibleCatSubcategoryUnconditional : LimitClosedCatSubcategory.{u, u + 1} :=
  accessibleCatSubcategory
    literalAccessibleJoyalPullbackStatement.{u}
    literalAccessibleTowerStatement.{u}
    literalAccessibleArrowStatement.{u}

/-- **HTT Corollary 5.4.7.17 (coCartesian case, unconditional).**
Let `p : X ⟶ S` be a coCartesian fibration over a `u`-small simplicial set `S` whose fibers
`X_s` are accessible and whose associated edge functors `X_s ⟶ X_{s'}` are accessible. Then
`Map_S(S, X)` is accessible, and a functor `Z ⟶ Map_S(S, X)` from an accessible ∞-category `Z`
is accessible if and only if each vertex evaluation `Z ⟶ X_s` is accessible. -/
theorem accessibleSectionsStatement : AccessibleSectionsStatement.{u} :=
  accessibleSectionsStatement_of_inputs
    literalAccessibleJoyalPullbackStatement.{u}
    literalAccessibleTowerStatement.{u}
    literalAccessibleArrowStatement.{u}

/-! ### Section 4: Opposition duality (HTT Remark 5.4.7.14) and Cartesian case of 5.4.7.17 -/

private theorem op_op_map_eq {C D : SSet.{u + 1}} (k : C ⟶ D) :
    opFunctor.map (opFunctor.map k) =
      (opFunctorCompOpFunctorIso.app C).hom ≫ k ≫ (opFunctorCompOpFunctorIso.app D).inv := by
  have hnat : opFunctor.map (opFunctor.map k) ≫ (opFunctorCompOpFunctorIso.app D).hom =
      (opFunctorCompOpFunctorIso.app C).hom ≫ k :=
    opFunctorCompOpFunctorIso.hom.naturality k
  rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Opposition preserves homotopy of functors into a quasicategory whose opposite is a
quasicategory. -/
theorem areHomotopic_opFunctor_map {C D : SSet.{u + 1}} [D.op.Quasicategory] {f g : C ⟶ D}
    (h : AreHomotopic f g) : AreHomotopic (opFunctor.map f) (opFunctor.map g) := by
  apply areHomotopic_of_opFunctor_map
  rw [op_op_map_eq f, op_op_map_eq g]
  exact (h.comp_right _).comp_left _

theorem quasicategory_of_op {X : SSet.{u + 1}} (hX : X.op.Quasicategory) :
    X.Quasicategory := by
  have hOpOp : ((opFunctor ⋙ opFunctor).obj X).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_op
  refine (quasicategory_iff_categoricalFibrations_terminal_from X).2 ?_
  rw [show terminal.from X = (opFunctorCompOpFunctorIso.app X).inv ≫
      terminal.from ((opFunctor ⋙ opFunctor).obj X) from Subsingleton.elim _ _]
  exact categoricalFibrations.comp_mem _ _ (categoricalFibrations.of_isIso _)
    ((quasicategory_iff_categoricalFibrations_terminal_from _).1 hOpOp)

private theorem uncurry_pointCotensorNatIso_inv_app (Z : SSet.{u + 1}) :
    uncurry (pointCotensorNatIso.inv.app Z) = snd (Δ[0] : SSet.{u + 1}) Z := by
  have h : curry (snd (Δ[0] : SSet.{u + 1}) Z) ≫ pointCotensorNatIso.hom.app Z = 𝟙 Z := by
    rw [pointCotensorNatIso_hom_app, ← Category.assoc]
    have hl : curry (snd (Δ[0] : SSet.{u + 1}) Z) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) ≫
          ((Δ[0] : SSet.{u + 1}) ◁ curry (snd (Δ[0] : SSet.{u + 1}) Z)) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp
    rw [hl, Category.assoc, ← uncurry_eq, uncurry_curry]
    exact CartesianMonoidalCategory.lift_snd _ _
  have hinv : curry (snd (Δ[0] : SSet.{u + 1}) Z) = pointCotensorNatIso.inv.app Z := by
    apply (cancel_mono (pointCotensorNatIso.hom.app Z)).1
    exact h.trans (pointCotensorNatIso.inv_hom_id_app Z).symm
  rw [← hinv, uncurry_curry]

/-- Opposite of `arrowEvaluation`: under `functionSpaceOpIso Δ[1] Y` and `stdSimplex.opIso ⦋1⦌`,
evaluation at a vertex `stdSimplex.δ i` corresponds to evaluation at `stdSimplex.δ i.rev`. -/
private theorem arrowEvaluation_op_comm (Y : SSet.{u + 1}) (i : Fin 2) :
    opFunctor.map (arrowEvaluation (stdSimplex.δ i) Y) =
      (FiniteLimitCompletion.functionSpaceOpIso (Δ[1] : SSet.{u + 1}) Y).hom ≫
        (pre (stdSimplex.opIso.{u + 1} ⦋1⦌).inv).app Y.op ≫
        arrowEvaluation (stdSimplex.δ i.rev) Y.op := by
  let e1 := stdSimplex.opIso.{u + 1} ⦋1⦌
  let e0 := stdSimplex.opIso.{u + 1} ⦋0⦌
  have hδ : stdSimplex.δ i.rev ≫ e1.inv = e0.inv ≫ opFunctor.map (stdSimplex.δ i) := by
    have h := LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality.{u + 1}
      (SimplexCategory.δ i.rev)
    rw [SimplexCategory.rev_map_δ, Fin.rev_rev] at h
    exact h
  have hPt : opFunctor.map (pointCotensorNatIso.hom.app Y) =
      (FiniteLimitCompletion.functionSpaceOpIso (Δ[0] : SSet.{u + 1}) Y).hom ≫
        (pre e0.inv).app Y.op ≫ pointCotensorNatIso.hom.app Y.op := by
    let : opFunctor.{u + 1}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
    let : PreservesLimits opFunctor.{u + 1} :=
      SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
    let : MonoidalClosedFunctor opFunctor.{u + 1} :=
      cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts opFunctor.{u + 1}
        SSet.opEquivalence.{u + 1}.toAdjunction
    have hInv : opFunctor.map (pointCotensorNatIso.inv.app Y) ≫
        (FiniteLimitCompletion.functionSpaceOpIso (Δ[0] : SSet.{u + 1}) Y).hom ≫
        (pre e0.inv).app Y.op = pointCotensorNatIso.inv.app Y.op := by
      apply uncurry_injective
      rw [uncurry_pointCotensorNatIso_inv_app, ← Category.assoc, uncurry_pre_app,
        FiniteLimitCompletion.functionSpaceOpIso_uncurry, uncurry_pointCotensorNatIso_inv_app]
      have hsnd : inv (CartesianMonoidalCategory.prodComparison opFunctor
            (Δ[0] : SSet.{u + 1}) Y) ≫ opFunctor.map (snd (Δ[0] : SSet.{u + 1}) Y) =
          snd (Δ[0] : SSet.{u + 1}).op Y.op := by
        rw [IsIso.inv_comp_eq]
        exact (CartesianMonoidalCategory.prodComparison_snd opFunctor _ _).symm
      change (e0.inv ▷ Y.op) ≫ inv (CartesianMonoidalCategory.prodComparison opFunctor
          (Δ[0] : SSet.{u + 1}) Y) ≫ opFunctor.map (snd (Δ[0] : SSet.{u + 1}) Y) = _
      rw [hsnd, whiskerRight_snd]
    have hStep := congrArg (opFunctor.map (pointCotensorNatIso.hom.app Y) ≫ · ≫
      pointCotensorNatIso.hom.app Y.op) hInv
    simp only [Category.assoc, ← opFunctor.map_comp_assoc, pointCotensorNatIso.hom_inv_id_app,
      opFunctor.map_id, Category.id_comp, pointCotensorNatIso.inv_hom_id_app] at hStep
    exact hStep.symm
  calc
    opFunctor.map (arrowEvaluation (stdSimplex.δ i) Y)
        = opFunctor.map ((pre (stdSimplex.δ i)).app Y) ≫
            opFunctor.map (pointCotensorNatIso.hom.app Y) := opFunctor.map_comp _ _
    _ = opFunctor.map ((pre (stdSimplex.δ i)).app Y) ≫
          (FiniteLimitCompletion.functionSpaceOpIso (Δ[0] : SSet.{u + 1}) Y).hom ≫
          (pre e0.inv).app Y.op ≫ pointCotensorNatIso.hom.app Y.op := by rw [hPt]
    _ = (FiniteLimitCompletion.functionSpaceOpIso (Δ[1] : SSet.{u + 1}) Y).hom ≫
          (pre (opFunctor.map (stdSimplex.δ i))).app Y.op ≫
          (pre e0.inv).app Y.op ≫ pointCotensorNatIso.hom.app Y.op := by
        rw [← Category.assoc, FiniteLimitCompletion.functionSpaceOpIso_pre, Category.assoc]
    _ = (FiniteLimitCompletion.functionSpaceOpIso (Δ[1] : SSet.{u + 1}) Y).hom ≫
          (pre (e0.inv ≫ opFunctor.map (stdSimplex.δ i))).app Y.op ≫
          pointCotensorNatIso.hom.app Y.op := by
        rw [← Category.assoc ((pre _).app Y.op), ← NatTrans.comp_app, ← pre_map]
    _ = (FiniteLimitCompletion.functionSpaceOpIso (Δ[1] : SSet.{u + 1}) Y).hom ≫
          (pre (stdSimplex.δ i.rev ≫ e1.inv)).app Y.op ≫
          pointCotensorNatIso.hom.app Y.op := by rw [← hδ]
    _ = (FiniteLimitCompletion.functionSpaceOpIso (Δ[1] : SSet.{u + 1}) Y).hom ≫
          (pre e1.inv).app Y.op ≫ arrowEvaluation (stdSimplex.δ i.rev) Y.op := by
        rw [pre_map, NatTrans.comp_app, Category.assoc]

private theorem stdSimplex_zero_hom_one_cases_uncond (x : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) :
    x = stdSimplex.δ 0 ∨ x = stdSimplex.δ 1 := by
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) (stdSimplex.obj₀Equiv (yonedaEquiv x)) with h | h
  · right
    apply yonedaEquiv.injective
    apply stdSimplex.obj₀Equiv.injective
    rw [h]; rfl
  · left
    apply yonedaEquiv.injective
    apply stdSimplex.obj₀Equiv.injective
    rw [h]; rfl

/-- The preimage of the accessible subcategory under the opposition involution
(HTT Remark 5.4.7.14 applied to `accessibleCatSubcategoryUnconditional`): objects are
quasicategories `X` with `X.op` accessible, and morphisms are functors `f` with `f.op`
accessible. -/
def accessibleCatSubcategoryOp : LimitClosedCatSubcategory.{u, u + 1} where
  Obj X := AccessibleFunctorsDefinition.IsAccessible.{u} X.op
  Mor f := AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (opFunctor.map f)
  quasicategory_of_obj hX := quasicategory_of_op hX.quasicategory
  mor_id hX := by
    rw [opFunctor.map_id]
    exact AccessibleFunctorsDefinition.IsAccessibleFunctor.id hX
  mor_comp hf hg := by rw [opFunctor.map_comp]; exact hf.comp hg
  obj_of_categoricalEquivalence {X Y} f hX hY hf := by
    let : Y.Quasicategory := hY
    let : Y.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
    exact hX.of_categoricalEquivalences ((categoricalEquivalences_op_iff f).2 hf)
  mor_of_categoricalEquivalence f hX hY hf := by
    let : _ := hY.quasicategory
    exact AccessibleFunctorsDefinition.IsAccessibleFunctor.of_categoricalEquivalences
      ((categoricalEquivalences_op_iff f).2 hf) hX
  mor_congr {X Y f g} h hf := by
    let : Y.op.Quasicategory := hf.quasicategory_codomain
    exact hf.of_areHomotopic
      (areHomotopic_opFunctor_map ((areHomotopic_iff_functionSpaceIsoClass_eq f g).2 h))
  product {I _ D c} hc hD := by
    let : PreservesLimits opFunctor.{u + 1} :=
      SSet.opEquivalence.{u + 1}.toAdjunction.rightAdjoint_preservesLimits
    let cOp : Fan (fun i : I ↦ (D i).op) := Fan.mk c.pt.op (fun i ↦ opFunctor.map (c.proj i))
    have hcOp : IsLimit cOp := by
      have hMap : IsLimit (opFunctor.mapCone c) := isLimitOfPreserves opFunctor hc
      let toCone (s : Cone (Discrete.functor (fun i : I ↦ (D i).op))) :
          Cone (Discrete.functor D ⋙ opFunctor) :=
        ⟨s.pt,
          { app := fun ⟨i⟩ ↦ s.π.app ⟨i⟩
            naturality := fun ⟨i⟩ ⟨j⟩ φ ↦ by
              obtain rfl : i = j := Discrete.eq_of_hom φ
              simp }⟩
      exact
        { lift := fun s ↦ hMap.lift (toCone s)
          fac := fun s ⟨i⟩ ↦ hMap.fac (toCone s) ⟨i⟩
          uniq := fun s m hm ↦ hMap.uniq (toCone s) m fun ⟨i⟩ ↦ hm ⟨i⟩ }
    obtain ⟨hpt, hproj, hdet⟩ := accessibleCatSubcategoryUnconditional.product hcOp hD
    refine ⟨hpt, fun i ↦ hproj i, fun {Z} hZ f ↦ ?_⟩
    simpa only [accessibleCatSubcategoryUnconditional, accessibleCatSubcategory,
      opFunctor.map_comp, cOp, Fan.proj, Fan.mk_π_app] using hdet hZ (opFunctor.map f)
  pullback {P A B Q fst snd f g} sq hg hA hB hQ hf hgM := by
    let : opFunctor.{u + 1}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
    have sqOp : IsPullback (opFunctor.map fst) (opFunctor.map snd)
        (opFunctor.map f) (opFunctor.map g) :=
      SSet.opEquivalence.{u + 1}.functor.map_isPullback sq
    have hgOp : categoricalFibrations (opFunctor.map g) := (categoricalFibrations_op_iff g).2 hg
    obtain ⟨hP, hfst, hsnd, hdet⟩ :=
      accessibleCatSubcategoryUnconditional.pullback sqOp hgOp hA hB hQ hf hgM
    refine ⟨hP, hfst, hsnd, fun {Z} hZ h ↦ ?_⟩
    simpa only [accessibleCatSubcategoryUnconditional, accessibleCatSubcategory,
      opFunctor.map_comp] using hdet hZ (opFunctor.map h)
  tower {F c} hc hF hfib hmor := by
    let : PreservesLimits opFunctor.{u + 1} :=
      SSet.opEquivalence.{u + 1}.toAdjunction.rightAdjoint_preservesLimits
    let : PreservesLimit F opFunctor.{u + 1} := inferInstance
    have hcOp : IsLimit (opFunctor.mapCone c) := isLimitOfPreserves opFunctor hc
    have hfibOp (n : ℕ) :
        categoricalFibrations ((F ⋙ opFunctor).map (homOfLE (Nat.le_succ n)).op) :=
      (categoricalFibrations_op_iff _).2 (hfib n)
    obtain ⟨hpt, hπ, hdet⟩ :=
      accessibleCatSubcategoryUnconditional.tower hcOp hF hfibOp hmor
    refine ⟨hpt, fun n ↦ hπ n, fun {Z} hZ h ↦ ?_⟩
    simpa only [accessibleCatSubcategoryUnconditional, accessibleCatSubcategory,
      opFunctor.map_comp, Functor.mapCone_π_app] using hdet hZ (opFunctor.map h)
  obj_arrow {X} hX := by
    let e : ((ihom (Δ[1] : SSet.{u + 1})).obj X).op ≅ (ihom (Δ[1] : SSet.{u + 1})).obj X.op :=
      FiniteLimitCompletion.functionSpaceOpIso Δ[1] X ≪≫
        FiniteLimitCompletion.preIso (stdSimplex.opIso.{u + 1} ⦋1⦌).symm X.op
    exact accessibleCatSubcategoryUnconditional.obj_of_iso e.symm
      (accessibleCatSubcategoryUnconditional.obj_arrow hX)
  mor_arrow_iff {X Y} hX hY f := by
    let e : ((ihom (Δ[1] : SSet.{u + 1})).obj Y).op ≅ (ihom (Δ[1] : SSet.{u + 1})).obj Y.op :=
      FiniteLimitCompletion.functionSpaceOpIso Δ[1] Y ≪≫
        FiniteLimitCompletion.preIso (stdSimplex.opIso.{u + 1} ⦋1⦌).symm Y.op
    have hAY : AccessibleFunctorsDefinition.IsAccessible.{u}
        ((ihom (Δ[1] : SSet.{u + 1})).obj Y.op) :=
      accessibleCatSubcategoryUnconditional.obj_arrow hY
    have hAY' : AccessibleFunctorsDefinition.IsAccessible.{u}
        (((ihom (Δ[1] : SSet.{u + 1})).obj Y).op) :=
      accessibleCatSubcategoryUnconditional.obj_of_iso e.symm hAY
    have hcomp : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (opFunctor.map f) ↔
        AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (opFunctor.map f ≫ e.hom) :=
      accessibleCatSubcategoryUnconditional.mor_iff_comp_of_categoricalEquivalence
        e.hom hAY' hAY (categoricalEquivalences.of_isIso e.hom) (opFunctor.map f)
    rw [hcomp, isAccessibleFunctor_arrow_iff hX hY (opFunctor.map f ≫ e.hom)]
    have hstep (i : Fin 2) :
        (opFunctor.map f ≫ e.hom) ≫ arrowEvaluation (stdSimplex.δ i.rev) Y.op =
          opFunctor.map (f ≫ arrowEvaluation (stdSimplex.δ i) Y) := by
      rw [opFunctor.map_comp, arrowEvaluation_op_comm Y i]
      simp only [e, Iso.trans_hom, FiniteLimitCompletion.preIso, Category.assoc]
      rfl
    constructor
    · intro h v
      rcases stdSimplex_zero_hom_one_cases_uncond v with rfl | rfl
      · rw [← hstep 0]; exact h _
      · rw [← hstep 1]; exact h _
    · intro h v
      rcases stdSimplex_zero_hom_one_cases_uncond v with rfl | rfl
      · have := h (stdSimplex.δ 1)
        rwa [← hstep 1] at this
      · have := h (stdSimplex.δ 0)
        rwa [← hstep 0] at this

/-- Opposite of `IntervalCorrespondence.isAssociatedRight_opposite_iff`: a left-associated
functor for `M.opposite` of the form `opFunctor.map g` comes from a right-associated functor `g`
for `M`. -/
private theorem isAssociatedRight_of_opposite_isAssociatedLeft
    {C D : SSet.{u + 1}} (M : IntervalCorrespondence C D) (g : D ⟶ C)
    (hg : M.opposite.IsAssociatedLeft (opFunctor.map g)) :
    M.IsAssociatedRight g := by
  obtain ⟨F, hF⟩ := hg
  let F' : M.opposite.Cylinder (opFunctor.map M.targetInclusion)
      (opFunctor.map (g ≫ M.sourceInclusion)) :=
    ⟨F.hom, F.over,
      by simpa only [IntervalCorrespondence.opposite_sourceInclusion] using F.atSource,
      by simpa only [Functor.map_comp, IntervalCorrespondence.opposite_targetInclusion]
        using F.atTarget⟩
  let G := F'.ofOpposite
  refine ⟨G, fun x ↦ ?_⟩
  have hEdge : IntervalCorrespondence.intervalEdge (opObjEquiv.symm x) ≫ F.hom =
      opEdgeMap (IntervalCorrespondence.intervalEdge x ≫ G.hom) := by
    have h1 := G.opposite_edge (opObjEquiv.symm x)
    rw [Equiv.apply_symm_apply] at h1
    have h2 : G.opposite.hom = F'.hom := IntervalCorrespondence.Cylinder.opposite_ofOpposite F'
    rw [h2] at h1
    exact h1
  have hCoc : IsCocartesianEdge M.opposite.projection
      (opEdgeMap (IntervalCorrespondence.intervalEdge x ≫ G.hom)) := by
    rw [← hEdge]
    exact hF (opObjEquiv.symm x)
  have hCoc' : IsCocartesianEdge (opFunctor.map M.projection)
      (opEdgeMap (IntervalCorrespondence.intervalEdge x ≫ G.hom)) := by
    rw [isCocartesianEdge_iff_hasLift_firstOuterHorn] at hCoc ⊢
    intro n d c sq hinit
    have sq' : CommSq d (horn (0 + n + 2) 0).ι M.opposite.projection
        (c ≫ (stdSimplex.opIso.{u + 1} ⦋1⦌).hom) :=
      ⟨by rw [← Category.assoc, ← sq.w, Category.assoc]; rfl⟩
    obtain ⟨⟨l⟩⟩ := hCoc n sq' hinit
    refine ⟨⟨{ l := l.l, fac_left := l.fac_left, fac_right := ?_ }⟩⟩
    apply (cancel_mono (stdSimplex.opIso.{u + 1} ⦋1⦌).hom).1
    rw [Category.assoc]
    exact l.fac_right
  exact (isCartesianEdge_iff_isCocartesianEdge_op M.projection _).2 hCoc'

/-- Transport `IsAssociatedLeft` across an isomorphism of interval correspondences over `Δ[1]`
that fixes `Δ[1]`. -/
private theorem isAssociatedLeft_of_iso {C D C' D' : SSet.{u + 1}}
    {M : IntervalCorrespondence C D} {N : IntervalCorrespondence C' D'}
    (Φ : M.total ≅ N.total) (hProj : Φ.hom ≫ N.projection = M.projection)
    (φ₀ : C ≅ C') (φ₁ : D ≅ D')
    (hSrc : φ₀.hom ≫ N.sourceInclusion = M.sourceInclusion ≫ Φ.hom)
    (hTgt : φ₁.hom ≫ N.targetInclusion = M.targetInclusion ≫ Φ.hom)
    {f' : C' ⟶ D'} (hf' : N.IsAssociatedLeft f') :
    M.IsAssociatedLeft (φ₀.hom ≫ f' ≫ φ₁.inv) := by
  obtain ⟨F, hF⟩ := hf'
  let H : M.Cylinder M.sourceInclusion ((φ₀.hom ≫ f' ≫ φ₁.inv) ≫ M.targetInclusion) :=
    { hom := (φ₀.hom ▷ Δ[1]) ≫ F.hom ≫ Φ.inv
      over := by
        rw [Category.assoc, Category.assoc, show Φ.inv ≫ M.projection = N.projection by
            rw [← hProj, Iso.inv_hom_id_assoc], F.over, whiskerRight_snd]
      atSource := by
        have hface : IntervalCorrespondence.intervalFace C 0 ≫ (φ₀.hom ▷ Δ[1]) =
            φ₀.hom ≫ IntervalCorrespondence.intervalFace C' 0 := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace, SSet.comp_const]
        rw [← Category.assoc, hface, Category.assoc, ← Category.assoc (IntervalCorrespondence.intervalFace C' 0),
          F.atSource, ← Category.assoc, hSrc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      atTarget := by
        have hface : IntervalCorrespondence.intervalFace C 1 ≫ (φ₀.hom ▷ Δ[1]) =
            φ₀.hom ≫ IntervalCorrespondence.intervalFace C' 1 := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace, SSet.comp_const]
        have hTgtInv : N.targetInclusion ≫ Φ.inv = φ₁.inv ≫ M.targetInclusion := by
          rw [Iso.comp_inv_eq, Category.assoc, ← hTgt, Iso.inv_hom_id_assoc]
        rw [← Category.assoc, hface, Category.assoc, ← Category.assoc (IntervalCorrespondence.intervalFace C' 1),
          F.atTarget, Category.assoc]
        change φ₀.hom ≫ f' ≫ N.targetInclusion ≫ Φ.inv = _
        rw [hTgtInv]
        simp only [Category.assoc] }
  refine ⟨H, fun x ↦ ?_⟩
  have hEdge : IntervalCorrespondence.intervalEdge x ≫ H.hom =
      (IntervalCorrespondence.intervalEdge (φ₀.hom.app (op ⦋0⦌) x) ≫ F.hom) ≫ Φ.inv := by
    have he : IntervalCorrespondence.intervalEdge x ≫ (φ₀.hom ▷ Δ[1]) =
        IntervalCorrespondence.intervalEdge (φ₀.hom.app (op ⦋0⦌) x) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
      · simp [IntervalCorrespondence.intervalEdge]
    dsimp only [H]
    rw [← Category.assoc, he, Category.assoc]
  rw [hEdge]
  have hCoc := hF (φ₀.hom.app (op ⦋0⦌) x)
  rw [isCocartesianEdge_iff_hasLift_firstOuterHorn] at hCoc ⊢
  intro n d c sq hinit
  have sq' : CommSq (d ≫ Φ.hom) (horn (0 + n + 2) 0).ι N.projection c :=
    ⟨by rw [Category.assoc, hProj, sq.w]⟩
  have hinit' : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ (d ≫ Φ.hom) =
      IntervalCorrespondence.intervalEdge (φ₀.hom.app (op ⦋0⦌) x) ≫ F.hom := by
    rw [← Category.assoc, hinit, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  obtain ⟨⟨l⟩⟩ := hCoc n sq' hinit'
  refine ⟨⟨{ l := l.l ≫ Φ.inv, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [← Category.assoc, l.fac_left, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · rw [Category.assoc, show Φ.inv ≫ M.projection = N.projection by
      rw [← hProj, Iso.inv_hom_id_assoc], l.fac_right]

/-- Compatibility of `sectionSpaceOpIso` with `vertexSections` and `sectionVertexEvaluation`. -/
private def vertexSectionsOpIso {X S : SSet.{u + 1}} (p : X ⟶ S) (s : S _⦋0⦌) :
    (vertexSections p s).op ≅ vertexSections (opFunctor.map p) (opObjEquiv.symm s) :=
  let e0 := stdSimplex.opIso.{u + 1} ⦋0⦌
  have h0 : e0.inv ≫ opFunctor.map (yonedaEquiv.symm s) = yonedaEquiv.symm (opObjEquiv.symm s) := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero,
      LeanFormalizations.Quasicategories.opFunctor_map_const_vertex, Iso.inv_hom_id_assoc]
  have h0' : e0.hom ≫ yonedaEquiv.symm (opObjEquiv.symm s) =
      opFunctor.map (yonedaEquiv.symm s) := by
    rw [← h0, Iso.hom_inv_id_assoc]
  sectionSpaceOpIso p (yonedaEquiv.symm s) ≪≫
    { hom := sectionSpaceRestrictTo (opFunctor.map p) e0.inv h0
      inv := sectionSpaceRestrictTo (opFunctor.map p) e0.hom h0'
      hom_inv_id := by
        rw [sectionSpaceRestrictTo_comp]
        exact (sectionSpaceRestrictTo_congr (opFunctor.map p) e0.hom_inv_id _ (Category.id_comp _)).trans
          (sectionSpaceRestrictTo_id _ _ (Category.id_comp _))
      inv_hom_id := by
        rw [sectionSpaceRestrictTo_comp]
        exact (sectionSpaceRestrictTo_congr (opFunctor.map p) e0.inv_hom_id _ (Category.id_comp _)).trans
          (sectionSpaceRestrictTo_id _ _ (Category.id_comp _)) }

private theorem sectionSpaceOpIso_eqToHom {E S B : SSet.{u + 1}} (p : E ⟶ S)
    {b₁ b₂ : B ⟶ S} (hb : b₁ = b₂) :
    opFunctor.map (eqToHom (congrArg (sectionSpace p) hb)) ≫ (sectionSpaceOpIso p b₂).hom =
      (sectionSpaceOpIso p b₁).hom ≫
        eqToHom (congrArg (sectionSpace (opFunctor.map p)) (congrArg opFunctor.map hb)) := by
  subst hb
  simp

private theorem eqToHom_comp_sectionSpaceRestrictTo {E S A B : SSet.{u + 1}} (p : E ⟶ S)
    {g₁ g₂ : B ⟶ S} (hg : g₁ = g₂) (k : A ⟶ B) {g' : A ⟶ S} (h : k ≫ g₂ = g') :
    eqToHom (congrArg (sectionSpace p) hg) ≫ sectionSpaceRestrictTo p k h =
      sectionSpaceRestrictTo p k (by rw [hg, h]) := by
  subst hg
  simp

private theorem sectionVertexEvaluation_op_comm {X S : SSet.{u + 1}} (p : X ⟶ S) (s : S _⦋0⦌) :
    opFunctor.map (sectionVertexEvaluation p (𝟙 S) s) ≫ (vertexSectionsOpIso p s).hom =
      (sectionSpaceOpIso p (𝟙 S)).hom ≫
        eqToHom (congrArg (sectionSpace (opFunctor.map p)) (opFunctor.map_id S)) ≫
        sectionVertexEvaluation (opFunctor.map p) (𝟙 S.op) (opObjEquiv.symm s) := by
  let e0 := stdSimplex.opIso.{u + 1} ⦋0⦌
  have h0 : e0.inv ≫ opFunctor.map (yonedaEquiv.symm s) = yonedaEquiv.symm (opObjEquiv.symm s) := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero,
      LeanFormalizations.Quasicategories.opFunctor_map_const_vertex, Iso.inv_hom_id_assoc]
  have h1 : sectionVertexEvaluation p (𝟙 S) s =
      sectionSpaceRestriction (yonedaEquiv.symm s) p (𝟙 S) ≫
        eqToHom (congrArg (sectionSpace p) (Category.comp_id _)) := by
    rw [sectionVertexEvaluation, sectionSpaceRestrictTo_eq]
  rw [h1, opFunctor.map_comp, Category.assoc]
  dsimp only [vertexSectionsOpIso, Iso.trans_hom]
  rw [← Category.assoc (opFunctor.map (eqToHom _)), sectionSpaceOpIso_eqToHom p (Category.comp_id _),
    ← Category.assoc, ← Category.assoc, sectionSpaceOpIso_restriction, Category.assoc, Category.assoc]
  congr 1
  have hcomp : sectionSpaceRestrictTo (opFunctor.map p) (opFunctor.map (yonedaEquiv.symm s))
        (opFunctor.map_comp (yonedaEquiv.symm s) (𝟙 S)).symm ≫
      eqToHom (congrArg (sectionSpace (opFunctor.map p))
        (congrArg opFunctor.map (Category.comp_id (yonedaEquiv.symm s)))) ≫
      sectionSpaceRestrictTo (opFunctor.map p) e0.inv h0 =
      eqToHom (congrArg (sectionSpace (opFunctor.map p)) (opFunctor.map_id S)) ≫
      sectionSpaceRestrictTo (opFunctor.map p) (yonedaEquiv.symm (opObjEquiv.symm s))
        (yonedaEquiv_symm_comp_vertex (𝟙 S.op) (opObjEquiv.symm s)) := by
    have hL : sectionSpaceRestrictTo (opFunctor.map p) (opFunctor.map (yonedaEquiv.symm s))
          (opFunctor.map_comp (yonedaEquiv.symm s) (𝟙 S)).symm ≫
        eqToHom (congrArg (sectionSpace (opFunctor.map p))
          (congrArg opFunctor.map (Category.comp_id (yonedaEquiv.symm s)))) =
        sectionSpaceRestrictTo (opFunctor.map p) (opFunctor.map (yonedaEquiv.symm s))
          (by rw [← opFunctor.map_comp, Category.comp_id]) := by
      rw [sectionSpaceRestrictTo_eq, Category.assoc, eqToHom_trans]
    rw [← Category.assoc, hL, sectionSpaceRestrictTo_comp,
      eqToHom_comp_sectionSpaceRestrictTo (opFunctor.map p) (opFunctor.map_id S)]
    exact sectionSpaceRestrictTo_congr (opFunctor.map p) h0 _ _
  exact hcomp

/-- [HTT Corollary 5.4.7.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=474)
(printed p. 456), **Cartesian case**, with the literal predicates of HTT Definitions 5.4.2.1 and
5.4.2.5. Let `p : X ⟶ S` be a Cartesian fibration with (1) `S` small, (2) every fiber `X_s`
accessible, and (3) every associated functor `X_{s'} ⟶ X_s` of an edge `e : s ⟶ s'` of `S`
accessible. Then `Map_S(S, X)` is accessible, and a functor from an accessible ∞-category into
`Map_S(S, X)` is accessible if and only if all of its evaluations at vertices of `S` are. -/
def CartesianAccessibleSectionsStatement : Prop :=
  ∀ {X S : SSet.{u + 1}} (p : X ⟶ S), (∀ n : SimplexCategoryᵒᵖ, Small.{u} (S.obj n)) →
    IsCartesianFibration p →
    (∀ s : S _⦋0⦌, AccessibleFunctorsDefinition.IsAccessible.{u} (vertexSections p s)) →
    (∀ (e : (Δ[1] : SSet.{u + 1}) ⟶ S) (F : correspondenceFiber (pullback.snd p e) 1 ⟶
        correspondenceFiber (pullback.snd p e) 0),
      (strictSectionIntervalCorrespondence (pullback.snd p e)).IsAssociatedRight F →
        AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} F) →
    AccessibleFunctorsDefinition.IsAccessible.{u} (sectionSpace p (𝟙 S)) ∧
      ∀ {Z : SSet.{u + 1}}, AccessibleFunctorsDefinition.IsAccessible.{u} Z →
        ∀ f : Z ⟶ sectionSpace p (𝟙 S),
          AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} f ↔
            ∀ s : S _⦋0⦌, AccessibleFunctorsDefinition.IsAccessibleFunctor.{u}
              (f ≫ sectionVertexEvaluation p (𝟙 S) s)

/-- **HTT Corollary 5.4.7.17 (Cartesian case, unconditional).**
Proved by applying HTT Proposition 5.4.7.11 (`LimitClosedCatSubcategory.sectionsIn_of_edges`) to
the opposite subcategory `accessibleCatSubcategoryOp` and the coCartesian fibration
`opFunctor.map p : X.op ⟶ S.op` (HTT Remark 5.4.7.14). -/
theorem cartesianAccessibleSectionsStatement : CartesianAccessibleSectionsStatement.{u} := by
  intro X S p hS hp hfib hF
  let C := accessibleCatSubcategoryOp.{u}
  let q := opFunctor.map p
  have hq : IsCocartesianFibration q := isCocartesianFibration_op_of_isCartesian hp
  have hSop : ∀ n : SimplexCategoryᵒᵖ, Small.{u} (S.op.obj n) := fun n ↦
    small_of_injective (f := (SSet.opObjEquiv (X := S) (n := n) : S.op.obj n → S.obj n))
      SSet.opObjEquiv.injective
  have hfibOp : ∀ s' : S.op _⦋0⦌, C.Obj (vertexSections q s') := fun s' ↦ by
    let s := opObjEquiv s'
    have hs : opObjEquiv.symm s = s' := Equiv.symm_apply_apply _ _
    let e : (vertexSections p s).op.op ≅ (vertexSections q s').op :=
      opFunctor.mapIso (vertexSectionsOpIso p s ≪≫ eqToIso (by rw [hs]))
    exact accessibleCatSubcategoryUnconditional.obj_of_iso
      ((opFunctorCompOpFunctorIso.app (vertexSections p s)).symm ≪≫ e) (hfib s)
  have hlc : IsLocallyCocartesianFibration q :=
    ⟨((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1, fun e ↦
      (isCocartesianFibration_iff_shared _).2
        (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback
          (IsPullback.of_hasPullback q e) ((isCocartesianFibration_iff_shared q).1 hq))⟩
  have hFOp : ∀ (e' : (Δ[1] : SSet.{u + 1}) ⟶ S.op)
      (F' : correspondenceFiber (pullback.snd q e') 0 ⟶
        correspondenceFiber (pullback.snd q e') 1),
      (strictSectionIntervalCorrespondence (pullback.snd q e')).IsAssociatedLeft F' →
        C.Mor F' := by
    intro e' F' hF'
    let ff : opFunctor.{u + 1}.FullyFaithful := SSet.opEquivalence.fullyFaithfulFunctor
    let : opFunctor.{u + 1}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
    let e : (Δ[1] : SSet.{u + 1}) ⟶ S := ff.preimage ((stdSimplex.opIso.{u + 1} ⦋1⦌).hom ≫ e')
    have he : opFunctor.map e = (stdSimplex.opIso.{u + 1} ⦋1⦌).hom ≫ e' := ff.map_preimage _
    let pe := pullback.snd p e
    let qe' := pullback.snd q e'
    let M := strictSectionIntervalCorrespondence pe
    have hpbOp : IsPullback (opFunctor.map (pullback.fst p e))
        (opFunctor.map pe ≫ (stdSimplex.opIso.{u + 1} ⦋1⦌).hom) q e' := by
      refine ((IsPullback.of_hasPullback p e).map opFunctor).of_iso
        (Iso.refl _) (Iso.refl _) (stdSimplex.opIso.{u + 1} ⦋1⦌) (Iso.refl _)
        (by simp) (by simp [pe]) (by simp [q]) ?_
      simpa using he
    let Φ : M.opposite.total ≅ pullback q e' := hpbOp.isoPullback
    have hΦ_proj : Φ.hom ≫ qe' = M.opposite.projection := hpbOp.isoPullback_hom_snd
    let mkFibIso (i : Fin 2) :
        correspondenceFiber M.opposite.projection i ≅ correspondenceFiber qe' i :=
      let pb : IsPullback (pullback.fst M.opposite.projection
            (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ Φ.hom)
          (pullback.snd M.opposite.projection (SSet.const (stdSimplex.obj₀Equiv.symm i)))
          qe' (SSet.const (stdSimplex.obj₀Equiv.symm i)) :=
        (IsPullback.of_hasPullback M.opposite.projection _).of_iso
          (Iso.refl _) Φ (Iso.refl _) (Iso.refl _)
          (by simp) (by simp) (by simp [hΦ_proj]) (by simp)
      pb.isoPullback
    let φ₀ : (correspondenceFiber pe 1).op ≅ correspondenceFiber qe' 0 :=
      IntervalCorrespondence.oppositeFiberIso pe 1 ≪≫ mkFibIso 0
    let φ₁ : (correspondenceFiber pe 0).op ≅ correspondenceFiber qe' 1 :=
      IntervalCorrespondence.oppositeFiberIso pe 0 ≪≫ mkFibIso 1
    have hφ₀_src : φ₀.hom ≫ (strictSectionIntervalCorrespondence qe').sourceInclusion =
        M.opposite.sourceInclusion ≫ Φ.hom := by
      change ((IntervalCorrespondence.oppositeFiberIso pe 1).hom ≫ (mkFibIso 0).hom) ≫
        (𝟙 _ ≫ pullback.fst _ _) = (opFunctor.map (𝟙 _) ≫ (IntervalCorrespondence.oppositeFiberIso pe 1).hom) ≫
          pullback.fst _ _ ≫ Φ.hom
      rw [Category.id_comp, opFunctor.map_id, Category.id_comp, Category.assoc]
      congr 1
      exact IsPullback.isoPullback_hom_fst _
    have hφ₁_tgt : φ₁.hom ≫ (strictSectionIntervalCorrespondence qe').targetInclusion =
        M.opposite.targetInclusion ≫ Φ.hom := by
      change ((IntervalCorrespondence.oppositeFiberIso pe 0).hom ≫ (mkFibIso 1).hom) ≫
        (𝟙 _ ≫ pullback.fst _ _) = (opFunctor.map (𝟙 _) ≫ (IntervalCorrespondence.oppositeFiberIso pe 0).hom) ≫
          pullback.fst _ _ ≫ Φ.hom
      rw [Category.id_comp, opFunctor.map_id, Category.id_comp, Category.assoc]
      congr 1
      exact IsPullback.isoPullback_hom_fst _
    have hG_left : M.opposite.IsAssociatedLeft (φ₀.hom ≫ F' ≫ φ₁.inv) :=
      isAssociatedLeft_of_iso Φ hΦ_proj φ₀ φ₁ hφ₀_src hφ₁_tgt hF'
    let F : correspondenceFiber pe 1 ⟶ correspondenceFiber pe 0 :=
      ff.preimage (φ₀.hom ≫ F' ≫ φ₁.inv)
    have hF_map : opFunctor.map F = φ₀.hom ≫ F' ≫ φ₁.inv := ff.map_preimage _
    have hF_right : M.IsAssociatedRight F :=
      isAssociatedRight_of_opposite_isAssociatedLeft M F (hF_map.symm ▸ hG_left)
    have hF_acc : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} F := hF e F hF_right
    have hF'_eq : opFunctor.map F' =
        (opFunctor.map φ₀.inv ≫ (opFunctorCompOpFunctorIso.app _).hom) ≫ F ≫
          ((opFunctorCompOpFunctorIso.app _).inv ≫ opFunctor.map φ₁.hom) := by
      have h1 : F' = φ₀.inv ≫ opFunctor.map F ≫ φ₁.hom := by
        rw [hF_map, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
          Iso.inv_hom_id_assoc]
      rw [h1, opFunctor.map_comp, opFunctor.map_comp, op_op_map_eq F]
      simp only [Category.assoc]
      rfl
    have hFib1Acc : AccessibleFunctorsDefinition.IsAccessible.{u} (correspondenceFiber pe 1) :=
      hF_acc.1
    have hFib0Q : (correspondenceFiber pe 0).Quasicategory := hF_acc.quasicategory_codomain
    let e0_iso : (correspondenceFiber qe' 0).op ≅ correspondenceFiber pe 1 :=
      opFunctor.mapIso φ₀.symm ≪≫ opFunctorCompOpFunctorIso.app _
    let e1_iso : correspondenceFiber pe 0 ≅ (correspondenceFiber qe' 1).op :=
      (opFunctorCompOpFunctorIso.app _).symm ≪≫ opFunctor.mapIso φ₁
    have hDomAcc : AccessibleFunctorsDefinition.IsAccessible.{u} (correspondenceFiber qe' 0).op :=
      accessibleCatSubcategoryUnconditional.obj_of_iso e0_iso.symm hFib1Acc
    have hCodQ : (correspondenceFiber qe' 1).op.Quasicategory := by
      refine (quasicategory_iff_categoricalFibrations_terminal_from _).2 ?_
      rw [show terminal.from _ = e1_iso.inv ≫ terminal.from _ from Subsingleton.elim _ _]
      exact categoricalFibrations.comp_mem _ _ (categoricalFibrations.of_isIso _)
        ((quasicategory_iff_categoricalFibrations_terminal_from _).1 hFib0Q)
    let : (correspondenceFiber pe 1).Quasicategory := hFib1Acc.quasicategory
    let : (correspondenceFiber qe' 1).op.Quasicategory := hCodQ
    have he0_acc : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} e0_iso.hom :=
      AccessibleFunctorsDefinition.IsAccessibleFunctor.of_categoricalEquivalences
        (categoricalEquivalences.of_isIso _) hDomAcc
    have he1_cont : IsEventuallySmallKappaContinuous.{u + 1, u} e1_iso.hom := by
      let c0 : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
      have hV0 : (correspondenceFiber pe 0) ≅
          vertexSections p ((e.app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)) := by
        have hpb0 : IsPullback (pullback.fst pe c0 ≫ pullback.fst p e) (pullback.snd pe c0)
            p (yonedaEquiv.symm (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) := by
          have hcomp := (IsPullback.of_hasPullback pe c0).paste_horiz
            (IsPullback.of_hasPullback p e)
          have hconst : c0 ≫ e =
              yonedaEquiv.symm (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
            dsimp only [c0]
            rw [← SSet.yonedaEquiv_symm_zero, yonedaEquiv_symm_comp]
          exact hcomp.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
            (by simp) (by simp) (by simp) (by simpa using hconst)
        exact hpb0.isoPullback ≪≫
          (pointSectionSpaceIso p (yonedaEquiv.symm (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))).symm
      have hFib0Acc : AccessibleFunctorsDefinition.IsAccessible.{u} (correspondenceFiber pe 0) :=
        accessibleCatSubcategoryUnconditional.obj_of_iso hV0.symm (hfib _)
      exact (AccessibleFunctorsDefinition.IsAccessibleFunctor.of_categoricalEquivalences
        (categoricalEquivalences.of_isIso _) hFib0Acc).2
    change AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (opFunctor.map F')
    rw [hF'_eq]
    exact (he0_acc.comp hF_acc).comp_eventuallyContinuous he1_cont
  have hedge : ∀ σ : (Δ[1] : SSet.{u + 1}) ⟶ S.op, C.SectionsIn q σ :=
    fun σ ↦ C.sectionsIn_edge hlc hfibOp hFOp σ
  have : ∀ n : SimplexCategoryᵒᵖ, Small.{u} (S.op.obj n) := hSop
  have hSecOp : C.SectionsIn q (𝟙 S.op) :=
    LimitClosedCatSubcategory.sectionsIn_of_edges (C := C)
      (IsCocartesianFibration.categoricalFibrations_of_arbitrary_base hq) hfibOp hedge S.op (𝟙 S.op)
  -- Translate `C.SectionsIn q (𝟙 S.op)` back to `sectionSpace p (𝟙 S)`.
  let eSec : (sectionSpace p (𝟙 S)).op ≅ sectionSpace q (𝟙 S.op) :=
    sectionSpaceOpIso p (𝟙 S) ≪≫ eqToIso (congrArg (sectionSpace q) (opFunctor.map_id S))
  let eSecDouble : sectionSpace p (𝟙 S) ≅ (sectionSpace q (𝟙 S.op)).op :=
    (opFunctorCompOpFunctorIso.app (sectionSpace p (𝟙 S))).symm ≪≫ opFunctor.mapIso eSec
  have hSecAcc : AccessibleFunctorsDefinition.IsAccessible.{u} (sectionSpace p (𝟙 S)) :=
    accessibleCatSubcategoryUnconditional.obj_of_iso eSecDouble.symm hSecOp.1
  refine ⟨hSecAcc, fun {Z} hZ f ↦ ?_⟩
  have hZop : C.Obj Z.op :=
    accessibleCatSubcategoryUnconditional.obj_of_iso
      (opFunctorCompOpFunctorIso.app Z).symm hZ
  have hZopop : AccessibleFunctorsDefinition.IsAccessible.{u} Z.op.op := hZop
  let : ((𝟭 SSet.{u + 1}).obj Z).Quasicategory := hZ.quasicategory
  let : ((opFunctor ⋙ opFunctor).obj Z).Quasicategory := hZopop.quasicategory
  have hMain := hSecOp.2 hZop (opFunctor.map f ≫ eSec.hom)
  -- Helper: precomposing with `(opFunctorCompOpFunctorIso.app Z).hom` preserves/reflects accessibility.
  have hPreZ {W : SSet.{u + 1}} (g : Z ⟶ W) :
      AccessibleFunctorsDefinition.IsAccessibleFunctor.{u}
          ((opFunctorCompOpFunctorIso.app Z).hom ≫ g) ↔
        AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} g := by
    refine ⟨fun h ↦ ?_, fun h ↦
      (AccessibleFunctorsDefinition.IsAccessibleFunctor.of_categoricalEquivalences
        (categoricalEquivalences.of_isIso _) hZopop).comp h⟩
    have := (AccessibleFunctorsDefinition.IsAccessibleFunctor.of_categoricalEquivalences
      (categoricalEquivalences.of_isIso (opFunctorCompOpFunctorIso.app Z).inv) hZ).comp h
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using this
  -- LHS: `C.Mor (opFunctor.map f ≫ eSec.hom) ↔ IsAccessibleFunctor f`.
  have hLHS : C.Mor (opFunctor.map f ≫ eSec.hom) ↔
      AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} f := by
    change AccessibleFunctorsDefinition.IsAccessibleFunctor.{u}
        (opFunctor.map (opFunctor.map f ≫ eSec.hom)) ↔ _
    have heq : opFunctor.map (opFunctor.map f ≫ eSec.hom) =
        (opFunctorCompOpFunctorIso.app Z).hom ≫ f ≫ eSecDouble.hom := by
      rw [opFunctor.map_comp, op_op_map_eq f]
      simp only [eSecDouble, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
    rw [heq, hPreZ (f ≫ eSecDouble.hom)]
    exact (accessibleCatSubcategoryUnconditional.mor_iff_comp_of_categoricalEquivalence
      eSecDouble.hom hSecAcc hSecOp.1 (categoricalEquivalences.of_isIso _) f).symm
  -- RHS: `∀ s', C.Mor ((opFunctor.map f ≫ eSec.hom) ≫ sectionVertexEvaluation q (𝟙 S.op) s')`
  --   `↔ ∀ s, IsAccessibleFunctor (f ≫ sectionVertexEvaluation p (𝟙 S) s)`.
  rw [← hLHS, hMain]
  have hEval (s : S _⦋0⦌) :
      C.Mor ((opFunctor.map f ≫ eSec.hom) ≫
        sectionVertexEvaluation q (𝟙 S.op) (opObjEquiv.symm s)) ↔
      AccessibleFunctorsDefinition.IsAccessibleFunctor.{u}
        (f ≫ sectionVertexEvaluation p (𝟙 S) s) := by
    have hcomm : (opFunctor.map f ≫ eSec.hom) ≫
        sectionVertexEvaluation q (𝟙 S.op) (opObjEquiv.symm s) =
        opFunctor.map (f ≫ sectionVertexEvaluation p (𝟙 S) s) ≫ (vertexSectionsOpIso p s).hom := by
      rw [opFunctor.map_comp, Category.assoc, Category.assoc,
        sectionVertexEvaluation_op_comm p s]
      simp only [eSec, Iso.trans_hom, eqToIso.hom, Category.assoc]
      rfl
    rw [hcomm]
    change AccessibleFunctorsDefinition.IsAccessibleFunctor.{u}
      (opFunctor.map (opFunctor.map (f ≫ sectionVertexEvaluation p (𝟙 S) s) ≫
        (vertexSectionsOpIso p s).hom)) ↔ _
    let eFibDouble : vertexSections p s ≅ (vertexSections q (opObjEquiv.symm s)).op :=
      (opFunctorCompOpFunctorIso.app (vertexSections p s)).symm ≪≫
        opFunctor.mapIso (vertexSectionsOpIso p s)
    have heq : opFunctor.map (opFunctor.map (f ≫ sectionVertexEvaluation p (𝟙 S) s) ≫
        (vertexSectionsOpIso p s).hom) =
        (opFunctorCompOpFunctorIso.app Z).hom ≫
          (f ≫ sectionVertexEvaluation p (𝟙 S) s) ≫ eFibDouble.hom := by
      rw [opFunctor.map_comp, op_op_map_eq (f ≫ sectionVertexEvaluation p (𝟙 S) s)]
      simp only [eFibDouble, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
      rfl
    rw [heq, hPreZ ((f ≫ sectionVertexEvaluation p (𝟙 S) s) ≫ eFibDouble.hom)]
    exact (accessibleCatSubcategoryUnconditional.mor_iff_comp_of_categoricalEquivalence
      eFibDouble.hom (hfib s) (hfibOp (opObjEquiv.symm s))
      (categoricalEquivalences.of_isIso _) _).symm
  constructor
  · intro h s
    exact (hEval s).1 (h (opObjEquiv.symm s))
  · intro h s'
    have hs : opObjEquiv.symm (opObjEquiv s') = s' := Equiv.symm_apply_apply _ _
    rw [← hs]
    exact (hEval (opObjEquiv s')).2 (h (opObjEquiv s'))

/-- **HTT Corollary 5.4.7.17 (complete printed statement, coCartesian and Cartesian cases).** -/
theorem accessibleSections_cocartesian_and_cartesian :
    AccessibleSectionsStatement.{u} ∧ CartesianAccessibleSectionsStatement.{u} :=
  ⟨accessibleSectionsStatement.{u}, cartesianAccessibleSectionsStatement.{u}⟩

/-- **HTT Corollary 5.4.7.17 (coCartesian case, `IsIndAccessible` / strict-fiber form).** -/
theorem isIndAccessible_sectionSpace_of_isCocartesianFibration
    {X S : SSet.{u + 1}} [FunctorToTypes.Small.{u} S] {p : X ⟶ S}
    (hp : IsCocartesianFibration p)
    (hfib : ∀ s : S _⦋0⦌,
      IsIndAccessible.{u} (pullback p (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ S)))
    (hF : ∀ (e : (Δ[1] : SSet.{u + 1}) ⟶ S) (F : correspondenceFiber (pullback.snd p e) 0 ⟶
        correspondenceFiber (pullback.snd p e) 1),
      (strictSectionIntervalCorrespondence (pullback.snd p e)).IsAssociatedLeft F →
        AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} F) :
    IsIndAccessible.{u} (sectionSpace p (𝟙 S)) := by
  have hfib' : ∀ s : S _⦋0⦌,
      AccessibleFunctorsDefinition.IsAccessible.{u} (vertexSections p s) := fun s ↦ by
    have hq : (pullback p (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ S)).Quasicategory := by
      have hpb : categoricalFibrations
          (pullback.snd p (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ S)) :=
        categoricalFibrations.of_isPullback
          (IsPullback.of_hasPullback p (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ S))
          (IsCocartesianFibration.categoricalFibrations_of_arbitrary_base hp)
      refine (quasicategory_iff_categoricalFibrations_terminal_from _).2 ?_
      rw [show terminal.from _ = pullback.snd p _ ≫ terminal.from _ from Subsingleton.elim _ _]
      exact categoricalFibrations.comp_mem _ _ hpb
        ((quasicategory_iff_categoricalFibrations_terminal_from _).1 inferInstance)
    have hAcc : AccessibleFunctorsDefinition.IsAccessible.{u}
        (pullback p (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ S)) :=
      isAccessible_iff_isIndAccessible.2 (hfib s)
    let eIso : vertexSections p s ≅ pullback p (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ S) :=
      pointSectionSpaceIso p (yonedaEquiv.symm s) ≪≫
        eqToIso (congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ S ↦ pullback p g)
          (SSet.yonedaEquiv_symm_zero s))
    exact accessibleCatSubcategoryUnconditional.obj_of_iso eIso.symm hAcc
  have hSec := (accessibleSectionsStatement p (fun n ↦ inferInstance) hp hfib' hF).1
  let : (sectionSpace p (𝟙 S)).Quasicategory := hSec.quasicategory
  exact isAccessible_iff_isIndAccessible.1 hSec

/-- **HTT Corollary 5.4.7.17 (Cartesian case, `IsIndAccessible` / strict-fiber form).** -/
theorem isIndAccessible_sectionSpace_of_isCartesianFibration
    {X S : SSet.{u + 1}} [FunctorToTypes.Small.{u} S] {p : X ⟶ S}
    (hp : IsCartesianFibration p)
    (hfib : ∀ s : S _⦋0⦌,
      IsIndAccessible.{u} (pullback p (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ S)))
    (hF : ∀ (e : (Δ[1] : SSet.{u + 1}) ⟶ S) (F : correspondenceFiber (pullback.snd p e) 1 ⟶
        correspondenceFiber (pullback.snd p e) 0),
      (strictSectionIntervalCorrespondence (pullback.snd p e)).IsAssociatedRight F →
        AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} F) :
    IsIndAccessible.{u} (sectionSpace p (𝟙 S)) := by
  have hfib' : ∀ s : S _⦋0⦌,
      AccessibleFunctorsDefinition.IsAccessible.{u} (vertexSections p s) := fun s ↦ by
    have hq : (pullback p (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ S)).Quasicategory := by
      have hpb : categoricalFibrations
          (pullback.snd p (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ S)) :=
        categoricalFibrations.of_isPullback
          (IsPullback.of_hasPullback p (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ S))
          hp.categoricalFibrations_of_arbitrary_base
      refine (quasicategory_iff_categoricalFibrations_terminal_from _).2 ?_
      rw [show terminal.from _ = pullback.snd p _ ≫ terminal.from _ from Subsingleton.elim _ _]
      exact categoricalFibrations.comp_mem _ _ hpb
        ((quasicategory_iff_categoricalFibrations_terminal_from _).1 inferInstance)
    have hAcc : AccessibleFunctorsDefinition.IsAccessible.{u}
        (pullback p (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ S)) :=
      isAccessible_iff_isIndAccessible.2 (hfib s)
    let eIso : vertexSections p s ≅ pullback p (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ S) :=
      pointSectionSpaceIso p (yonedaEquiv.symm s) ≪≫
        eqToIso (congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ S ↦ pullback p g)
          (SSet.yonedaEquiv_symm_zero s))
    exact accessibleCatSubcategoryUnconditional.obj_of_iso eIso.symm hAcc
  have hSec := (cartesianAccessibleSectionsStatement p (fun n ↦ inferInstance) hp hfib' hF).1
  let : (sectionSpace p (𝟙 S)).Quasicategory := hSec.quasicategory
  exact isAccessible_iff_isIndAccessible.1 hSec

end

end HigherToposTheory
