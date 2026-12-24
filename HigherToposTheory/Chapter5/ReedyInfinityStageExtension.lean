module

public import HigherToposTheory.Chapter1.ReedyStagePushout
public import HigherToposTheory.Chapter5.FactorizationExtensions
import HigherToposTheory.Chapter2.CartesianMappingFibers
import LeanFormalizations.Quasicategories.EquivalenceCoreKanFibration
import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

/-!
# Extending a diagram over one stage of a Reedy category, with values in an ∞-category

Corrected form of [HTT Remark A.2.9.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=856)
(April 9, 2017, printed p. 838). Let `F` be a good filtration of a Reedy category, `β` a stage
with adjoined object `J`, and `X : N(J_{<β}) ⟶ C` a diagram in an ∞-category. Suppose that every
distinguished left or right endomorphism of `J` is the identity.

* Restriction from the ∞-category of extensions of `X` to `N(J_{≤β})` to the ∞-category of
  extensions of the restricted diagram on `N((J_{<β})_{/J}) ⋆ N((J_{<β})_{J/})` across the join
  with the point `J` in the middle is a trivial Kan fibration
  (`trivialKanFibrations_stageExtensionsRestrict`).
* Let `L` be a colimit of `X` over `(J_{<β})_{/J}` and `M` a limit of `X` over `(J_{<β})_{J/}`.
  The ∞-category `C_{L / / M}` of factorizations of the canonical edge `L ⟶ M` is categorically
  equivalent to the ∞-category of extensions of `X` to `N(J_{≤β})`, and the equivalence preserves
  the value at `J` (`exists_categoricalEquivalence_factorizations_stageExtensions`).

The hypothesis on endomorphisms is the one of the corrected Proposition A.2.9.14
([source erratum #2852](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2852)).
Without it an object over the join can have several inequivalent extensions, and it can have none:
`Examples/ReedyInfinityStageExtension.lean` has a diagram of sets for each case. In every case
restriction to the join is an isofibration (`quasicategoryIsofibrations_stageExtensionsRestrict`),
so the objects over the join that come from an extension are closed under equivalence.

No completeness of `C` is assumed beyond the one colimit and the one limit in the statement. The
Reedy category is small in the universe `u` of the simplicial set `C : SSet.{u}`. For an
∞-category `C` in a larger universe, first lift the Reedy category to the universe of `C`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial CategoryTheory.Prod CategoryTheory.Join

universe u

namespace HigherToposTheory.ReedyCategory.GoodFiltration

noncomputable section

variable {J : Type u} [SmallCategory J] {R : ReedyCategory J}
  (F : GoodFiltration R) (β : Set.Iio F.length)

/-- The comparison from the pushout of the restricted joins to the enlarged stage is a
monomorphism. -/
theorem mono_stageComparison : Mono (F.stageComparison β) := by
  have := F.zeroComparison_isIso β
  rw [← F.zeroComparison_comp β]
  infer_instance

/-- If the distinguished endomorphisms of the adjoined object are identities, the comparison from
the pushout of the restricted joins to the enlarged stage is a categorical equivalence. -/
theorem categoricalEquivalences_stageComparison
    (hId : ∀ g : F.Endo β, R.left g ∨ R.right g → g = 𝟙 _) :
    categoricalEquivalences (F.stageComparison β) := by
  have := F.zeroComparison_isIso β
  rw [← F.zeroComparison_comp β]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (ReedyStage.categoricalEquivalence_first_inclusion (F.stringStage_mono β)
      (F.iSup_stringStage β) (fun n ↦ F.categoricalEquivalence_successorInclusion β n hId))

/-- The first restricted join maps the incoming arrows to their domains. -/
theorem inl_lowerJoinMap :
    simplicialJoinInl (F.incomingNerve β) (F.outgoingNerve β) ≫ F.lowerJoinMap β =
      nerveMap (F.incomingMid β) := by
  have h : simplicialJoinInl (F.incomingNerve β) (F.outgoingNerve β) ≫
      (nerveJoinIso _ _).inv = nerveMap (Join.inclLeft (F.Incoming β) (F.Outgoing β)) :=
    LeanFormalizations.Quasicategories.nerveJoinIso_inl _ _
  rw [lowerJoinMap, ← Category.assoc, h]
  rfl

/-- The first restricted join maps the outgoing arrows to their codomains. -/
theorem inr_lowerJoinMap :
    simplicialJoinInr (F.incomingNerve β) (F.outgoingNerve β) ≫ F.lowerJoinMap β =
      nerveMap (F.outgoingMid β) := by
  have h : simplicialJoinInr (F.incomingNerve β) (F.outgoingNerve β) ≫
      (nerveJoinIso _ _).inv = nerveMap (Join.inclRight (F.Incoming β) (F.Outgoing β)) :=
    LeanFormalizations.Quasicategories.nerveJoinIso_inr _ _
  rw [lowerJoinMap, ← Category.assoc, h]
  rfl

/-- The adjoined object as a vertex of the nerve of the enlarged stage. -/
abbrev stageStarVertex : (Δ[0] : SSet.{u}) ⟶ nerve (F.Stage β) :=
  yonedaEquiv.symm (nerveEquiv.symm (F.stageStar β))

/-- The middle point of the second restricted join maps to the adjoined object. -/
theorem point_stageJoinMap :
    (simplicialJoinInr (F.incomingNerve β) (Δ[0] : SSet.{u}) ≫
      simplicialJoinInl (simplicialJoin (F.incomingNerve β) Δ[0]) (F.outgoingNerve β)) ≫
        F.stageJoinMap β = F.stageStarVertex β := by
  have h₁ : simplicialJoinInl (nerve (Join (F.Incoming β) Star.{u})) (F.outgoingNerve β) ≫
      (nerveJoinIso _ _).inv = nerveMap (Join.inclLeft _ (F.Outgoing β)) :=
    LeanFormalizations.Quasicategories.nerveJoinIso_inl _ _
  have h₂ : simplicialJoinInr (F.incomingNerve β) (nerve Star.{u}) ≫
      (nerveJoinIso _ _).inv = nerveMap (Join.inclRight (F.Incoming β) Star.{u}) :=
    LeanFormalizations.Quasicategories.nerveJoinIso_inr _ _
  have h : (simplicialJoinInr (F.incomingNerve β) (Δ[0] : SSet.{u}) ≫
      simplicialJoinInl (simplicialJoin (F.incomingNerve β) Δ[0]) (F.outgoingNerve β)) ≫
        F.stageJoinMap β = (SSet.stdSimplex.isoNerve.{u} 0).hom ≫
          nerveMap (F.starFunctor β) := by
    rw [stageJoinMap, Category.assoc, ← Category.assoc (simplicialJoinInl _ _),
      simplicialJoinInl_naturality, Category.assoc, Category.assoc,
      ← Category.assoc (simplicialJoinInl _ _), h₁,
      ← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality, Category.assoc,
      ← Category.assoc (simplicialJoinInr _ _), h₂]
    rfl
  rw [h]
  apply yonedaEquiv.injective
  refine Eq.trans ?_ (yonedaEquiv.apply_symm_apply _).symm
  apply nerveEquiv.injective
  rfl

variable {C : SSet.{u}}

/-- The simplicial set of extensions of `X : N(J_{<β}) ⟶ C` to `N(J_{≤β})`. -/
abbrev stageExtensions (X : nerve (F.Lower β) ⟶ C) : SSet.{u} :=
  diagramExtensions (nerveMap (F.lowerToStage β)) X

/-- Restriction of the extensions of `X` to `N(J_{≤β})` along the second restricted join. -/
def stageExtensionsRestrict (X : nerve (F.Lower β) ⟶ C) :
    F.stageExtensions β X ⟶
      diagramExtensions (F.insertSimplicialStar β) (F.lowerJoinMap β ≫ X) :=
  diagramExtensionsRestrict (F.stageSquare_comm β).symm X rfl

/-- The value of an extension of `X` at the adjoined object. -/
def stageExtensionsEval (X : nerve (F.Lower β) ⟶ C) : F.stageExtensions β X ⟶ C :=
  diagramExtensionsEval _ X (F.stageStarVertex β)

/-- A vertex of the simplicial set of extensions is a diagram on `N(J_{≤β})`, and its value is the
value of this diagram at the adjoined object. -/
theorem stageExtensionsEval_vertex (X : nerve (F.Lower β) ⟶ C)
    (x : (F.stageExtensions β X) _⦋0⦌) :
    yonedaEquiv.symm x ≫ F.stageExtensionsEval β X =
      F.stageStarVertex β ≫ (diagramExtensionsVertexEquiv _ X x).val :=
  diagramExtensionsEval_vertex _ X _ x

/-- On vertices, restriction to the join precomposes a diagram on `N(J_{≤β})` with
`stageJoinMap`. -/
theorem stageExtensionsRestrict_vertex (X : nerve (F.Lower β) ⟶ C)
    (x : (F.stageExtensions β X) _⦋0⦌) :
    (diagramExtensionsVertexEquiv _ _ ((F.stageExtensionsRestrict β X).app _ x)).val =
      F.stageJoinMap β ≫ (diagramExtensionsVertexEquiv _ X x).val :=
  diagramExtensionsVertexEquiv_restrict _ X rfl x

/-- Restriction to the join preserves the value at the adjoined object. -/
theorem stageExtensionsRestrict_eval (X : nerve (F.Lower β) ⟶ C) :
    F.stageExtensionsRestrict β X ≫ diagramExtensionsEval _ _
        (simplicialJoinInr (F.incomingNerve β) Δ[0] ≫
          simplicialJoinInl (simplicialJoin (F.incomingNerve β) Δ[0]) (F.outgoingNerve β)) =
      F.stageExtensionsEval β X := by
  rw [stageExtensionsRestrict, diagramExtensionsRestrict_eval, point_stageJoinMap]
  rfl

private theorem mono_insertSimplicialStar : Mono (F.insertSimplicialStar β) := by
  have : Mono (simplicialJoinInl (F.incomingNerve β) (Δ[0] : SSet.{u})) :=
    LeanFormalizations.Quasicategories.mono_inl _ _
  exact LeanFormalizations.Quasicategories.simplicialJoin_map_mono _ _

private theorem mono_nerveMap_lowerToStage : Mono (nerveMap (F.lowerToStage β)) := by
  have := F.mono_insertSimplicialStar β
  have := F.mono_stageComparison β
  have : Mono (pushout.inl (F.lowerJoinMap β) (F.insertSimplicialStar β)) :=
    (MorphismProperty.monomorphisms SSet.{u}).of_isPushout
      (IsPushout.of_hasPushout _ _) (inferInstance : Mono (F.insertSimplicialStar β))
  have h : pushout.inl _ _ ≫ F.stageComparison β = nerveMap (F.lowerToStage β) :=
    pushout.inl_desc _ _ _
  rw [← h]
  infer_instance

/-- The extensions of a diagram in an ∞-category over one Reedy stage form an ∞-category. -/
theorem quasicategory_stageExtensions [C.Quasicategory] (X : nerve (F.Lower β) ⟶ C) :
    (F.stageExtensions β X).Quasicategory := by
  have := F.mono_nerveMap_lowerToStage β
  exact quasicategory_diagramExtensions _ X

/-- The extensions over the join of a diagram in an ∞-category form an ∞-category. -/
theorem quasicategory_joinExtensions [C.Quasicategory] (Y : F.joinWithoutStar β ⟶ C) :
    (diagramExtensions (F.insertSimplicialStar β) Y).Quasicategory := by
  have := F.mono_insertSimplicialStar β
  exact quasicategory_diagramExtensions _ Y

private theorem desc_stageSquare :
    pushout.desc (F.stageJoinMap β) (nerveMap (F.lowerToStage β)) (F.stageSquare_comm β).symm =
      (pushoutSymmetry (F.insertSimplicialStar β) (F.lowerJoinMap β)).hom ≫
        F.stageComparison β := by
  apply pushout.hom_ext <;> simp [stageComparison]

/-- For every good filtration, without a hypothesis on endomorphisms, restriction from the
extensions of `X` over the stage to the extensions over the join is an isofibration. -/
theorem quasicategoryIsofibrations_stageExtensionsRestrict [C.Quasicategory]
    (X : nerve (F.Lower β) ⟶ C) :
    quasicategoryIsofibrations (F.stageExtensionsRestrict β X) := by
  have := F.mono_stageComparison β
  refine quasicategoryIsofibrations_diagramExtensionsRestrict _ ?_ X rfl
  rw [desc_stageSquare]
  infer_instance

open LeanFormalizations.Quasicategories in
/-- An extension over the join that is equivalent to the restriction of an extension over the
stage is itself such a restriction. -/
theorem exists_stageExtensionsRestrict_eq_of_invStruct [C.Quasicategory]
    (X : nerve (F.Lower β) ⟶ C) (x : (F.stageExtensions β X) _⦋0⦌)
    {y : (diagramExtensions (F.insertSimplicialStar β) (F.lowerJoinMap β ≫ X)) _⦋0⦌}
    (e : Edge ((F.stageExtensionsRestrict β X).app _ x) y) (he : Nonempty e.InvStruct) :
    ∃ x', (F.stageExtensionsRestrict β X).app _ x' = y := by
  have := F.quasicategory_joinExtensions β (F.lowerJoinMap β ≫ X)
  obtain ⟨l, -, hl, -⟩ :=
    ((quasicategoryIsofibrations_iff_innerFibration_and_liftsEquivalenceEdges _).1
      (F.quasicategoryIsofibrations_stageExtensionsRestrict β X)).2 (yonedaEquiv.symm x)
      (yonedaEquiv.symm e.edge) (by rw [Edge.δ_one_yonedaEquiv_symm, yonedaEquiv_symm_comp])
      (he.map fun s ↦ s.ofEq (yonedaEquiv.apply_symm_apply _).symm)
  refine ⟨yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ l), ?_⟩
  rw [← yonedaEquiv_comp, Category.assoc, hl, Edge.δ_zero_yonedaEquiv_symm,
    Equiv.apply_symm_apply]

/-- **Corrected HTT Remark A.2.9.16, first part.** If the distinguished endomorphisms of the
adjoined object are identities, restriction from the extensions of `X` over the stage to the
extensions of the restricted diagram over the join is a trivial Kan fibration. -/
theorem trivialKanFibrations_stageExtensionsRestrict [C.Quasicategory]
    (hId : ∀ g : F.Endo β, R.left g ∨ R.right g → g = 𝟙 _) (X : nerve (F.Lower β) ⟶ C) :
    trivialKanFibrations (F.stageExtensionsRestrict β X) := by
  have := F.mono_insertSimplicialStar β
  have := F.mono_nerveMap_lowerToStage β
  have hm := F.mono_stageComparison β
  refine trivialKanFibrations_diagramExtensionsRestrict _ ?_ ?_ X rfl
  · rw [desc_stageSquare]
    exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (F.categoricalEquivalences_stageComparison β hId)
  · rw [desc_stageSquare]
    infer_instance

private theorem exists_lift_categoricalEquivalences {T X S : SSet.{u}} {p : X ⟶ S}
    (hp : trivialKanFibrations p) {g : T ⟶ S} (hg : categoricalEquivalences g) :
    ∃ l : T ⟶ X, categoricalEquivalences l ∧ l ≫ p = g := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hp
  have := hp (initial.to T) (inferInstanceAs (Mono (initial.to T)))
  have sq : CommSq (initial.to X) (initial.to T) p g := ⟨initial.hom_ext _ _⟩
  exact ⟨sq.lift, categoricalEquivalences.of_postcomp _ _
    (SSet.categoricalEquivalence_of_rlp_monomorphisms hp) (sq.fac_right.symm ▸ hg), sq.fac_right⟩

/-- **Corrected HTT Remark A.2.9.16.** Let `X : N(J_{<β}) ⟶ C` be a diagram in an ∞-category and
suppose that the distinguished endomorphisms of the adjoined object `J` are identities. Let `ℓ`
be a colimit diagram of `X` over `(J_{<β})_{/J}` with vertex `L`, and `m` a limit diagram of `X`
over `(J_{<β})_{J/}` with vertex `M`. There is a diagram `Z` that glues `X`, `ℓ` and `m`, and for
each such `Z` there is a categorical equivalence from the ∞-category `C_{L / / M}` of
factorizations of the canonical edge `L ⟶ M` to the ∞-category of extensions of `X` to
`N(J_{≤β})`. The value of the extension at `J` is the middle object of the factorization. -/
theorem exists_categoricalEquivalence_factorizations_stageExtensions [C.Quasicategory]
    (hId : ∀ g : F.Endo β, R.left g ∨ R.right g → g = 𝟙 _) (X : nerve (F.Lower β) ⟶ C)
    (ℓ : simplicialJoin (F.incomingNerve β) (Δ[0] : SSet.{u}) ⟶ C)
    (hℓ : simplicialJoinInl _ _ ≫ ℓ = nerveMap (F.incomingMid β) ≫ X) (cℓ : IsColimitDiagram ℓ)
    (m : simplicialJoin (Δ[0] : SSet.{u}) (F.outgoingNerve β) ⟶ C)
    (hm : simplicialJoinInr _ _ ≫ m = nerveMap (F.outgoingMid β) ≫ X) (cm : IsLimitDiagram m) :
    (∃ Z, IsLatchingMatchingDiagram (F.lowerJoinMap β ≫ X) ℓ m Z) ∧
      ∀ Z, IsLatchingMatchingDiagram (F.lowerJoinMap β ≫ X) ℓ m Z →
        ∃ Φ : twoSidedSlice (latchingMatchingEdge Z) ⟶ F.stageExtensions β X,
          categoricalEquivalences Φ ∧
            Φ ≫ F.stageExtensionsEval β X =
              twoSidedSliceProjection (latchingMatchingEdge Z) := by
  refine ⟨exists_isLatchingMatchingDiagram _ ℓ (by rw [hℓ, ← inl_lowerJoinMap, Category.assoc])
    cℓ m (by rw [hm, ← inr_lowerJoinMap, Category.assoc]) cm, fun Z hZ ↦ ?_⟩
  obtain ⟨Ψ, hΨ, eΨ⟩ := hZ.exists_categoricalEquivalence_extensions cℓ cm
  have ht := F.trivialKanFibrations_stageExtensionsRestrict β hId X
  let Ψ' : twoSidedSlice (latchingMatchingEdge Z) ⟶
    diagramExtensions (F.insertSimplicialStar β) (F.lowerJoinMap β ≫ X) := Ψ
  obtain ⟨Φ, hΦ, eΦ⟩ := exists_lift_categoricalEquivalences ht (g := Ψ') hΨ
  refine ⟨Φ, hΦ, ?_⟩
  rw [← stageExtensionsRestrict_eval, ← Category.assoc, eΦ]
  exact eΨ

end

end HigherToposTheory.ReedyCategory.GoodFiltration
