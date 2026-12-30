module

public import HigherToposTheory.Chapter4.StrictEnrichedDiagramRestriction
public import HigherToposTheory.Chapter1.SimplicialModelCriterion
public import HigherToposTheory.Chapter1.EnrichedDiagramModelCompatibility
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import Mathlib.CategoryTheory.Presentable.IsCardinalFiltered
import HigherToposTheory.Chapter1.EnrichedDiagramPresentable
import HigherToposTheory.Chapter1.KanComplexes
import LeanFormalizations.Quasicategories.SimplicialNerve.Quasicategory
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Bifibrant objects in the strict diagram comparison

This module identifies the restrictions of the two full enriched categories
used in HTT Proposition 4.2.4.4. It uses the actual model structures on the
ambient and strict diagram categories. The point-set comparison needs the
objectwise cofibrancy and fibrancy of the projectively bifibrant diagrams.
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open HigherToposTheory.EnrichedFunctorCategory
open scoped Simplicial

universe s a h i w

set_option autoImplicit false

namespace HigherToposTheory

variable {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory SSet.{s} A]

/-- In a simplicial model category, the actual enriched hom from a cofibrant object to a
fibrant object is a Kan complex. -/
theorem SimplicialTensorCotensor.kanComplex_hom [ModelCategory A] (T : SimplicialTensorCotensor (C := A))
    (hT : T.IsModelCompatible) (X Y : A) [IsCofibrant X] [IsFibrant Y] :
    (X ⟶[SSet.{s}] Y).KanComplex := by
  apply (kanComplex_iff_hornFilling _).2
  intro n i f
  let j := (SSet.horn (n + 1) i : (Δ[n + 1] : SSet.{s}).Subcomplex).ι
  let R := (eHomFunctor SSet.{s} A).obj (op X)
  let p := terminal.from Y
  let : R.IsRightAdjoint := (T.tensorHom.adj X).isRightAdjoint
  let hterm : IsTerminal (R.obj (⊤_ A)) := IsTerminal.isTerminalObj R _ terminalIsTerminal
  have h := T.trivialCofibration_tensorAnodyne hT.1 X
    (T.weakEquivalence_simplexProjection hT X) j (anodyneExtensions.horn_ι i)
  have ⟨hi, hw⟩ := (mem_trivialCofibrations_iff _).1 h
  have hp : HasLiftingProperty j (R.map p) :=
    (Adjunction.hasLiftingProperty_iff (T.tensorHom.adj X) j p).1 (ModelCategory.cm4a _ _)
  let sq : CommSq f j (R.map p) (hterm.from _) := ⟨hterm.hom_ext _ _⟩
  let : sq.HasLift := hp.sq_hasLift sq
  exact ⟨sq.lift, sq.fac_left⟩

namespace StrictSimplicialDiagrams

variable (C : SmallSimplicialCategory.{s}) (U : ObjectProperty A)

/-- The full object predicate for `U°`, with bifibrancy in the original model category. -/
def bifibrantObjects [ModelCategory A] : ObjectProperty A :=
  fun X ↦ U X ∧ IsCofibrant X ∧ IsFibrant X

/-- The full object predicate for `(U^C)°`, with bifibrancy in the original
model category of strict diagrams. -/
def bifibrantDiagrams [ModelCategory (EnrichedFunctorCategory SSet.{s} C A)] :
    ObjectProperty (EnrichedFunctorCategory SSet.{s} C A) :=
  fun F ↦ (∀ X : C, U (F.toEnrichedFunctor.obj X)) ∧ IsCofibrant F ∧ IsFibrant F

variable [ModelCategory (EnrichedFunctorCategory SSet.{s} C A)]

/-- The original strict diagram homs between projectively bifibrant objects are
Kan when the projective structure has the simplicial tensor axiom. -/
theorem bifibrantDiagrams_kanComplex
    (T : SimplicialTensorCotensor.{s} (C := EnrichedFunctorCategory SSet.{s} C A))
    (hT : T.IsModelCompatible) (F G : (bifibrantDiagrams C U).FullSubcategory) :
    (F ⟶[SSet.{s}] G).KanComplex := by
  let : IsCofibrant F.obj := F.property.2.1
  let : IsFibrant G.obj := G.property.2.2
  exact T.kanComplex_hom hT F.obj G.obj

/-- The coherent nerve of the original bifibrant diagrams is a quasicategory
under the simplicial model axiom for the diagram structure. -/
theorem bifibrantDiagramNerve_quasicategory
    (T : SimplicialTensorCotensor.{s} (C := EnrichedFunctorCategory SSet.{s} C A))
    (hT : T.IsModelCompatible) :
    (enrichedNerve (bifibrantDiagrams C U).FullSubcategory).Quasicategory := by
  let : ∀ F G : ForgetEnrichment SSet.{s} (bifibrantDiagrams C U).FullSubcategory, (F ⟶[SSet.{s}] G).KanComplex :=
    bifibrantDiagrams_kanComplex C U T hT
  exact SimplicialNerve.quasicategory _

variable [ModelCategory A]

/-- The coherent nerve of the ambient bifibrant objects in `U` is a quasicategory. -/
theorem bifibrantObjectNerve_quasicategory
    (T : SimplicialTensorCotensor.{s} (C := A)) (hT : T.IsModelCompatible) :
    (enrichedNerve (bifibrantObjects U).FullSubcategory).Quasicategory := by
  let : ∀ X Y : ForgetEnrichment SSet.{s} (bifibrantObjects U).FullSubcategory, (X ⟶[SSet.{s}] Y).KanComplex :=
    fun X Y ↦ by
      let : IsCofibrant X.obj := X.property.2.1
      let : IsFibrant Y.obj := Y.property.2.2
      exact T.kanComplex_hom hT X.obj Y.obj
  exact SimplicialNerve.quasicategory _

/-- Evaluation preserves bifibrancy when it preserves initial and terminal objects
and takes the two diagram map classes to their ambient counterparts. -/
theorem bifibrant_evaluation
    (F : EnrichedFunctorCategory SSet.{s} C A) (hF : IsCofibrant F) (kF : IsFibrant F)
    (X : C) [PreservesColimitsOfShape (Discrete PEmpty.{1}) (evaluation (V := SSet.{s}) (A := A) X)]
    [PreservesLimitsOfShape (Discrete PEmpty.{1}) (evaluation (V := SSet.{s}) (A := A) X)]
    (hcof : (cofibrations (EnrichedFunctorCategory SSet.{s} C A)) ≤
      (cofibrations A).inverseImage (evaluation (V := SSet.{s}) X))
    (hfib : (fibrations (EnrichedFunctorCategory SSet.{s} C A)) ≤
      (fibrations A).inverseImage (evaluation (V := SSet.{s}) X)) :
    IsCofibrant (F.toEnrichedFunctor.obj X) ∧ IsFibrant (F.toEnrichedFunctor.obj X) := by
  let E : EnrichedFunctorCategory SSet.{s} C A ⥤ A := evaluation X
  exact ⟨(isCofibrant_iff_of_isInitial (E.map (initial.to F))
      (IsInitial.isInitialObj E _ initialIsInitial)).2
      ((cofibration_iff _).2 (hcof _ ((cofibration_iff _).1 hF))),
    (isFibrant_iff_of_isTerminal (E.map (terminal.from F))
      (IsTerminal.isTerminalObj E _ terminalIsTerminal)).2
      ((fibration_iff _).2 (hfib _ ((fibration_iff _).1 kF)))⟩

omit [ModelCategory A] in
theorem bifibrantDiagrams_mono {V : ObjectProperty A} (h : U ≤ V) :
    bifibrantDiagrams C U ≤ bifibrantDiagrams C V :=
  fun _ hf ↦ ⟨fun x ↦ h _ (hf.1 x), hf.2⟩

omit [ModelCategory A] in
/-- In a cardinal-filtered cover of the ambient objects, each simplex of
bifibrant diagrams is supported on a single stage. The stage uses the same
projective model and the same enriched hom maps as the original diagram. -/
theorem exists_bifibrantDiagramSimplex_at_stage {I : Type i} [Preorder I]
    {κ : Cardinal.{w}} [Fact κ.IsRegular] [IsCardinalFiltered I κ]
    (hC : HasCardinalLT C κ) (V : I → ObjectProperty A) (hV : Monotone V)
    (hVU : ∀ i, V i ≤ U) (hcover : ∀ X, U X → ∃ i, V i X)
    (n : SimplexCategoryᵒᵖ)
    (σ : (enrichedNerve (bifibrantDiagrams C U).FullSubcategory).obj n) :
    ∃ (i : I) (τ : (enrichedNerve (bifibrantDiagrams C (V i)).FullSubcategory).obj n),
      (fullInclusionNerve (bifibrantDiagrams_mono C (V i) (hVU i))).app n τ = σ := by
  let J := SimplicialThickening (ULift.{s} (Fin (n.unop.len + 1)))
  change EnrichedFunctor SSet.{s} J (bifibrantDiagrams C U).FullSubcategory at σ
  let X (p : J × C) := (σ.obj p.1).obj.toEnrichedFunctor.obj p.2
  have hx (p : J × C) : ∃ i, V i (X p) := hcover _ ((σ.obj p.1).property.1 p.2)
  choose j hj using hx
  have hκ : Cardinal.aleph0 ≤ κ := Cardinal.IsRegular.aleph0_le Fact.out
  let : Finite J := Finite.of_injective SimplicialThickening.as (by
    rintro ⟨a⟩ ⟨b⟩ h
    exact congrArg SimplicialThickening.mk h)
  have hsize : HasCardinalLT (J × C) κ :=
    hasCardinalLT_prod hκ (hasCardinalLT_of_finite J κ hκ) hC
  let i := IsCardinalFiltered.max j hsize
  have hσ (p : J) : bifibrantDiagrams C (V i) (σ.obj p).obj :=
    ⟨fun x ↦ hV (leOfHom (IsCardinalFiltered.toMax j hsize (p, x))) (X (p, x)) (hj (p, x)),
      (σ.obj p).property.2⟩
  exact ⟨i, fullLift σ hσ, fullLift_comp_fullInclusion _ σ hσ⟩

omit [EnrichedOrdinaryCategory SSet.{s} A] in
theorem bifibrantObjects_mono {V : ObjectProperty A} (h : U ≤ V) :
    bifibrantObjects U ≤ bifibrantObjects V :=
  fun _ hx ↦ ⟨h _ hx.1, hx.2⟩

/-- A map into the original nerve of bifibrant objects is supported on a
single stage of a cardinal-filtered cover when its vertex set is small
relative to the cover's bound. In particular this applies to the uncurried
simplices on the target side of the restriction. -/
theorem exists_bifibrantObjectNerve_map_at_stage {I : Type i} [Preorder I]
    {κ : Cardinal.{w}} [Fact κ.IsRegular] [IsCardinalFiltered I κ]
    (V : I → ObjectProperty A) (hV : Monotone V) (hVU : ∀ i, V i ≤ U)
    (hcover : ∀ X, U X → ∃ i, V i X)
    {K : SSet.{max a s}} (hK : HasCardinalLT (K.obj (op ⦋0⦌)) κ)
    (f : K ⟶ enrichedNerve (bifibrantObjects U).FullSubcategory) :
    ∃ (i : I) (g : K ⟶ enrichedNerve (bifibrantObjects (V i)).FullSubcategory),
      g ≫ fullInclusionNerve (bifibrantObjects_mono (V i) (hVU i)) = f := by
  let X (x : K.obj (op ⦋0⦌)) := (f.app _ x).obj (SimplicialThickening.mk (ULift.up 0))
  have hx (x : K.obj (op ⦋0⦌)) : ∃ i, V i (X x).obj := hcover _ (X x).property.1
  choose j hj using hx
  let i := IsCardinalFiltered.max j hK
  refine ⟨i, exists_factor_through_fullInclusionNerve (bifibrantObjects_mono (V i) (hVU i)) f ?_⟩
  intro x
  exact ⟨hV (leOfHom (IsCardinalFiltered.toMax j hK x)) (X x).obj (hj x), (X x).property.2⟩

/-- Restriction on the actual full bifibrant subcategories. The evaluation hypothesis is
the pointwise bifibrancy assertion of the enriched projective model structure. -/
noncomputable def bifibrantRestriction
    (hEval : ∀ (F : EnrichedFunctorCategory SSet.{s} C A),
      IsCofibrant F → IsFibrant F → ∀ X : C,
        IsCofibrant (F.toEnrichedFunctor.obj X) ∧ IsFibrant (F.toEnrichedFunctor.obj X))
    {S : SSet.{s}} (u : coherentRealization.obj S ⟶ C) :
    enrichedNerve (bifibrantDiagrams C U).FullSubcategory ⟶
      functorSimplicialSet (SSet.uliftFunctor.{a, s}.obj S)
        (enrichedNerve (bifibrantObjects U).FullSubcategory) :=
  restriction C (bifibrantDiagrams C U) (bifibrantObjects U)
    (fun F X ↦ ⟨F.property.1 X, hEval F.obj F.property.2.1 F.property.2.2 X⟩) u

end StrictSimplicialDiagrams

attribute [local instance] kanQuillenModelCategory

open scoped SSet.modelCategoryQuillen

/-- The enriched tensor model axiom makes mapping spaces from cofibrant
objects to fibrant objects Kan for the Book's Kan–Quillen structure. -/
theorem EnrichedTensors.kanComplex_hom [ModelCategory A] (T : EnrichedTensors SSet.{s} A)
    (R : EnrichedCotensors SSet.{s} A) (hT : T.IsModelCompatible)
    (X Y : A) [IsCofibrant X] [IsFibrant Y] : (X ⟶[SSet.{s}] Y).KanComplex := by
  apply (kanComplex_iff_hornFilling _).2
  intro n i f
  let j := (SSet.horn (n + 1) i : (Δ[n + 1] : SSet.{s}).Subcomplex).ι
  let k := initial.to X
  let (K : SSet.{s}) : (T.tensorBifunctor.flip.obj K).IsLeftAdjoint :=
    (R.tensorCotensorAdjunction T K).isLeftAdjoint
  let P := Functor.PushoutObjObj.ofIsInitialLeft T.tensorBifunctor k j initialIsInitial
  have hj : trivialCofibrations SSet.{s} j :=
    (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences j).1
      (anodyneExtensions.horn_ι i)
  have ht : trivialCofibrations A ((T.tensorParameter X).map j) :=
    ⟨(hT k j P (mem_cofibrations k) hj.1).1, (hT k j P (mem_cofibrations k) hj.1).2 (Or.inr hj.2)⟩
  let adj := T.tensorParameterAdjunction X
  let F := eCoyoneda SSet.{s} X
  let p := terminal.from Y
  let : F.IsRightAdjoint := adj.isRightAdjoint
  let hterm : IsTerminal (F.obj (⊤_ A)) := IsTerminal.isTerminalObj F _ terminalIsTerminal
  have hp : HasLiftingProperty j (F.map p) :=
    (Adjunction.hasLiftingProperty_iff adj j p).1
      (hasLiftingProperty_of_wfs (W₁ := trivialCofibrations A) _ _ ht (mem_fibrations p))
  let sq : CommSq f j (F.map p) (hterm.from _) := ⟨hterm.hom_ext _ _⟩
  let : sq.HasLift := hp.sq_hasLift sq
  exact ⟨sq.lift, sq.fac_left⟩

namespace StrictSimplicialDiagrams

noncomputable section

variable (C : SmallSimplicialCategory.{s}) [ModelCategory A]
  (T : EnrichedTensors SSet.{s} A) (R : EnrichedCotensors SSet.{s} A)

local notation "D" => EnrichedFunctorCategory SSet C A

/-- The projective structure on actual enriched diagrams, with its evaluated
classes and the simplicial axiom for the pointwise tensor. -/
structure ProjectiveModel where
  model : ModelCategory D
  cofibrations_le : letI := model
    cofibrations D ≤ componentwise (cofibrations A)
  fibrations_eq : letI := model
    fibrations D = EnrichedFunctorCategory.projectiveFibrations
  weakEquivalences_eq : letI := model
    weakEquivalences D = EnrichedFunctorCategory.diagramWeakEquivalences
  compatible : letI := model
    (diagramTensors (C := C) T).IsModelCompatible

private theorem freeEvaluation_cofibration (hT : T.IsModelCompatible)
    (x y : C) {X Y : A} (f : X ⟶ Y) (hf : cofibrations A f) :
    cofibrations A (component ((T.freeEvaluation x).map f) y) := by
  rw [T.freeEvaluation_map_component]
  let (Z : A) : (T.tensorBifunctor.obj Z).IsLeftAdjoint :=
    (T.tensorParameterAdjunction Z).isLeftAdjoint
  let j := initial.to (x ⟶[SSet.{s}] y)
  let P := Functor.PushoutObjObj.ofIsInitialRight T.tensorBifunctor f j initialIsInitial
  have : Cofibration j := (SSet.modelCategoryQuillen.cofibration_iff j).2 (by infer_instance)
  have hj : cofibrations SSet.{s} j := mem_cofibrations j
  exact (hT f j P hf hj).1

variable [IsLocallyPresentable.{s} A] in
/-- Assemble the enriched projective structure from the ambient combinatorial
model data and the original tensor and cotensor. -/
def projectiveModel (hT : T.IsModelCompatible)
    (I J : MorphismProperty A) [IsSmall.{s} I] [IsSmall.{s} J]
    (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A) :
    ProjectiveModel C T := Classical.choice (by
  have hV (K : SSet.{s}) : IsCofibrant K :=
    (SSet.modelCategoryQuillen.cofibration_iff _).2 (by infer_instance)
  obtain ⟨M, _, _, hweak, hfib, hcof, _⟩ :=
    exists_projectiveEnrichedDiagramModel (C := C) T R hV hT I J hI hJ
  let := M
  refine ⟨⟨M, ?_, hfib, hweak, diagramTensors_isModelCompatible_projective T R hT hfib hweak⟩⟩
  have hsat : IsWeaklySaturated.{s} (cofibrations A) := by
    rw [← trivialFibrations_llp]
    infer_instance
  let := componentwise_isWeaklySaturated (C := C) R (cofibrations A)
  rw [hcof]
  apply weakSaturation_le
  intro F G f hf
  obtain ⟨⟨x, g⟩⟩ := hf
  intro y
  apply freeEvaluation_cofibration C T hT x y
  rw [← trivialFibrations_llp, ← hI]
  exact le_llp_rlp I _ g.property)

include R in
/-- Evaluation in the constructed projective model preserves bifibrancy,
using pointwise finite limits and colimits. -/
theorem ProjectiveModel.bifibrant_evaluation (M : ProjectiveModel C T) :
    letI := M.model
    ∀ (F : D), IsCofibrant F → IsFibrant F → ∀ X : C,
      IsCofibrant (F.toEnrichedFunctor.obj X) ∧ IsFibrant (F.toEnrichedFunctor.obj X) := by
  let := M.model
  intro F hF kF X
  let (B : A) : (eCoyoneda SSet.{s} B).IsRightAdjoint := (T.tensorParameterAdjunction B).isRightAdjoint
  let : Enriched.HasConicalLimitsOfShape (Discrete PEmpty.{1}) SSet.{s} A := ⟨fun _ ↦ {}⟩
  let := evaluation_preservesLimitsOfShape (V := SSet.{s}) (A := A) (J := Discrete PEmpty.{1}) X
  let (B : A) : ((eHomFunctor SSet.{s} A).flip.obj B).IsRightAdjoint :=
    (R.cotensorParameterAdjunction B).isRightAdjoint
  let := evaluation_preservesColimitsOfShape (V := SSet.{s}) (A := A) (J := Discrete PEmpty.{1}) X
  apply StrictSimplicialDiagrams.bifibrant_evaluation C F hF kF X
  · intro G H f hf
    exact M.cofibrations_le f hf X
  · intro G H f hf
    rw [M.fibrations_eq] at hf
    exact hf X

/-- Restrict actual projectively bifibrant diagrams along the supplied coherent
realization map. Evaluation uses the pointwise tensor model on those diagrams. -/
def projectiveBifibrantRestriction (M : ProjectiveModel C T) (U : ObjectProperty A)
    {S : SSet.{s}} (u : coherentRealization.obj S ⟶ C) :
    letI := M.model
    enrichedNerve (bifibrantDiagrams C U).FullSubcategory ⟶
      functorSimplicialSet (SSet.uliftFunctor.{a, s}.obj S)
        (enrichedNerve (bifibrantObjects U).FullSubcategory) :=
  letI := M.model
  bifibrantRestriction C U (ProjectiveModel.bifibrant_evaluation C T R M) u

include R in
/-- The source of projective restriction is a quasicategory in the original
diagram enrichment. -/
theorem ProjectiveModel.bifibrantDiagramNerve_quasicategory (M : ProjectiveModel C T)
    (U : ObjectProperty A) :
    letI := M.model
    (enrichedNerve (bifibrantDiagrams C U).FullSubcategory).Quasicategory := by
  let := M.model
  let (F G : ForgetEnrichment SSet.{s} (bifibrantDiagrams C U).FullSubcategory) :
      (F ⟶[SSet.{s}] G).KanComplex := by
    let := F.property.2.1
    let := G.property.2.2
    exact (diagramTensors T).kanComplex_hom (diagramCotensors R) M.compatible F.obj G.obj
  exact SimplicialNerve.quasicategory _

end

end StrictSimplicialDiagrams

end HigherToposTheory
