module

import HigherToposTheory.Chapter7.RelativeSingularQuillenEquivalence
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.Topology.Compactness.Paracompact

/-!
# Worked Examples and Negative Controls for HTT Remark 7.1.4.5 (`RelativeSingularQuillenEquivalence`)

Exercises the exported theorems of `HigherToposTheory.Chapter7.RelativeSingularQuillenEquivalence`
on real Book objects, including:

1. **Downstream `module` check at symbolic universe `u`**: instantiating the localized model
   structure, its cofibrations, fibrant characterization, Quillen equivalence, unconditional
   projective bifibrant-replacement zig-zags (`exists_projectiveBifibrantReplacement`), and direct
   `Shv(X)` sheafification equivalence (`sheafLocalizedProjective_weakEquivalence_iff_isIso_sheafification`)
   for an arbitrary paracompact Hausdorff space `X : TopCat.{u}` and arbitrary morphism `f : F ⟶ F'`.
2. **Discrete two-point space `X = TopCat.of Bool` with non-principal covering sieve
   `twoPtSieve = {∅, {false}, {true}}` on `⊤`** (positive + negative discriminators):
   - The covering-sieve inclusion `χ_{twoPtSieve} ⟶ y(⊤)` **is** a weak equivalence in
     `sheafLocalizedProjectiveModelCategory (TopCat.of Bool)`.
   - The same map `χ_{twoPtSieve} ⟶ y(⊤)` is **not** a weak equivalence in the unlocalized
     `projectiveKanQuillenModelCategory` (evaluated at `⊤`, it is `∅ ⟶ Δ[0]`), witnessing strict
     localization.
   - `relativeSingularBasisPresheaf _ (Over.mk (𝟙 (TopCat.of Bool)))` **is** fibrant in
     `sheafLocalizedProjectiveModelCategory (TopCat.of Bool)`.
   - `χ_{twoPtSieve}` **is** projectively fibrant (every value is empty or `Δ[0]`, hence Kan), yet
     is **not** fibrant in `sheafLocalizedProjectiveModelCategory (TopCat.of Bool)`.
   - The representable inclusion `y({false}) ⟶ y(⊤)` (between already projectively cofibrant
     objects) is **not** a weak equivalence in `sheafLocalizedProjectiveModelCategory (TopCat.of Bool)`,
     witnessing that localized weak equivalences are genuinely non-trivial.
   - `χ_{twoPtSieve}` is **not** projectively cofibrant (hence not cofibrant in the localized model
     either), via the codiscrete nerve obstruction admitting no natural section (showing why
     cofibrant replacement cannot be omitted in HTT Remark 7.1.4.5).
   - The constant presheaf `const(∂Δ[2])` on `paracompactOpens (TopCat.of Bool)` is **not**
     projectively fibrant (since `∂Δ[2]` fails to fill the inner horn `Λ[2, 1]`), yet
     `exists_projectiveBifibrantReplacement` +
     `sheafLocalizedProjective_weakEquivalence_iff_isIso_sheafification` applies unconditionally to
     the non-identity boundary inclusion `const(∂Δ[2]) ⟶ const(Δ[2])`.

## Attribution

The discrete two-point covering-sieve non-cofibrancy obstruction (codiscrete nerve `D ⟶ χ_S`
having objectwise trivial Kan fibrations with no natural section) and moving localized-vs-objectwise
control are adapted from Yonoha's design and standalone test on
[Hub #4076#issuecomment-8025648020](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4076#issuecomment-8025648020).
-/

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet TopologicalSpace
open HigherToposTheory
open HigherToposTheory.SpacesOverBaseModel
open HigherToposTheory.RelativeSingularQuillenEquivalence
open HigherToposTheory.SplitUniverseQuillen
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.RelativeSingularQuillenEquivalence

noncomputable section

/-! ### Section 1: Symbolic-universe downstream `module` smoke checks -/

section SymbolicUniverse

universe u

variable (X : TopCat.{u}) [T2Space X] [ParacompactSpace X]

example :
    modelCofibrations (sheafLocalizedProjectiveModelCategory X) =
      modelCofibrations (projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ) :=
  sheafLocalizedProjectiveModelCategory_cofibrations X

example :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
    (@IsQuillenAdjunction.leftDerived _ _ _ _
      (sheafLocalizedProjectiveModelCategory X)
      (spacesOverBaseModelCategory X (paracompactOpens X))
      (relativeRealizationFunctor X (paracompactOpens X))
      (enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X (paracompactOpens X)))
      (relativeRealizationAdjunction X (paracompactOpens X))
      (relativeRealization_isQuillenAdjunction_localized X)).IsEquivalence :=
  relativeRealization_leftDerived_isEquivalence_localized X

example :
    ∃ L : (ihom (nerve (liftedParacompactOpens X)ᵒᵖ)).obj spaces.{u} ⟶
        (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}),
      IsQuasicategoryLeftAdjoint L
        (paracompactSheafBasisRestriction X ≫ (paracompactBasisSheaves X).ι) :=
  exists_basisPresheafSheafification X

set_option backward.isDefEq.respectTransparency false in
example {F F' : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}} (f : F ⟶ F') :
    letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
    letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
    letI := forgetEnrichmentModelCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
    ∃ (L : (ihom (nerve (liftedParacompactOpens X)ᵒᵖ)).obj spaces.{u} ⟶
          (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}))
      (Q Q' : BifibrantCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}))
      (fQ : Q.val ⟶ Q'.val),
      IsQuasicategoryLeftAdjoint L
        (paracompactSheafBasisRestriction X ≫ (paracompactBasisSheaves X).ι) ∧
      (modelWeakEquivalences (sheafLocalizedProjectiveModelCategory X) f ↔
        IsIso ((SSet.mapHomotopyCategory L).map
          ((SSet.mapHomotopyCategory
            (strictPresheafNerveComparison (paracompactOpens X) ≫ paracompactNerveReindex X)).map
            (SSet.HomotopyCategory.homMk (simplicialNerveEdge (bifibrantForgetHom fQ)))))) := by
  let _ := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  let _ := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
  let _ := forgetEnrichmentModelCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
  obtain ⟨L, hL⟩ := exists_basisPresheafSheafification X
  obtain ⟨C, C', Q, Q', p, p', i, i', fC, fQ, hp, hp', hi, hi', hsq₁, hsq₂⟩ :=
    exists_projectiveBifibrantReplacement X f
  exact ⟨L, Q, Q', fQ, hL,
    sheafLocalizedProjective_weakEquivalence_iff_isIso_sheafification X f
      p p' i i' fC fQ hsq₁ hsq₂ hL⟩

end SymbolicUniverse

/-! ### Section 2: Discrete two-point space `X = TopCat.of Bool` controls -/

section TwoPointControls

private abbrev BoolSpace : TopCat.{0} := TopCat.of Bool

private abbrev BoolBasis : Set (Opens BoolSpace) := paracompactOpens BoolSpace

private theorem mem_boolBasis (U : Opens BoolSpace) : U ∈ BoolBasis :=
  ⟨U.isOpen, ⟨fun _ ↦ (U : Set BoolSpace), fun _ ↦ isClosed_discrete _,
    (Set.iUnion_const (U : Set BoolSpace)).symm⟩⟩

private def uBot : BoolBasis := ⟨⊥, mem_boolBasis ⊥⟩
private def uFalse : BoolBasis := ⟨⟨{false}, isOpen_discrete _⟩, mem_boolBasis _⟩
private def uTrue : BoolBasis := ⟨⟨{true}, isOpen_discrete _⟩, mem_boolBasis _⟩
private def uTop : BoolBasis := ⟨⊤, mem_boolBasis ⊤⟩

/-- Non-principal covering sieve `{∅, {false}, {true}}` on `⊤` in `paracompactOpens (TopCat.of Bool)`. -/
private def twoPtSieve : Set BoolBasis := {V | V ≤ uFalse ∨ V ≤ uTrue}

private theorem isLowerSet_twoPtSieve : IsLowerSet twoPtSieve := by
  intro V W hle hV
  rcases hV with h | h
  · exact Or.inl (hle.trans h)
  · exact Or.inr (hle.trans h)

private theorem le_uTop_of_mem_twoPtSieve (V : BoolBasis) (_ : V ∈ twoPtSieve) : V ≤ uTop :=
  fun _ _ ↦ trivial

private theorem openBasisCover_twoPtSieve : OpenBasisCover BoolBasis uTop twoPtSieve := by
  rintro ⟨b, _⟩
  cases b with
  | false => exact ⟨uFalse, Or.inl le_rfl, rfl⟩
  | true => exact ⟨uTrue, Or.inr le_rfl, rfl⟩

private theorem uTop_not_mem_twoPtSieve : uTop ∉ twoPtSieve := by
  rintro (h | h)
  · have : true ∈ ({false} : Set Bool) := h (show true ∈ (⊤ : Opens BoolSpace) from trivial)
    exact Bool.false_ne_true this.symm
  · have : false ∈ ({true} : Set Bool) := h (show false ∈ (⊤ : Opens BoolSpace) from trivial)
    exact Bool.false_ne_true this

private abbrev twoPtSievePresheaf : BoolBasisᵒᵖ ⥤ SSet.{0} :=
  sieveSimplicialPresheaf twoPtSieve isLowerSet_twoPtSieve

private abbrev twoPtSieveInc :
    twoPtSievePresheaf ⟶ representableSimplicialPresheaf uTop :=
  sieveInclusion isLowerSet_twoPtSieve le_uTop_of_mem_twoPtSieve

/-- **Positive witness A**: the covering-sieve inclusion `χ_{twoPtSieve} ⟶ y(⊤)` IS a weak
equivalence in `sheafLocalizedProjectiveModelCategory (TopCat.of Bool)`. -/
example :
    modelWeakEquivalences (sheafLocalizedProjectiveModelCategory BoolSpace) twoPtSieveInc :=
  coveringSieveInclusions_le_sheafLocalizedProjective_weakEquivalences BoolSpace _
    (MorphismProperty.ofHoms.mk
      (⟨(uTop, twoPtSieve), isLowerSet_twoPtSieve, le_uTop_of_mem_twoPtSieve,
        openBasisCover_twoPtSieve⟩ : CoveringSieveIndex BoolSpace BoolBasis))

/-- Helper: if `f : K ⟶ L` is a geometric weak equivalence with `K` empty in degree 0, then `L`
has no 0-simplices. -/
private theorem isEmpty_of_simplicialGeometricWeakEquivalence
    {K L : SSet.{0}} (f : K ⟶ L) (hf : simplicialGeometricWeakEquivalences f)
    (hK : IsEmpty (K.obj (op ⦋0⦌))) (y : L.obj (op ⦋0⦌)) : False := by
  let Q := simplicialGeometricWeakEquivalences.{0}.Q
  have : IsIso (Q.map f) := Localization.inverts Q _ f hf
  let a : π₀ K := (localizedSimplexEquiv Q ⦋0⦌ K).symm
    (localizedSimplexEquiv Q ⦋0⦌ L (π₀.mk y) ≫ inv (Q.map f))
  obtain ⟨x, _⟩ := π₀.mk_surjective a
  exact hK.false x

/-- **Negative control B (strict localization)**: `χ_{twoPtSieve} ⟶ y(⊤)` is NOT a weak
equivalence in the unlocalized `projectiveKanQuillenModelCategory`, because at `uTop` it maps
the empty simplicial set to `Δ[0]`. -/
theorem twoPtSieveInc_not_projectiveWeakEquivalence :
    ¬ modelWeakEquivalences (projectiveKanQuillenModelCategory BoolBasisᵒᵖ) twoPtSieveInc := by
  intro hw
  have hgeom : ∀ V, simplicialGeometricWeakEquivalences (twoPtSieveInc.app V) := by
    let _ := projectiveKanQuillenModelCategory BoolBasisᵒᵖ
    have hw' : weakEquivalences (BoolBasisᵒᵖ ⥤ SSet.{0}) twoPtSieveInc := hw
    rw [projectiveKanQuillenModelCategory_geometricWeakEquivalences] at hw'
    exact hw'
  have hEmpty : IsEmpty ((twoPtSievePresheaf.obj (op uTop)).obj (op ⦋0⦌)) :=
    ⟨fun h ↦ uTop_not_mem_twoPtSieve h.down.down⟩
  exact isEmpty_of_simplicialGeometricWeakEquivalence (twoPtSieveInc.app (op uTop))
    (hgeom (op uTop)) hEmpty ⟨⟨show uTop ≤ uTop from le_rfl⟩⟩

/-- **Positive fibrant witness C**: for the identity space `Over.mk (𝟙 BoolSpace)` over `Bool`,
`Sing_X(𝟙 BoolSpace)` is fibrant in `sheafLocalizedProjectiveModelCategory BoolSpace`. -/
example :
    modelIsFibrant (sheafLocalizedProjectiveModelCategory BoolSpace)
      (relativeSingularBasisPresheaf BoolBasis (Over.mk (𝟙 BoolSpace))) := by
  refine (modelIsFibrant_sheafLocalizedProjective_iff_basisOpensCover BoolSpace _).2 ⟨?_, ?_⟩
  · let _ := projectiveKanQuillenModelCategory BoolBasisᵒᵖ
    let _ : SemilatticeInf BoolBasis :=
      basisOpensSemilatticeInf (intersection_mem_paracompactOpens BoolSpace)
    exact (isProjectivelyFibrant_iff_kanValues _).2
      (fun V ↦ relativeSingularSet_kanComplex (Over.mk (𝟙 BoolSpace)) V.unop.1)
  · exact isSimplicialPresheafSheaf_relativeSingular
      (isTopologicalBasis_paracompactOpens BoolSpace)
      (intersection_mem_paracompactOpens BoolSpace)
      (fun W ↦ paracompactSpace_of_mem_paracompactOpenBasis W.2)
      (Over.mk (𝟙 BoolSpace))

/-- A subsingleton simplicial set (every degree is `Subsingleton`, with all degrees simultaneously
empty or nonempty) is a Kan complex. -/
private theorem kanComplex_of_subsingleton (K : SSet.{0})
    (hSub : ∀ n, Subsingleton (K.obj n))
    (hNonempty : ∀ n m, Nonempty (K.obj n) → Nonempty (K.obj m)) :
    K.KanComplex := by
  refine ⟨fun A B g hg ↦ ?_⟩
  simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hg
  rcases hg with ⟨n, ⟨i⟩⟩
  refine ⟨fun {u v} _ ↦ ?_⟩
  let j : Fin (n + 2) := if i = 0 then ⟨1, by omega⟩ else 0
  have hj : j ≠ i := by
    dsimp only [j]
    split_ifs with h
    · subst h; intro heq; have hval := congrArg Fin.val heq; simp at hval
    · exact Ne.symm h
  let s : (Λ[n + 1, i] : SSet.{0}).obj (op ⦋0⦌) :=
    ⟨stdSimplex.obj₀Equiv.symm i, by
      rw [SSet.mem_horn_iff_notMem_range]
      refine ⟨j, hj, ?_⟩
      rintro ⟨k, hk⟩
      exact hj.symm hk⟩
  have hNon0 : Nonempty (K.obj (op ⦋0⦌)) := ⟨u.app (op ⦋0⦌) s⟩
  obtain ⟨x⟩ := hNonempty (op ⦋0⦌) (op ⦋n + 1⦌) hNon0
  exact ⟨⟨{ l := SSet.yonedaEquiv.symm x
            fac_left := by ext ⟨m⟩ y; exact Subsingleton.elim _ _
            fac_right := terminal.hom_ext _ _ }⟩⟩

/-- **Negative fibrant control D (projectively fibrant ≠ localized fibrant)**:
`χ_{twoPtSieve}` IS projectively fibrant, yet is NOT fibrant in
`sheafLocalizedProjectiveModelCategory BoolSpace`. -/
example :
    modelIsFibrant (projectiveKanQuillenModelCategory BoolBasisᵒᵖ) twoPtSievePresheaf ∧
      ¬ modelIsFibrant (sheafLocalizedProjectiveModelCategory BoolSpace) twoPtSievePresheaf := by
  have hProjFib :
      modelIsFibrant (projectiveKanQuillenModelCategory BoolBasisᵒᵖ) twoPtSievePresheaf := by
    let _ := projectiveKanQuillenModelCategory BoolBasisᵒᵖ
    let _ : SemilatticeInf BoolBasis :=
      basisOpensSemilatticeInf (intersection_mem_paracompactOpens BoolSpace)
    refine (isProjectivelyFibrant_iff_kanValues twoPtSievePresheaf).2 fun V ↦ ?_
    exact kanComplex_of_subsingleton _
      (fun _ ↦ ⟨fun a b ↦ ULift.ext (PLift.ext (Subsingleton.elim _ _))⟩)
      (fun _ _ ⟨h⟩ ↦ ⟨h⟩)
  have hTopIso : representableSimplicialPresheaf uTop ≅
      relativeSingularBasisPresheaf BoolBasis (Over.mk (𝟙 BoolSpace)) :=
    NatIso.ofComponents
      (fun V ↦ NatIso.ofComponents
        (fun n ↦
          { hom := TypeCat.ofHom fun _ ↦
              ⟨⟨fun z ↦ z.1.1, continuous_subtype_val.comp continuous_fst⟩, fun _ ↦ rfl⟩
            inv := TypeCat.ofHom fun _ ↦ ⟨⟨fun _ _ ↦ trivial⟩⟩
            hom_inv_id := by
              apply ConcreteCategory.hom_ext; rintro ⟨⟨_⟩⟩; rfl
            inv_hom_id := by
              apply ConcreteCategory.hom_ext; intro s
              apply Subtype.ext; ext z; exact (s.property z).symm })
        (fun _ ↦ by
          apply ConcreteCategory.hom_ext; intro _
          apply Subtype.ext; ext z; rfl))
      (fun _ ↦ by
        ext ⟨n⟩ _
        apply Subtype.ext; ext z; rfl)
  have hTopLocFib :
      modelIsFibrant (sheafLocalizedProjectiveModelCategory BoolSpace)
        (representableSimplicialPresheaf uTop) := by
    let _ := sheafLocalizedProjectiveModelCategory BoolSpace
    have _ : IsFibrant
        (relativeSingularBasisPresheaf BoolBasis (Over.mk (𝟙 BoolSpace))) := by
      refine (modelIsFibrant_sheafLocalizedProjective_iff_basisOpensCover BoolSpace _).2 ⟨?_, ?_⟩
      · let _ := projectiveKanQuillenModelCategory BoolBasisᵒᵖ
        let _ : SemilatticeInf BoolBasis :=
          basisOpensSemilatticeInf (intersection_mem_paracompactOpens BoolSpace)
        exact (isProjectivelyFibrant_iff_kanValues _).2
          (fun V ↦ relativeSingularSet_kanComplex (Over.mk (𝟙 BoolSpace)) V.unop.1)
      · exact isSimplicialPresheafSheaf_relativeSingular
          (isTopologicalBasis_paracompactOpens BoolSpace)
          (intersection_mem_paracompactOpens BoolSpace)
          (fun W ↦ paracompactSpace_of_mem_paracompactOpenBasis W.2)
          (Over.mk (𝟙 BoolSpace))
    exact isFibrant_of_fibration hTopIso.hom
  refine ⟨hProjFib, fun hSieveLocFib ↦ ?_⟩
  have hWeqLoc :
      modelWeakEquivalences (sheafLocalizedProjectiveModelCategory BoolSpace) twoPtSieveInc :=
    coveringSieveInclusions_le_sheafLocalizedProjective_weakEquivalences BoolSpace _
      (MorphismProperty.ofHoms.mk
        (⟨(uTop, twoPtSieve), isLowerSet_twoPtSieve, le_uTop_of_mem_twoPtSieve,
          openBasisCover_twoPtSieve⟩ : CoveringSieveIndex BoolSpace BoolBasis))
  exact twoPtSieveInc_not_projectiveWeakEquivalence
    (projectiveWeakEquivalence_of_sheafLocalized_of_fibrant BoolSpace twoPtSieveInc
      hSieveLocFib hTopLocFib hWeqLoc)

/-- Inclusion of representable presheaves `y({false}) ⟶ y(⊤)` on `Bool`. -/
private def falseToTopRep :
    representableSimplicialPresheaf uFalse ⟶ representableSimplicialPresheaf uTop where
  app _ :=
    { app _ := TypeCat.ofHom fun _ ↦ ⟨⟨fun _ _ ↦ trivial⟩⟩
      naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

/-- **Negative localized-weak-equivalence control E**: the representable inclusion
`y({false}) ⟶ y(⊤)` (between already projectively cofibrant objects) is NOT a weak equivalence in
`sheafLocalizedProjectiveModelCategory BoolSpace`. -/
example :
    ¬ modelWeakEquivalences (sheafLocalizedProjectiveModelCategory BoolSpace) falseToTopRep := by
  intro hw
  let _ := simplicialPresheafEnrichedOrdinaryCategory BoolBasis
  let _ := projectiveKanQuillenModelCategory BoolBasisᵒᵖ
  let _ : SemilatticeInf BoolBasis :=
    basisOpensSemilatticeInf (intersection_mem_paracompactOpens BoolSpace)
  let _ : IsCofibrant (representableSimplicialPresheaf uFalse) :=
    isProjectivelyCofibrant_representableSimplicialPresheaf uFalse
  let _ : IsCofibrant (representableSimplicialPresheaf uTop) :=
    isProjectivelyCofibrant_representableSimplicialPresheaf uTop
  let Y : Over BoolSpace := Over.mk (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
    TopCat.of uFalse.1 ⟶ BoolSpace)
  let Z : BoolBasisᵒᵖ ⥤ SSet.{0} := relativeSingularBasisPresheaf BoolBasis Y
  have hZfib : IsFibrant Z :=
    (isProjectivelyFibrant_iff_kanValues Z).2 (fun V ↦ relativeSingularSet_kanComplex Y V.unop.1)
  have hZsheaf : IsSimplicialPresheafSheaf (basisOpensCover (B := BoolBasis)) Z :=
    isSimplicialPresheafSheaf_relativeSingular
      (isTopologicalBasis_paracompactOpens BoolSpace)
      (intersection_mem_paracompactOpens BoolSpace)
      (fun W ↦ paracompactSpace_of_mem_paracompactOpenBasis W.2) Y
  have hZstrict : IsStrictBasisSheaf BoolSpace Z :=
    (isStrictBasisSheaf_iff_isSimplicialPresheafSheaf BoolSpace Z).2 hZsheaf
  have hZloc : IsFibrantMappingLocal
      (simplicialPresheafSimplicialTensorCotensor BoolBasis)
      (projectiveKanQuillen_isModelCompatible BoolBasis)
      (bousfieldGenerators (coveringSieveInclusions BoolSpace BoolBasis)) Z :=
    (isFibrantMappingLocal_coveringSieveInclusions_iff
      (intersection_mem_paracompactOpens BoolSpace) Z).2 hZstrict
  rw [sheafLocalizedProjectiveModelCategory_weakEquivalences BoolSpace] at hw
  have hIso := hw Z hZloc
  have hPreWeq : simplicialGeometricWeakEquivalences
      (eHomWhiskerRight SSet.{0} falseToTopRep Z) :=
    (isIso_derivedMappingInto_map_iff
      (simplicialPresheafSimplicialTensorCotensor BoolBasis)
      (projectiveKanQuillen_isModelCompatible BoolBasis) Z falseToTopRep).1 hIso
  -- `Map(y(⊤), Sing_X(Y))_0` is empty (no section of `{false} ↪ Bool` over `⊤`), whereas
  -- `Map(y({false}), Sing_X(Y))_0` is nonempty (the identity over `{false}`).
  have hEmptySrc : IsEmpty ((representableSimplicialPresheaf uTop ⟶[SSet.{0}] Z).obj (op ⦋0⦌)) := by
    refine ⟨fun α ↦ ?_⟩
    let s := (α.app (op uTop)).app (op ⦋0⦌)
      (⟨⟨show uTop ≤ uTop from le_rfl⟩⟩, stdSimplex.obj₀Equiv.symm 0)
    let p0 : Convexity.StdSimplex ℝ (Fin 1) :=
      Convexity.StdSimplex.mk (Finsupp.single 0 1)
        (fun k ↦ by fin_cases k; simp) (by simp)
    let x := s.val (⟨true, trivial⟩, p0)
    have hxTrue : x.1 = true := s.property (⟨true, trivial⟩, p0)
    have hxFalse : x.1 = false := x.2
    exact Bool.false_ne_true (hxFalse.symm.trans hxTrue)
  let sTgt : (representableSimplicialPresheaf uFalse ⟶[SSet.{0}] Z).obj (op ⦋0⦌) :=
    { app := fun V ↦
        { app := fun n ↦ TypeCat.ofHom fun p ↦
            ⟨⟨fun z ↦ ⟨z.1.1, p.1.down.down z.1.2⟩,
              Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _⟩,
              fun _ ↦ rfl⟩
          naturality := fun _ _ _ ↦ by
            apply ConcreteCategory.hom_ext; intro _; apply Subtype.ext; ext _; rfl }
      naturality := fun _ _ _ ↦ by
        ext ⟨n⟩ _; apply Subtype.ext; ext _; rfl }
  exact isEmpty_of_simplicialGeometricWeakEquivalence _ hPreWeq hEmptySrc sTgt

/-- Indiscrete groupoid on a type `T` (unique morphism between any two objects), adapted from
Yonoha's standalone non-cofibrancy control on
[Hub #4076#issuecomment-8025648020](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4076#issuecomment-8025648020). -/
private structure Indisc (T : Type) where
  value : T

private instance (T : Type) : SmallCategory (Indisc T) where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

private def indiscMap {T T' : Type} (f : T → T') : Indisc T ⥤ Indisc T' where
  obj x := ⟨f x.value⟩
  map _ := PUnit.unit

private def indiscNerve : Type ⥤ SSet.{0} where
  obj T := nerve (Indisc T)
  map f := nerveFunctor.map (indiscMap f).toCatHom
  map_id T := by
    have h : indiscMap (id : T → T) = 𝟭 (Indisc T) := by
      fapply CategoryTheory.Functor.ext
      · intro _; rfl
      · intro _ _ _; rfl
    change nerveFunctor.map (indiscMap (id : T → T)).toCatHom = 𝟙 _
    rw [h]; exact nerveFunctor.map_id _
  map_comp f g := by
    have h : indiscMap (g ∘ f) = indiscMap f ⋙ indiscMap g := by
      fapply CategoryTheory.Functor.ext
      · intro _; rfl
      · intro _ _ _; rfl
    change nerveFunctor.map (indiscMap (g ∘ f)).toCatHom = _
    rw [h]
    exact nerveFunctor.map_comp (indiscMap f).toCatHom (indiscMap g).toCatHom

private def Choices (V : BoolBasisᵒᵖ) : Type :=
  { b : Bool // V.unop ≤ if b then uTrue else uFalse }

private def choicesTypeFunctor : BoolBasisᵒᵖ ⥤ Type where
  obj := Choices
  map f := TypeCat.ofHom fun x ↦ ⟨x.1, (leOfHom f.unop).trans x.2⟩
  map_id _ := by apply ConcreteCategory.hom_ext; intro _; rfl
  map_comp _ _ := by apply ConcreteCategory.hom_ext; intro _; rfl

private def choicesNervePresheaf : BoolBasisᵒᵖ ⥤ SSet.{0} :=
  choicesTypeFunctor ⋙ indiscNerve

private def choicesAug : choicesNervePresheaf ⟶ twoPtSievePresheaf where
  app V :=
    { app _ := TypeCat.ofHom fun s ↦ ⟨⟨by
        have h := (s.obj ⟨0, Nat.zero_lt_succ _⟩).value
        cases hb : h.1 with
        | false => exact Or.inl (by simpa [hb] using h.2)
        | true => exact Or.inr (by simpa [hb] using h.2)⟩⟩
      naturality _ _ _ := by
        apply ConcreteCategory.hom_ext; intro _; rfl }
  naturality _ _ _ := by
    ext ⟨n⟩ _; rfl

/-- Each component of `choicesAug` has the right lifting property against all monomorphisms. -/
private theorem choicesAug_app_rlp_monomorphisms (V : BoolBasisᵒᵖ) :
    (monomorphisms SSet.{0}).rlp (choicesAug.app V) := by
  intro A B i hi
  let _ : Mono i := hi
  refine ⟨fun {u v} _ ↦ ?_⟩
  classical
  let liftObj : B.obj (op ⦋0⦌) → Choices V := fun b ↦
    if h : ∃ a : A.obj (op ⦋0⦌), i.app (op ⦋0⦌) a = b then
      ((u.app (op ⦋0⦌) (Classical.choose h)).obj ⟨0, Nat.zero_lt_succ _⟩).value
    else
      if hF : V.unop ≤ uFalse then ⟨false, hF⟩
      else ⟨true, (v.app (op ⦋0⦌) b).down.down.resolve_left hF⟩
  have hLiftObj_eq : ∀ a : A.obj (op ⦋0⦌),
      liftObj (i.app (op ⦋0⦌) a) =
        ((u.app (op ⦋0⦌) a).obj ⟨0, Nat.zero_lt_succ _⟩).value := by
    intro a
    have hex : ∃ a' : A.obj (op ⦋0⦌), i.app (op ⦋0⦌) a' = i.app (op ⦋0⦌) a := ⟨a, rfl⟩
    have h1 : liftObj (i.app (op ⦋0⦌) a) =
        ((u.app (op ⦋0⦌) (Classical.choose hex)).obj ⟨0, Nat.zero_lt_succ _⟩).value :=
      dite_eq_left hex
    have hMono0 : Mono (i.app (op ⦋0⦌)) := inferInstance
    have hinj : Function.Injective (i.app (op ⦋0⦌)) :=
      (CategoryTheory.mono_iff_injective (i.app (op ⦋0⦌))).1 hMono0
    rw [h1, hinj (Classical.choose_spec hex)]
  let l : B ⟶ choicesNervePresheaf.obj V :=
    { app := fun ⟨n⟩ ↦ TypeCat.ofHom fun b ↦
        { obj := fun k ↦ ⟨liftObj (B.map (SimplexCategory.const ⦋0⦌ n k).op b)⟩
          map := fun _ ↦ PUnit.unit
          map_id := fun _ ↦ rfl
          map_comp := fun _ _ ↦ rfl }
      naturality := fun {m n} θ ↦ by
        apply ConcreteCategory.hom_ext; intro b
        apply ComposableArrows.ext
        · intro _ _; rfl
        · intro kf
          change Indisc.mk (liftObj (B.map (SimplexCategory.const ⦋0⦌ n.unop kf).op (B.map θ b))) =
            Indisc.mk (liftObj (B.map (SimplexCategory.const ⦋0⦌ m.unop (θ.unop.toOrderHom kf)).op b))
          congr 2
          change (B.map θ ≫ B.map (SimplexCategory.const ⦋0⦌ n.unop kf).op) b = _
          rw [← B.map_comp]
          rfl }
  exact ⟨⟨{ l := l
            fac_left := by
              ext ⟨n⟩ a
              apply ComposableArrows.ext
              · intro _ _; rfl
              · intro kf
                change Indisc.mk (liftObj (B.map (SimplexCategory.const ⦋0⦌ n kf).op (i.app (op n) a))) =
                  (u.app (op n) a).obj kf
                have hnat := ConcreteCategory.congr_hom
                  (i.naturality (SimplexCategory.const ⦋0⦌ n kf).op) a
                change i.app (op ⦋0⦌) (A.map (SimplexCategory.const ⦋0⦌ n kf).op a) =
                  B.map (SimplexCategory.const ⦋0⦌ n kf).op (i.app (op n) a) at hnat
                rw [← hnat, hLiftObj_eq]
                have hunat := ConcreteCategory.congr_hom
                  (u.naturality (SimplexCategory.const ⦋0⦌ n kf).op) a
                change u.app (op ⦋0⦌) (A.map (SimplexCategory.const ⦋0⦌ n kf).op a) =
                  (choicesNervePresheaf.obj V).map (SimplexCategory.const ⦋0⦌ n kf).op
                    (u.app (op n) a) at hunat
                rw [hunat]
                rfl
            fac_right := by
              ext ⟨n⟩ _
              rfl }⟩⟩

/-- `choicesAug` is a projective trivial fibration (hence also a trivial fibration of
`sheafLocalizedProjectiveModelCategory BoolSpace`). -/
private theorem choicesAug_trivialFibration :
    letI := projectiveKanQuillenModelCategory BoolBasisᵒᵖ
    trivialFibrations (BoolBasisᵒᵖ ⥤ SSet.{0}) choicesAug := by
  let _ := kanQuillenModelCategory.{0}
  let _ := projectiveKanQuillenModelCategory BoolBasisᵒᵖ
  rw [trivialFibrations, projectiveKanQuillenModelCategory_fibrations_eq_hornRlp,
    projectiveKanQuillenModelCategory_geometricWeakEquivalences]
  refine ⟨fun V ↦ ?_, fun V ↦ ?_⟩
  · exact antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _
      (choicesAug_app_rlp_monomorphisms V)
  · have hrlp := choicesAug_app_rlp_monomorphisms V
    have _ : Fibration (choicesAug.app V) :=
      (SSet.modelCategoryQuillen.fibration_iff _).2
        (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ hrlp)
    exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).1 hrlp

/-- **Negative cofibrancy control F** (adapted from Yonoha's obstruction on
[Hub #4076#issuecomment-8025648020](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4076#issuecomment-8025648020)):
the non-principal covering sieve `χ_{twoPtSieve}` is NOT cofibrant in
`sheafLocalizedProjectiveModelCategory BoolSpace` (nor in the projective model), showing that
cofibrant replacement cannot be omitted in HTT Remark 7.1.4.5. -/
example :
    ¬ modelCofibrations (sheafLocalizedProjectiveModelCategory BoolSpace)
        (initial.to twoPtSievePresheaf) := by
  rw [sheafLocalizedProjectiveModelCategory_cofibrations BoolSpace]
  intro hcof
  let _ := projectiveKanQuillenModelCategory BoolBasisᵒᵖ
  have htriv : trivialFibrations (BoolBasisᵒᵖ ⥤ SSet.{0}) choicesAug := choicesAug_trivialFibration
  have _ : HasLiftingProperty (initial.to twoPtSievePresheaf) choicesAug := by
    rw [← cofibrations_rlp] at htriv
    exact htriv _ hcof
  have sq : CommSq (initial.to choicesNervePresheaf) (initial.to twoPtSievePresheaf)
      choicesAug (𝟙 twoPtSievePresheaf) := ⟨initial.hom_ext _ _⟩
  let s : twoPtSievePresheaf ⟶ choicesNervePresheaf := sq.lift
  let fFalse : op uFalse ⟶ op uBot := (homOfLE (show uBot ≤ uFalse from fun _ h ↦ h.elim)).op
  let fTrue : op uTrue ⟶ op uBot := (homOfLE (show uBot ≤ uTrue from fun _ h ↦ h.elim)).op
  let xFalse : (twoPtSievePresheaf.obj (op uFalse)).obj (op ⦋0⦌) := ⟨⟨Or.inl le_rfl⟩⟩
  let xTrue : (twoPtSievePresheaf.obj (op uTrue)).obj (op ⦋0⦌) := ⟨⟨Or.inr le_rfl⟩⟩
  have hEqBase : (twoPtSievePresheaf.map fFalse).app (op ⦋0⦌) xFalse =
      (twoPtSievePresheaf.map fTrue).app (op ⦋0⦌) xTrue := rfl
  have hNatF := ConcreteCategory.congr_hom
    (congrArg (fun φ : twoPtSievePresheaf.obj (op uFalse) ⟶ choicesNervePresheaf.obj (op uBot) ↦
      φ.app (op ⦋0⦌)) (s.naturality fFalse)) xFalse
  have hNatT := ConcreteCategory.congr_hom
    (congrArg (fun φ : twoPtSievePresheaf.obj (op uTrue) ⟶ choicesNervePresheaf.obj (op uBot) ↦
      φ.app (op ⦋0⦌)) (s.naturality fTrue)) xTrue
  have hChoiceEq :
      (((choicesNervePresheaf.map fFalse).app (op ⦋0⦌)
        ((s.app (op uFalse)).app (op ⦋0⦌) xFalse)).obj ⟨0, Nat.zero_lt_succ _⟩).value.1 =
      (((choicesNervePresheaf.map fTrue).app (op ⦋0⦌)
        ((s.app (op uTrue)).app (op ⦋0⦌) xTrue)).obj ⟨0, Nat.zero_lt_succ _⟩).value.1 := by
    have h1 := congrArg (fun t ↦ (t.obj ⟨0, Nat.zero_lt_succ _⟩).value.1) hNatF
    have h2 := congrArg (fun t ↦ (t.obj ⟨0, Nat.zero_lt_succ _⟩).value.1) hNatT
    have h3 := congrArg (fun t ↦ (((s.app (op uBot)).app (op ⦋0⦌) t).obj
      ⟨0, Nat.zero_lt_succ _⟩).value.1) hEqBase
    exact h1.symm.trans (h3.trans h2)
  have hLabelF : (((s.app (op uFalse)).app (op ⦋0⦌) xFalse).obj
      ⟨0, Nat.zero_lt_succ _⟩).value.1 = false := by
    have hle := (((s.app (op uFalse)).app (op ⦋0⦌) xFalse).obj ⟨0, Nat.zero_lt_succ _⟩).value.2
    cases hb : (((s.app (op uFalse)).app (op ⦋0⦌) xFalse).obj ⟨0, Nat.zero_lt_succ _⟩).value.1 with
    | false => rfl
    | true =>
      rw [hb] at hle
      exact absurd (hle (show false ∈ uFalse.1 from rfl)) Bool.false_ne_true
  have hLabelT : (((s.app (op uTrue)).app (op ⦋0⦌) xTrue).obj
      ⟨0, Nat.zero_lt_succ _⟩).value.1 = true := by
    have hle := (((s.app (op uTrue)).app (op ⦋0⦌) xTrue).obj ⟨0, Nat.zero_lt_succ _⟩).value.2
    cases hb : (((s.app (op uTrue)).app (op ⦋0⦌) xTrue).obj ⟨0, Nat.zero_lt_succ _⟩).value.1 with
    | true => rfl
    | false =>
      rw [hb] at hle
      exact absurd (hle (show true ∈ uTrue.1 from rfl)) Bool.false_ne_true.symm
  change (((s.app (op uFalse)).app (op ⦋0⦌) xFalse).obj ⟨0, Nat.zero_lt_succ _⟩).value.1 =
    (((s.app (op uTrue)).app (op ⦋0⦌) xTrue).obj ⟨0, Nat.zero_lt_succ _⟩).value.1 at hChoiceEq
  rw [hLabelF, hLabelT] at hChoiceEq
  exact Bool.false_ne_true hChoiceEq

/-- `∂Δ[2]` is not a Kan complex: the inner horn `Λ[2, 1] ↪ ∂Δ[2]` cannot extend to `Δ[2]`. -/
private theorem boundaryTwo_not_kanComplex : ¬ ((∂Δ[2] : SSet.{0}) : SSet.{0}).KanComplex := by
  intro hKan
  have hle : (Λ[2, 1] : (Δ[2] : SSet.{0}).Subcomplex) ≤ (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex) := by
    intro ⟨d⟩ s hs
    rw [SSet.mem_horn_iff_notMem_range] at hs
    rw [SSet.mem_boundary_iff_notMem_range]
    rcases hs with ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  have hJ : SSet.modelCategoryQuillen.J (Λ[2, 1] : (Δ[2] : SSet.{0}).Subcomplex).ι := by
    rw [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff]
    exact ⟨1, MorphismProperty.ofHoms.mk (1 : Fin 3)⟩
  have _ : HasLiftingProperty (Λ[2, 1] : (Δ[2] : SSet.{0}).Subcomplex).ι
      (terminal.from (∂Δ[2] : SSet.{0})) :=
    ((SSet.modelCategoryQuillen.fibration_iff (terminal.from (∂Δ[2] : SSet.{0}))).1 hKan) _ hJ
  have sq : CommSq (Subcomplex.homOfLE hle) (Λ[2, 1] : (Δ[2] : SSet.{0}).Subcomplex).ι
      (terminal.from (∂Δ[2] : SSet.{0})) (terminal.from (Δ[2] : SSet.{0})) :=
    ⟨terminal.hom_ext _ _⟩
  let l : (Δ[2] : SSet.{0}) ⟶ (∂Δ[2] : SSet.{0}) := sq.lift
  let σ : (∂Δ[2] : SSet.{0}) _⦋2⦌ := l.app (op ⦋2⦌) (stdSimplex.objMk .id)
  obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range σ.1).1 σ.2
  have hvMem : stdSimplex.obj₀Equiv.symm j ∈
      (Λ[2, 1] : (Δ[2] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := by
    rw [SSet.mem_horn_iff_notMem_range]
    let k : Fin 3 := if j = 0 then 2 else 0
    have hk1 : k ≠ 1 := by
      dsimp only [k]; split_ifs <;> decide
    have hkj : k ≠ j := by
      dsimp only [k]
      split_ifs with h
      · subst h; decide
      · exact Ne.symm h
    refine ⟨k, hk1, ?_⟩
    rintro ⟨a, ha⟩
    exact hkj.symm ha
  let vj : (Λ[2, 1] : SSet.{0}) _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm j, hvMem⟩
  have hfac := ConcreteCategory.congr_hom
    (congrArg (fun φ : (Λ[2, 1] : SSet.{0}) ⟶ (∂Δ[2] : SSet.{0}) ↦ φ.app (op ⦋0⦌)) sq.fac_left) vj
  change l.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) =
      (Subcomplex.homOfLE hle).app (op ⦋0⦌) vj at hfac
  have hnat := ConcreteCategory.congr_hom
    (l.naturality (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op) (stdSimplex.objMk .id)
  change l.app (op ⦋0⦌) ((Δ[2] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op
      (stdSimplex.objMk .id)) =
    (∂Δ[2] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op σ at hnat
  have hmapId : (Δ[2] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op (stdSimplex.objMk .id) =
      stdSimplex.obj₀Equiv.symm j := by
    ext a
    fin_cases a
    rfl
  rw [hmapId] at hnat
  have hval : ((∂Δ[2] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op σ).1 =
      stdSimplex.obj₀Equiv.symm j :=
    congrArg Subtype.val (hnat.symm.trans hfac)
  have hpt : σ.1 j = j := by
    have h0 := congrArg (fun f : (Δ[2] : SSet.{0}) _⦋0⦌ ↦ f 0) hval
    exact h0
  exact hj ⟨j, hpt⟩

private abbrev constBoundaryTwo : BoolBasisᵒᵖ ⥤ SSet.{0} :=
  (Functor.const BoolBasisᵒᵖ).obj (∂Δ[2] : SSet.{0})

private abbrev constDeltaTwo : BoolBasisᵒᵖ ⥤ SSet.{0} :=
  (Functor.const BoolBasisᵒᵖ).obj (Δ[2] : SSet.{0})

private abbrev constBoundaryTwoInc : constBoundaryTwo ⟶ constDeltaTwo :=
  (Functor.const BoolBasisᵒᵖ).map (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).ι

set_option backward.isDefEq.respectTransparency false in
/-- **Non-fibrant presheaf witness & sheafification equivalence control G**: the constant presheaf
`const(∂Δ[2])` on `paracompactOpens (TopCat.of Bool)` is NOT projectively fibrant, yet
`exists_projectiveBifibrantReplacement` +
`sheafLocalizedProjective_weakEquivalence_iff_isIso_sheafification` applies unconditionally to the
non-identity boundary inclusion `const(∂Δ[2]) ⟶ const(Δ[2])`. -/
example :
    letI := simplicialPresheafEnrichedOrdinaryCategory BoolBasis
    letI := projectiveKanQuillenModelCategory BoolBasisᵒᵖ
    letI := forgetEnrichmentModelCategory (BoolBasisᵒᵖ ⥤ SSet.{0})
    ¬ modelIsFibrant (projectiveKanQuillenModelCategory BoolBasisᵒᵖ) constBoundaryTwo ∧
      ∃ (L : (ihom (nerve (liftedParacompactOpens BoolSpace)ᵒᵖ)).obj spaces.{0} ⟶
            (sheavesOfSpace (ULift.{1} BoolSpace) spaces.{0} : SSet.{1}))
        (Q Q' : BifibrantCategory (BoolBasisᵒᵖ ⥤ SSet.{0}))
        (fQ : Q.val ⟶ Q'.val),
        IsQuasicategoryLeftAdjoint L
          (paracompactSheafBasisRestriction BoolSpace ≫ (paracompactBasisSheaves BoolSpace).ι) ∧
        (modelWeakEquivalences (sheafLocalizedProjectiveModelCategory BoolSpace) constBoundaryTwoInc ↔
          IsIso ((SSet.mapHomotopyCategory L).map
            ((SSet.mapHomotopyCategory
              (strictPresheafNerveComparison BoolBasis ≫ paracompactNerveReindex BoolSpace)).map
              (SSet.HomotopyCategory.homMk (simplicialNerveEdge (bifibrantForgetHom fQ)))))) := by
  let _ := simplicialPresheafEnrichedOrdinaryCategory BoolBasis
  let _ := projectiveKanQuillenModelCategory BoolBasisᵒᵖ
  let _ := forgetEnrichmentModelCategory (BoolBasisᵒᵖ ⥤ SSet.{0})
  refine ⟨?_, ?_⟩
  · intro hFib
    let _ : SemilatticeInf BoolBasis :=
      basisOpensSemilatticeInf (intersection_mem_paracompactOpens BoolSpace)
    exact boundaryTwo_not_kanComplex
      ((isProjectivelyFibrant_iff_kanValues constBoundaryTwo).1 hFib (op uTop))
  · obtain ⟨L, hL⟩ := exists_basisPresheafSheafification BoolSpace
    obtain ⟨C, C', Q, Q', p, p', i, i', fC, fQ, hp, hp', hi, hi', hsq₁, hsq₂⟩ :=
      exists_projectiveBifibrantReplacement BoolSpace constBoundaryTwoInc
    exact ⟨L, Q, Q', fQ, hL,
      sheafLocalizedProjective_weakEquivalence_iff_isIso_sheafification BoolSpace
        constBoundaryTwoInc p p' i i' fC fQ hsq₁ hsq₂ hL⟩

end TwoPointControls

end

end HigherToposTheory.Examples.RelativeSingularQuillenEquivalence
