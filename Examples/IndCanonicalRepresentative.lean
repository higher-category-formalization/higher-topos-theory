module

import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter5.IndCanonicalRepresentative
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter4.WeaklyContractibleColimits
import HigherToposTheory.Chapter2.RightMappingComparison
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer

/-!
# Witnesses for HTT Remark 5.4.2.18 (`IndCanonicalRepresentative`)

1. **Positive non-discrete witness (`C = Δ[1]`, `κ = ℵ₀`)**:
   - `indObjects Δ[1] ℵ₀` (HTT Definition 5.3.5.1) satisfies `IsFreeKappaFilteredCocompletion`
     and `canonicalRepresentative_properties` (full faithfulness, `ℵ₀`-compactness, preservation
     of finite colimits).
   - `altInd := indObjects Δ[1] ℵ₀ ⊗ coherentIso` with `altYoneda := j ≫ (id, x₀)` is a second,
     strictly non-isomorphic free `ℵ₀`-filtered cocompletion: the projection `fst : altInd ⟶ Ind(Δ[1])`
     is `ℵ₀`-continuous, a categorical equivalence, commutes strictly with the embeddings, yet
     `¬ IsIso fst`. The comparison spaces in both directions are contractible Kan complexes and
     weakly contractible.
2. **Positive functor-level witness (contractible space of localization left adjoints)**:
   - For the terminal inclusion `R : PUnit ⥤ Fin 2` (`* ↦ 1`) and constant functor `L : Fin 2 ⥤ PUnit`,
     `nerveMap L` is a localization functor with fully faithful right adjoint `nerveMap R`,
     `LeftAdjointSpace (nerveMap R)` is a contractible Kan complex and weakly contractible,
     and every vertex carries a localization functor homotopic to `nerveMap L`.
3. **Negative witness 1 (failing colimit existence)**:
   - `nerve ℕ` is a small `ℵ₀`-filtered ∞-category, yet `𝟙 (ulift (nerve ℕ))` is not a free
     `ℵ₀`-filtered cocompletion (`¬ AdmitsColimitsIndexedBy`, since `ℕ` has no top element),
     whereas Definition 5.3.5.1 produces `indObjects (nerve ℕ) ℵ₀` with the universal property.
4. **Negative witness 2 (satisfying colimit existence, failing universal property)**:
   - `indObjects Δ[1] ℵ₀` admits all `0`-small `ℵ₀`-filtered colimits, yet `j₀ : ulift Δ[0] ⟶ Ind(Δ[1])`
     at `j(0)` fails `IsFreeKappaFilteredCocompletion`, because `(indObjects Δ[1] ℵ₀).ι` and the
     constant functor at `printedYonedaVertex 0` are two non-homotopic `ℵ₀`-continuous functors into
     `printedPresheaves Δ[1]` with the same restriction along `j₀`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory HigherToposTheory.IndCanonicalRepresentative
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

namespace HigherToposTheory.Examples.IndCanonicalRepresentative

noncomputable section

private abbrev κ₀ : Cardinal.{0} := Cardinal.aleph0.{0}
private lemma hκ₀ : κ₀.IsRegular := Cardinal.isRegular_aleph0

private abbrev arrow₀ : SSet.{0} := Δ[1]
private abbrev Lift₀₁ := SSet.uliftFunctor.{1, 0}

private lemma arrow₀_quasicategory : arrow₀.Quasicategory :=
  (LeanFormalizations.Quasicategories.isKappaFiltered_stdSimplexOne.{0, 0} hκ₀).quasicategory

attribute [local instance] arrow₀_quasicategory

private abbrev indArrow : SSet.{1} := (indObjects arrow₀ κ₀ : SSet.{1})

private abbrev indArrowYoneda : Lift₀₁.obj arrow₀ ⟶ indArrow :=
  indYonedaEmbedding arrow₀ κ₀ hκ₀

/-! ### 1. Positive non-discrete witness: two non-isomorphic models of `Ind_ω(Δ[1])` -/

/-- The thickened model `Ind_ω(Δ[1]) ⊗ coherentIso` of `Ind_ω(Δ[1])`. -/
private abbrev altIndArrow : SSet.{1} := indArrow ⊗ SSet.coherentIso.{1}

private abbrev altSection : indArrow ⟶ altIndArrow :=
  lift (𝟙 indArrow) (SSet.const SSet.coherentIso.x₀)

private abbrev altIndArrowYoneda : Lift₀₁.obj arrow₀ ⟶ altIndArrow :=
  indArrowYoneda ≫ altSection

/-- The canonical representative `indObjects Δ[1] ℵ₀` (Def 5.3.5.1) satisfies the free
`ℵ₀`-filtered cocompletion universal property and all canonical representative properties. -/
theorem canonical_indArrow_free :
    IsFreeKappaFilteredCocompletion.{0, 0, 1} κ₀ indArrowYoneda :=
  isFreeCocompletion_indYonedaEmbedding arrow₀ κ₀ hκ₀

private lemma altIndArrow_quasicategory : altIndArrow.Quasicategory := by
  let : SSet.coherentIso.{1}.Quasicategory := inferInstance
  exact quasicategory_of_innerFibration (snd indArrow SSet.coherentIso.{1})

/-- The thickened model `altIndArrow = Ind_ω(Δ[1]) ⊗ coherentIso` is ALSO a free `ℵ₀`-filtered
cocompletion of `Δ[1]`. -/
theorem altIndArrow_free :
    IsFreeKappaFilteredCocompletion.{0, 0, 1} κ₀ altIndArrowYoneda := by
  let : altIndArrow.Quasicategory := altIndArrow_quasicategory
  exact isFreeKappaFilteredCocompletion_of_categoricalEquivalence arrow₀ hκ₀
    (SSet.coherentIso.categoricalEquivalence_cylinder_endpoint indArrow SSet.coherentIso.x₀)

/-- The projection `fst : Ind_ω(Δ[1]) ⊗ coherentIso ⟶ Ind_ω(Δ[1])` is an `ℵ₀`-continuous
categorical equivalence commuting strictly with the Yoneda embeddings, yet is NOT an
isomorphism — concretely witnessing uniqueness up to equivalence rather than strict equality. -/
theorem altIndArrow_comparison_equiv_not_iso :
    PreservesColimitsIndexedBy (smallKappaFilteredShapes.{0, 0, 1} κ₀)
        (fst indArrow SSet.coherentIso.{1}) ∧
      SSet.categoricalEquivalences (fst indArrow SSet.coherentIso.{1}) ∧
      altIndArrowYoneda ≫ fst indArrow SSet.coherentIso.{1} = indArrowYoneda ∧
      ¬ IsIso (fst indArrow SSet.coherentIso.{1}) := by
  let : altIndArrow.Quasicategory := altIndArrow_quasicategory
  have hsec : SSet.categoricalEquivalences altSection :=
    SSet.coherentIso.categoricalEquivalence_cylinder_endpoint indArrow SSet.coherentIso.x₀
  have hfst : SSet.categoricalEquivalences (fst indArrow SSet.coherentIso.{1}) := by
    apply SSet.categoricalEquivalences.of_precomp altSection _ hsec
    have hcomp : altSection ≫ fst indArrow SSet.coherentIso.{1} = 𝟙 indArrow := by
      simp [altSection]
    rw [hcomp]
    exact SSet.categoricalEquivalences.of_isIso _
  refine ⟨PreservesColimitsIndexedBy.of_categoricalEquivalences _ hfst, hfst, ?_, ?_⟩
  · simp [altIndArrowYoneda, altSection]
  · intro hIso
    have hinj := (ConcreteCategory.bijective_of_isIso
      ((fst indArrow SSet.coherentIso.{1}).app (op ⦋0⦌))).1
    let y : indArrow _⦋0⦌ := indArrowYoneda.app (op ⦋0⦌) (ULift.up (stdSimplex.obj₀Equiv.symm 0))
    have heq : (y, SSet.coherentIso.x₀) = (y, SSet.coherentIso.x₁) :=
      hinj (show y = y from rfl)
    exact coherentIso_x₀_ne_x₁ (congrArg Prod.snd heq)

/-- Both comparison spaces between `Ind_ω(Δ[1])` and `Ind_ω(Δ[1]) ⊗ coherentIso` are contractible
Kan complexes and weakly contractible. -/
theorem altIndArrow_comparisonSpaces_contractible :
    ((comparisonSpace.{0, 0, 1} κ₀ indArrowYoneda altIndArrowYoneda).KanComplex ∧
      IsWeaklyContractible (comparisonSpace.{0, 0, 1} κ₀ indArrowYoneda altIndArrowYoneda)) ∧
    ((comparisonSpace.{0, 0, 1} κ₀ altIndArrowYoneda indArrowYoneda).KanComplex ∧
      IsWeaklyContractible (comparisonSpace.{0, 0, 1} κ₀ altIndArrowYoneda indArrowYoneda)) :=
  ⟨⟨(comparisonSpace_from_indObjects_contractibleKan arrow₀ hκ₀ altIndArrow_free).1,
      isWeaklyContractible_comparisonSpace canonical_indArrow_free altIndArrow_free⟩,
    ⟨(comparisonSpace_to_indObjects_contractibleKan arrow₀ hκ₀ altIndArrow_free).1,
      isWeaklyContractible_comparisonSpace altIndArrow_free canonical_indArrow_free⟩⟩

/-! ### 2. Positive functor-level witness: contractible choice of localization left adjoints -/

private def toUnitFunctor : Fin 2 ⥤ PUnit.{1} where
  obj _ := PUnit.unit
  map _ := 𝟙 PUnit.unit

private def terminalFin2Functor : PUnit.{1} ⥤ Fin 2 where
  obj _ := 1
  map _ := 𝟙 (1 : Fin 2)

private def toUnitAdj : toUnitFunctor ⊣ terminalFin2Functor :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        { toFun := fun _ ↦ homOfLE (Fin.le_last _)
          invFun := fun _ ↦ 𝟙 PUnit.unit
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ Subsingleton.elim _ _ } }

private def terminalFin2FullyFaithful : terminalFin2Functor.FullyFaithful where
  preimage {_ _} _ := 𝟙 PUnit.unit
  map_preimage _ := Subsingleton.elim _ _
  preimage_map _ := rfl

private theorem nerve_toUnit_leftAdjoint :
    IsQuasicategoryLeftAdjoint (nerveMap toUnitFunctor) (nerveMap terminalFin2Functor) :=
  isQuasicategoryLeftAdjoint_nerveMap toUnitAdj

/-- The space of left adjoints of `nerveMap terminalFin2Functor` is a contractible Kan complex
and weakly contractible, and every vertex carries a localization functor homotopic to
`nerveMap toUnitFunctor` with equivalent values on every vertex of `nerve (Fin 2)`. -/
theorem localization_leftAdjointSpace_witness :
    let hg : ∃ f, IsQuasicategoryLeftAdjoint f (nerveMap terminalFin2Functor) :=
      ⟨nerveMap toUnitFunctor, nerve_toUnit_leftAdjoint⟩
    (LeftAdjointSpace (nerveMap terminalFin2Functor) hg).KanComplex ∧
      IsWeaklyContractible (LeftAdjointSpace (nerveMap terminalFin2Functor) hg) ∧
      (∀ v : (LeftAdjointSpace (nerveMap terminalFin2Functor) hg) _⦋0⦌,
        IsLocalizationFunctor (LeftAdjointSpace.functor v) ∧
        AreHomotopic (LeftAdjointSpace.functor v) (nerveMap toUnitFunctor) ∧
        ∀ c : (nerve (Fin 2)) _⦋0⦌,
          Nonempty (HomotopyCategory.mk ((LeftAdjointSpace.functor v).app (op ⦋0⦌) c) ≅
            HomotopyCategory.mk ((nerveMap toUnitFunctor).app (op ⦋0⦌) c))) := by
  intro hg
  have hFF : SimplicialMap.IsFullyFaithful (nerveMap terminalFin2Functor) :=
    isFullyFaithful_nerveMap terminalFin2FullyFaithful
  refine ⟨kanComplex_leftAdjointSpace hg, isWeaklyContractible_leftAdjointSpace hg, fun v ↦ ?_⟩
  have hv := LeftAdjointSpace.isQuasicategoryLeftAdjoint_functor v
  exact ⟨LeftAdjointSpace.isLocalizationFunctor_functor hFF v,
    areHomotopic_leftAdjoint hv nerve_toUnit_leftAdjoint,
    fun c ↦ nonempty_iso_leftAdjoint_obj hv nerve_toUnit_leftAdjoint c⟩

/-! ### 3. Negative witness 1: `nerve ℕ` fails colimit existence while `indObjects (nerve ℕ) ℵ₀` succeeds -/

private theorem isKappaFiltered_nerveNat : IsKappaFiltered (nerve ℕ) κ₀ := by
  refine (isKappaFiltered_nerve_iff hκ₀).2 fun B hB ↦ ?_
  have hFin : B.Finite := by
    rw [← Cardinal.lt_aleph0_iff_set_finite]
    exact (hasCardinalLT_iff_cardinal_mk_lt B κ₀).1 hB
  rcases B.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun _ h ↦ h.elim⟩
  · let s := hFin.toFinset
    have hs : s.Nonempty := hFin.toFinset_nonempty.2 hne
    refine ⟨s.max' hs, fun x hx ↦ Finset.le_max' s x (hFin.mem_toFinset.2 hx)⟩

set_option backward.isDefEq.respectTransparency false in
/-- `nerve ℕ` does not admit all `0`-small `ℵ₀`-filtered colimits (its identity diagram has no
upper bound in `ℕ`), so `𝟙 (ulift (nerve ℕ))` is NOT a free `ℵ₀`-filtered cocompletion, while
`indObjects (nerve ℕ) ℵ₀` (Definition 5.3.5.1) IS. -/
theorem nerveNat_not_free_but_indObjects_free :
    ¬ IsFreeKappaFilteredCocompletion.{0, 0, 1} κ₀ (𝟙 (Lift₀₁.obj (nerve ℕ))) ∧
      IsFreeKappaFilteredCocompletion.{0, 0, 1} κ₀
        (indYonedaEmbedding (nerve ℕ) κ₀ hκ₀) := by
  refine ⟨fun hFree ↦ ?_, isFreeCocompletion_indYonedaEmbedding (nerve ℕ) κ₀ hκ₀⟩
  let K := Lift₀₁.obj (nerve ℕ)
  have hKSmall : FunctorToTypes.Small.{0} K :=
    fun _ ↦ small_of_injective ULift.down_injective
  have hKFilt : IsKappaFiltered K κ₀ :=
    (isKappaFiltered_iff_shared K κ₀).2
      ((isKappaFiltered_ulift_iff (nerve ℕ) κ₀).2
        ((isKappaFiltered_iff_shared (nerve ℕ) κ₀).1 isKappaFiltered_nerveNat))
  obtain ⟨c, hc, _⟩ := hFree.admits ⟨hKSmall, hKFilt⟩ (𝟙 K)
  let m : ℕ := (nerveEquiv (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c)).down)
  let x : K _⦋0⦌ := ULift.up (nerveEquiv.symm (m + 1))
  let cx : (Δ[0] : SSet.{1}) ⟶ K := SSet.const x
  let j₀ : (Δ[1] : SSet.{1}) ⟶ simplicialRightCone K :=
    (simplicialJoinStdIso.{1} 0 0).inv ≫
      simplicialJoinBifunctor.map (cx ×ₘ 𝟙 (Δ[0] : SSet.{1}))
  let e : (nerve ℕ) _⦋1⦌ := (SSet.yonedaEquiv (j₀ ≫ c)).down
  have hmap (α : ⦋0⦌ ⟶ ⦋1⦌) :
      (nerve ℕ).map α.op e = (SSet.yonedaEquiv (SSet.stdSimplex.map α ≫ j₀ ≫ c)).down := by
    have hnat : SSet.yonedaEquiv (SSet.stdSimplex.map α ≫ j₀ ≫ c) =
        K.map α.op (SSet.yonedaEquiv (j₀ ≫ c)) := by
      change (j₀ ≫ c).app (op ⦋0⦌) ((Δ[1] : SSet.{1}).map α.op (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
        K.map α.op ((j₀ ≫ c).app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
      exact ConcreteCategory.congr_hom ((j₀ ≫ c).naturality α.op)
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    exact (congrArg ULift.down hnat).symm
  have h0 : e.obj 0 = m + 1 := by
    have hinl : SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) ≫ j₀ ≫ c =
        SSet.const x := by
      have h1 : SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) ≫
          (simplicialJoinStdIso.{1} 0 0).inv = simplicialJoinInl (Δ[0] : SSet.{1}) Δ[0] := by
        rw [← simplicialJoinStdIso_inl, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      have h2 := simplicialJoinInl_naturality cx (𝟙 (Δ[0] : SSet.{1}))
      dsimp only [j₀]
      calc
        _ = (SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) ≫
              (simplicialJoinStdIso.{1} 0 0).inv) ≫
              simplicialJoinBifunctor.map (cx ×ₘ 𝟙 (Δ[0] : SSet.{1})) ≫ c := by
            simp only [Category.assoc]
        _ = (simplicialJoinInl (Δ[0] : SSet.{1}) Δ[0] ≫
              simplicialJoinBifunctor.map (cx ×ₘ 𝟙 (Δ[0] : SSet.{1}))) ≫ c := by
            rw [h1, Category.assoc]
        _ = cx ≫ simplicialRightConeDiagram.app K ≫ c := by
            rw [h2, Category.assoc]; rfl
        _ = SSet.const x := by
            rw [hc, Category.comp_id]
    have hval := congrArg (fun f : (nerve ℕ) _⦋0⦌ ↦ nerveEquiv f)
      (hmap (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌))
    rw [hinl, SSet.yonedaEquiv_const] at hval
    exact hval
  have h1 : e.obj 1 = m := by
    have hinr : SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) ≫ j₀ ≫ c =
        simplicialRightConePoint.app K ≫ c := by
      have h1 : SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) ≫
          (simplicialJoinStdIso.{1} 0 0).inv = simplicialJoinInr (Δ[0] : SSet.{1}) Δ[0] := by
        rw [← simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      have h2 := simplicialJoinInr_naturality cx (𝟙 (Δ[0] : SSet.{1}))
      dsimp only [j₀]
      calc
        _ = (SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) ≫
              (simplicialJoinStdIso.{1} 0 0).inv) ≫
              simplicialJoinBifunctor.map (cx ×ₘ 𝟙 (Δ[0] : SSet.{1})) ≫ c := by
            simp only [Category.assoc]
        _ = (simplicialJoinInr (Δ[0] : SSet.{1}) Δ[0] ≫
              simplicialJoinBifunctor.map (cx ×ₘ 𝟙 (Δ[0] : SSet.{1}))) ≫ c := by
            rw [h1, Category.assoc]
        _ = simplicialRightConePoint.app K ≫ c := by
            rw [h2, Category.id_comp]; rfl
    have hval := congrArg (fun f : (nerve ℕ) _⦋0⦌ ↦ nerveEquiv f)
      (hmap (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌))
    rw [hinr] at hval
    exact hval
  have hle : m + 1 ≤ m := by
    rw [← h0, ← h1]
    exact leOfHom (e.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
  omega

/-! ### 4. Negative witness 2: `Ind_ω(Δ[1])` admits filtered colimits, yet `j₀ : Δ[0] ⟶ Ind_ω(Δ[1])` fails the universal property -/

private abbrev pointVertex0 : Lift₀₁.obj arrow₀ _⦋0⦌ :=
  ULift.up (stdSimplex.obj₀Equiv.symm 0)

private abbrev pointVertex1 : Lift₀₁.obj arrow₀ _⦋0⦌ :=
  ULift.up (stdSimplex.obj₀Equiv.symm 1)

private abbrev j0Map : Lift₀₁.obj (Δ[0] : SSet.{0}) ⟶ indArrow :=
  SSet.const (indArrowYoneda.app (op ⦋0⦌) pointVertex0)

set_option backward.isDefEq.respectTransparency false in
private theorem const_preserves_smallKappaFiltered {B D : SSet.{1}} [D.Quasicategory]
    (d : D _⦋0⦌) :
    PreservesColimitsIndexedBy (smallKappaFilteredShapes.{0, 0, 1} κ₀)
      (SSet.const d : B ⟶ D) := by
  intro K hK q _
  have hW : IsWeaklyContractible K := hK.2.isWeaklyContractible
  have hq : q ≫ (SSet.const d : B ⟶ D) = SSet.const d := SSet.comp_const q d
  rw [hq]
  have hEdge (X : SSet.{1}) (e : X _⦋1⦌) :
      IsIso (HomotopyCategory.homMk (Edge.mk' ((SSet.const d : X ⟶ D).app (op ⦋1⦌) e))) := by
    have hmap : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 := by
      ext i
      fin_cases i <;> rfl
    have hσ : (SSet.const d : X ⟶ D).app (op ⦋1⦌) e = (Edge.id d).edge :=
      congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ ↦ D.map f.op d) hmap
    have haux : ∀ {a b : D _⦋0⦌} (σ : D.Edge a b), a = d → b = d → σ.edge = (Edge.id d).edge →
        IsIso (HomotopyCategory.homMk σ) := by
      intro a b σ ha hb hσ'
      subst ha hb
      have : σ = Edge.id _ := Edge.ext hσ'
      rw [this, HomotopyCategory.homMk_id]
      infer_instance
    exact haux _ (by rw [hσ]; exact (Edge.id d).src_eq) (by rw [hσ]; exact (Edge.id d).tgt_eq) hσ
  exact (isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible hW
    (SSet.const d : K ⟶ D) (hEdge K) (SSet.const d : simplicialJoin K Δ[0] ⟶ D)
    (SSet.comp_const _ _)).2 (hEdge (simplicialJoin K Δ[0]))

private theorem admits_printedPresheaves_arrow :
    AdmitsColimitsIndexedBy (smallKappaFilteredShapes.{0, 0, 1} κ₀) (printedPresheaves arrow₀) := by
  intro K hK p
  let : FunctorToTypes.Small.{0} K := hK.1
  exact exists_colimitDiagram_functorSpaces p

private theorem not_iso_arrow_one_zero :
    IsEmpty (HomotopyCategory.mk pointVertex1 ≅ HomotopyCategory.mk pointVertex0) := by
  refine ⟨fun e ↦ ?_⟩
  let u := (uliftStdIso.{0, 1} ⦋1⦌).hom
  have he := (mapHomotopyCategory u).mapIso e
  let a : (Δ[1] : SSet.{1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let b : (Δ[1] : SSet.{1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have ha : u.app (op ⦋0⦌) pointVertex1 = a := rfl
  have hb : u.app (op ⦋0⦌) pointVertex0 = b := rfl
  have hf : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b :=
    (eqToIso (congrArg HomotopyCategory.mk ha.symm)).hom ≫ he.hom ≫
      (eqToIso (congrArg HomotopyCategory.mk hb)).hom
  have h10 : (1 : Fin 2) ≤ 0 := by
    let G : (Δ[1] : SSet.{1}).HomotopyCategory ⥤ Fin 2 :=
      SSet.Truncated.HomotopyCategory.lift (fun v ↦ stdSimplex.obj₀Equiv v)
        (fun {x y} edge ↦ homOfLE (by
          let e' : (Δ[1] : SSet.{1}).Edge x y := SSet.Edge.ofTruncated edge
          let σ := stdSimplex.objEquiv e'.edge
          have hs : σ.toOrderHom 0 = stdSimplex.obj₀Equiv x := by
            have h0 := e'.src_eq
            change ((Δ[1] : SSet.{1}).map (SimplexCategory.δ 1).op e'.edge) = x at h0
            rw [← h0]
            rfl
          have ht : σ.toOrderHom 1 = stdSimplex.obj₀Equiv y := by
            have h1 := e'.tgt_eq
            change ((Δ[1] : SSet.{1}).map (SimplexCategory.δ 0).op e'.edge) = y at h1
            rw [← h1]
            rfl
          rw [← hs, ← ht]
          exact σ.toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)))
        (fun _ ↦ Subsingleton.elim _ _)
        (fun _ ↦ Subsingleton.elim _ _)
    exact leOfHom (G.map hf)
  exact absurd h10 (by decide)

private theorem const_app_zero {X Y : SSet.{1}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (SSet.const y : X ⟶ Y).app (op ⦋0⦌) x = y := by
  have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
    ext i; fin_cases i; rfl
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [h0, op_id, Y.map_id]
  rfl

/-- The target `indObjects Δ[1] ℵ₀` admits all `0`-small `ℵ₀`-filtered colimits, yet the single-point
map `j₀ : ulift Δ[0] ⟶ indObjects Δ[1] ℵ₀` fails `IsFreeKappaFilteredCocompletion`. -/
theorem pointIntoIndArrow_admits_but_not_free :
    AdmitsColimitsIndexedBy (smallKappaFilteredShapes.{0, 0, 1} κ₀) indArrow ∧
      ¬ IsFreeKappaFilteredCocompletion.{0, 0, 1} κ₀ j0Map := by
  refine ⟨(admitsColimitsIndexedBy_smallKappaFilteredShapes_iff hκ₀).2
      (hasSmallKappaFilteredColimits_indObjects arrow₀ hκ₀), fun hFree ↦ ?_⟩
  let f : indArrow ⟶ printedPresheaves arrow₀ := (indObjects arrow₀ κ₀).ι
  let g : indArrow ⟶ printedPresheaves arrow₀ :=
    SSet.const ((printedYonedaEmbedding arrow₀).app (op ⦋0⦌) pointVertex0)
  have hf : PreservesColimitsIndexedBy (smallKappaFilteredShapes.{0, 0, 1} κ₀) f :=
    (preservesColimitsIndexedBy_smallKappaFilteredShapes_iff
      (hasSmallKappaFilteredColimits_indObjects_indKanExtension arrow₀ κ₀ hκ₀) f).2
      (isSmallKappaContinuous_indObjects_ι arrow₀ κ₀ hκ₀)
  have hg : PreservesColimitsIndexedBy (smallKappaFilteredShapes.{0, 0, 1} κ₀) g :=
    const_preserves_smallKappaFiltered _
  have hfg_eq : j0Map ≫ f = j0Map ≫ g := by
    rw [j0Map, SSet.const_comp, SSet.const_comp]
    congr 1
    rw [const_app_zero]
    exact congrArg (fun k ↦ k.app (op ⦋0⦌) pointVertex0) (indYonedaEmbedding_ι arrow₀ κ₀ hκ₀)
  have hHom : AreHomotopic f g :=
    hFree.areHomotopic_of_comp admits_printedPresheaves_arrow hf hg
      (hfg_eq ▸ AreHomotopic.refl _)
  obtain ⟨iso⟩ := (areHomotopic_iff_nonempty_iso f g).1 hHom
  let y1 : indArrow _⦋0⦌ := indArrowYoneda.app (op ⦋0⦌) pointVertex1
  have heval := (mapHomotopyCategory (evalAtVertex y1 (printedPresheaves arrow₀))).mapIso iso
  have hfe : (evalAtVertex y1 (printedPresheaves arrow₀)).app (op ⦋0⦌)
      (functionSpaceVertexEquiv indArrow (printedPresheaves arrow₀) f) =
      (printedYonedaEmbedding arrow₀).app (op ⦋0⦌) pointVertex1 := by
    have h1 : (evalAtVertex y1 (printedPresheaves arrow₀)).app (op ⦋0⦌)
        (functionSpaceVertexEquiv indArrow (printedPresheaves arrow₀) f) = f.app (op ⦋0⦌) y1 := by
      have hu : uncurry (SSet.yonedaEquiv.symm
          (functionSpaceVertexEquiv indArrow (printedPresheaves arrow₀) f)) = fst _ _ ≫ f := by
        have h₀ : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{1}) ⟶ Δ[0]) = 𝟙 _ :=
          stdSimplex.isTerminalObj₀.hom_ext _ _
        simpa only [h₀, Category.id_comp] using uncurry_functionSpaceDiagramPoint f Δ[0]
      rw [← Equiv.apply_symm_apply SSet.yonedaEquiv (functionSpaceVertexEquiv _ _ f),
        ← SSet.yonedaEquiv_comp, comp_evalAtVertex, hu, CartesianMonoidalCategory.lift_fst_assoc,
        SSet.const_comp, SSet.yonedaEquiv_const]
    exact h1.trans (congrArg (fun k ↦ k.app (op ⦋0⦌) pointVertex1) (indYonedaEmbedding_ι arrow₀ κ₀ hκ₀))
  have hge : (evalAtVertex y1 (printedPresheaves arrow₀)).app (op ⦋0⦌)
      (functionSpaceVertexEquiv indArrow (printedPresheaves arrow₀) g) =
      (printedYonedaEmbedding arrow₀).app (op ⦋0⦌) pointVertex0 := by
    have h1 : (evalAtVertex y1 (printedPresheaves arrow₀)).app (op ⦋0⦌)
        (functionSpaceVertexEquiv indArrow (printedPresheaves arrow₀) g) = g.app (op ⦋0⦌) y1 := by
      have hu : uncurry (SSet.yonedaEquiv.symm
          (functionSpaceVertexEquiv indArrow (printedPresheaves arrow₀) g)) = fst _ _ ≫ g := by
        have h₀ : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{1}) ⟶ Δ[0]) = 𝟙 _ :=
          stdSimplex.isTerminalObj₀.hom_ext _ _
        simpa only [h₀, Category.id_comp] using uncurry_functionSpaceDiagramPoint g Δ[0]
      rw [← Equiv.apply_symm_apply SSet.yonedaEquiv (functionSpaceVertexEquiv _ _ g),
        ← SSet.yonedaEquiv_comp, comp_evalAtVertex, hu, CartesianMonoidalCategory.lift_fst_assoc,
        SSet.const_comp, SSet.yonedaEquiv_const]
    exact h1.trans (const_app_zero _ y1)
  change HomotopyCategory.mk ((evalAtVertex y1 _).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ f)) ≅
    HomotopyCategory.mk ((evalAtVertex y1 _).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ g)) at heval
  rw [hfe, hge] at heval
  let : (Lift₀₁.obj arrow₀).Quasicategory := (quasicategory_ulift_iff arrow₀).2 inferInstance
  obtain ⟨hFF⟩ := (printedYonedaEmbedding_isFullyFaithful arrow₀).ordinary
  exact not_iso_arrow_one_zero.false (hFF.preimageIso heval)

end

end HigherToposTheory.Examples.IndCanonicalRepresentative
