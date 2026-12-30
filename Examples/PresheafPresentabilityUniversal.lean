module

import HigherToposTheory.Chapter5.PresheafPresentabilityUniversal
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter4.FiniteColimits
import all HigherToposTheory.Chapter5.PresheafUniversalProperty

/-!
# Examples for presentability and the universal property of presheaf ∞-categories

Concrete positive and negative/boundary witnesses for **HTT Remark 5.5.3.7**:

1. **Positive witness (`S = Δ[0]`, spaces)**: `printedPresheaves (Δ[0] : SSet.{0})` and
   `spaces.{0}` are presentable, `presheaves.pointIso.{0}` identifies `𝒫(Δ[0]) ≅ 𝒮`, and
   the universal property yields both the categorical equivalence
   `Fun^L(𝒫(Δ[0]), spaces.{0}) ⟶ Fun(L(Δ[0]), spaces.{0})` and the canonical bijection
   on homotopy classes of functors.
2. **Positive witness (`S = Δ[1]`, walking arrow into `spaces.{0}`)**: `𝒫(Δ[1])` is
   presentable and `ω`-accessible; a concrete non-constant arrow `∅ → *` in `spaces.{0}`
   extends uniquely up to homotopy to a small-colimit-preserving functor `𝒫(Δ[1]) ⟶ spaces.{0}`,
   and the pushforward along `δ 0 : Δ[0] ⟶ Δ[1]` satisfies left naturality of the adjunction
   bijection.
3. **Negative/boundary witness 1 (necessity of small-colimit preservation)**: on
   `𝒫(Δ[0]) ⟶ spaces.{0}`, the identity/evaluation functor `presheaves.pointIso.{0}.hom` and
   the constant functor at the one-point space have identical restrictions along
   `printedYonedaEmbedding (Δ[0] : SSet.{0})`, yet are NOT homotopic (`¬ AreHomotopic`).
   Thus the colimit-preservation hypothesis cannot be dropped from Theorem 5.1.5.6.
4. **Negative/boundary witness 2 (necessity of presentability / small colimits on target `D`)**:
   the discrete two-point quasicategory `D = nerve (Discrete (ULift.{1} Bool))` has no initial
   object, hence fails `AdmitsSmallColimits` and `IsPresentableQuasicategory`. Every
   small-colimit-preserving functor `𝒫(Δ[0]) ⟶ D` is impossible (so `Fun^L(𝒫(Δ[0]), D)` is
   empty), whereas `Fun(L(Δ[0]), D)` is nonempty, so `yonedaRestriction` is NOT a categorical
   equivalence.
-/

open CategoryTheory Limits MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory HigherToposTheory.PresheafPresentabilityUniversal
open scoped Simplicial

namespace HigherToposTheory.Examples.PresheafPresentabilityUniversal

noncomputable section

/-- Explicit degreewise-small initial simplicial set in `SSet.{1}`. -/
private def emptySSet : SSet.{1} where
  obj _ := PEmpty.{2}
  map _ := TypeCat.ofHom PEmpty.elim
  map_id _ := by apply ConcreteCategory.hom_ext; intro x; exact PEmpty.elim x
  map_comp _ _ := by apply ConcreteCategory.hom_ext; intro x; exact PEmpty.elim x

private def isInitial_emptySSet : IsInitial emptySSet :=
  IsInitial.ofUniqueHom
    (fun Y ↦ { app := fun _ ↦ TypeCat.ofHom PEmpty.elim,
               naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro x; exact PEmpty.elim x })
    (fun _ _ ↦ by apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; exact PEmpty.elim x)

private theorem small_emptySSet : FunctorToTypes.Small.{0} emptySSet :=
  fun _ ↦ small_of_injective (f := (PEmpty.elim : PEmpty.{2} → PEmpty.{1}))
    (fun x ↦ PEmpty.elim x)

/-- Canonical isomorphism `(SSet.uliftFunctor.{1, 0}).obj Δ[n] ≅ Δ[n]` in `SSet.{1}`. -/
private def uliftStdSimplexIso (n : ℕ) :
    (SSet.uliftFunctor.{1, 0}).obj (Δ[n] : SSet.{0}) ≅ (Δ[n] : SSet.{1}) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x.down)
      invFun := fun x ↦ ULift.up (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x))
      left_inv := fun ⟨x⟩ ↦ by
        dsimp only
        rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
      right_inv := fun x ↦ by
        dsimp only
        rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply] })
    (fun _ ↦ by
      apply ConcreteCategory.hom_ext
      rintro ⟨x⟩
      apply SSet.stdSimplex.objEquiv.injective
      change _ ≫ SSet.stdSimplex.objEquiv x = SSet.stdSimplex.objEquiv ((Δ[n] : SSet.{0}).map _ x)
      rfl)

/-! ### 1. Positive witness: `S = Δ[0]` and `spaces.{0}` -/

/-- `𝒫(Δ[0])` is presentable and compactly generated (`ω`-accessible). -/
example : IsPresentableQuasicategory.{0, 1} (printedPresheaves (Δ[0] : SSet.{0})) :=
  isPresentableQuasicategory_printedPresheaves (Δ[0] : SSet.{0})

/-- `spaces.{0}` is presentable via `presheaves.pointIso : 𝒫(Δ[0]) ≅ spaces.{0}`. -/
example : IsPresentableQuasicategory.{0, 1} spaces.{0} :=
  isPresentableQuasicategory_spaces.{0}

/-- Theorem 5.1.5.6 categorical equivalence for `S = Δ[0]` and presentable target `spaces.{0}`. -/
example : categoricalEquivalences
    (PresheafUniversalProperty.yonedaRestriction (Δ[0] : SSet.{0}) spaces.{0}) :=
  categoricalEquivalences_printedYonedaRestriction_of_isPresentable
    (Δ[0] : SSet.{0}) isPresentableQuasicategory_spaces.{0}

/-- Canonical homotopy-class bijection for `S = Δ[0]` and `D = spaces.{0}`. -/
example :
    ColimitPreservingHomotopyClass.{0, 1} (printedPresheaves (Δ[0] : SSet.{0})) spaces.{0} ≃
      FunctorHomotopyClass ((SSet.uliftFunctor.{1, 0}).obj (Δ[0] : SSet.{0})) spaces.{0} :=
  printedYonedaHomotopyEquiv (Δ[0] : SSet.{0}) spaces.{0} isPresentableQuasicategory_spaces.{0}

/-! ### 2. Positive witness: `S = Δ[1]` with a non-constant arrow `∅ → *` in `spaces.{0}` -/

/-- `𝒫(Δ[1])` is presentable and `ω`-accessible. -/
example : IsPresentableQuasicategory.{0, 1} (printedPresheaves (Δ[1] : SSet.{0})) ∧
    IsKappaAccessibleQuasicategory.{1, 0, 0} (printedPresheaves (Δ[1] : SSet.{0}))
      Cardinal.aleph0.{0} :=
  ⟨isPresentableQuasicategory_printedPresheaves (Δ[1] : SSet.{0}),
    isCompactlyGenerated_printedPresheaves (Δ[1] : SSet.{0})⟩

/-- The concrete non-constant edge `∅ → *` in `spaces.{0}` induced by the empty function
`PEmpty.{1} ⟶ PUnit.{1}`. -/
private def emptyToPointEdge :
    (SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0}) ⟶ spaces.{0} :=
  (uliftStdSimplexIso 1).hom ≫
    SSet.yonedaEquiv.symm
      (spacesEdgeOfHom (discreteKanFunctor.map (TypeCat.ofHom PEmpty.elim :
        (PEmpty.{1} : Type 0) ⟶ (PUnit.{1} : Type 0)))).edge

/-- The concrete non-constant diagram `∅ → *` on `Δ[1]` extends, uniquely up to homotopy,
to a small-colimit-preserving functor `𝒫(Δ[1]) ⟶ spaces.{0}`. -/
theorem arrow_emptyToPoint_unique_extension :
    ∃ F : printedPresheaves (Δ[1] : SSet.{0}) ⟶ spaces.{0},
      PresheafUniversalProperty.PreservesSmallColimits F ∧
      AreHomotopic (printedYonedaEmbedding (Δ[1] : SSet.{0}) ≫ F) emptyToPointEdge ∧
      ∀ F' : printedPresheaves (Δ[1] : SSet.{0}) ⟶ spaces.{0},
        PresheafUniversalProperty.PreservesSmallColimits F' →
        AreHomotopic (printedYonedaEmbedding (Δ[1] : SSet.{0}) ≫ F') emptyToPointEdge →
        AreHomotopic F F' := by
  obtain ⟨F, hF, hFext⟩ := exists_printed_colimitPreserving_extension_of_isPresentable
    (Δ[1] : SSet.{0}) isPresentableQuasicategory_spaces.{0} emptyToPointEdge
  exact ⟨F, hF, hFext, fun F' hF' hF'ext ↦
    areHomotopic_of_printedYoneda_comp_of_isPresentable (Δ[1] : SSet.{0})
      isPresentableQuasicategory_spaces.{0} hF hF' (hFext.trans hF'ext.symm)⟩

/-- Left naturality of the adjunction bijection along `δ 0 : Δ[0] ⟶ Δ[1]`. -/
example (F : ColimitPreservingHomotopyClass.{0, 1}
    (PresheafAmbient.presheaves.{0, 0} (Δ[1] : SSet.{0}))
    (PresheafAmbient.presheaves.{0, 0} (Δ[0] : SSet.{0}))) :
    yonedaHomotopyEquiv.{0, 0} (Δ[0] : SSet.{0})
        (PresheafAmbient.presheaves.{0, 0} (Δ[0] : SSet.{0}))
        (isPresentableQuasicategory_ambientPresheaves.{0, 0} (Δ[0] : SSet.{0}))
        (ColimitPreservingHomotopyClass.comp
          (ColimitPreservingHomotopyClass.mk
            (presheafPushforward.{0, 0} (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]))
            (preservesSmallColimits_presheafPushforward.{0, 0} _)) F) =
      FunctorHomotopyClass.precomp
        (ambientSourceMap.{0, 0} (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]))
        (yonedaHomotopyEquiv.{0, 0} (Δ[1] : SSet.{0})
          (PresheafAmbient.presheaves.{0, 0} (Δ[0] : SSet.{0}))
          (isPresentableQuasicategory_ambientPresheaves.{0, 0} (Δ[0] : SSet.{0})) F) :=
  yonedaHomotopyEquiv_natural_left.{0, 0}
    (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1])
    (isPresentableQuasicategory_ambientPresheaves.{0, 0} (Δ[0] : SSet.{0})) F

/-! ### 3. Negative/boundary witness 1: colimit preservation cannot be dropped -/

/-- The one-point space has no morphism to the empty space in `h(spaces.{0})`. -/
private theorem no_hom_onePoint_to_empty :
    IsEmpty (HomotopyCategory.mk (spaces.ofKan onePointSpace.{0}) ⟶
      HomotopyCategory.mk (spaces.ofKan (discreteKan PEmpty.{1}))) := by
  refine ⟨fun m ↦ ?_⟩
  let φ : π₀ (spaces.vertexEquiv (spaces.ofKan onePointSpace.{0})).obj →
      π₀ (spaces.vertexEquiv (spaces.ofKan (discreteKan PEmpty.{1}))).obj :=
    spacesπ₀.map m
  have h1 : spaces.vertexEquiv (spaces.ofKan onePointSpace.{0}) = onePointSpace.{0} :=
    spaces.vertexEquiv_ofKan _
  have h2 : spaces.vertexEquiv (spaces.ofKan (discreteKan PEmpty.{1})) = discreteKan PEmpty.{1} :=
    spaces.vertexEquiv_ofKan _
  let pt : π₀ (spaces.vertexEquiv (spaces.ofKan onePointSpace.{0})).obj :=
    h1 ▸ π₀.mk (X := onePointSpace.{0}.obj) PUnit.unit
  exact PEmpty.elim (π₀DiscreteKanEquiv PEmpty.{1} (h2 ▸ φ pt))

/-- **Boundary witness 1**: `presheaves.pointIso.{0}.hom` and the constant functor at
`printedPointYonedaValue.{0}` agree strictly on `printedYonedaEmbedding (Δ[0] : SSet.{0})`,
yet are NOT homotopic. Dropping `PreservesSmallColimits` breaks uniqueness in HTT 5.1.5.6. -/
theorem colimitPreservation_necessary :
    ∃ F₁ F₂ : printedPresheaves (Δ[0] : SSet.{0}) ⟶ spaces.{0},
      printedYonedaEmbedding (Δ[0] : SSet.{0}) ≫ F₁ =
        printedYonedaEmbedding (Δ[0] : SSet.{0}) ≫ F₂ ∧
      ¬ AreHomotopic F₁ F₂ := by
  let F₁ : printedPresheaves (Δ[0] : SSet.{0}) ⟶ spaces.{0} := presheaves.pointIso.{0}.hom
  let F₂ : printedPresheaves (Δ[0] : SSet.{0}) ⟶ spaces.{0} :=
    SSet.const printedPointYonedaValue.{0}
  refine ⟨F₁, F₂, ?_, ?_⟩
  · -- Both composites out of the terminal simplicial set `ulift Δ[0]` hit the same vertex.
    let e := uliftStdSimplexIso 0
    apply (cancel_epi e.inv).1
    apply SSet.yonedaEquiv.injective
    have h₁ : SSet.yonedaEquiv (e.inv ≫ (printedYonedaEmbedding (Δ[0] : SSet.{0}) ≫ F₁)) =
        printedPointYonedaValue.{0} := by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      change presheaves.pointIso.{0}.hom.app (op ⦋0⦌)
        (SSet.yonedaEquiv (e.inv ≫ printedYonedaEmbedding (Δ[0] : SSet.{0}))) =
        presheaves.pointIso.{0}.hom.app (op ⦋0⦌)
          (printedYonedaVertex (stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 1)))
      congr 1
      have hYon : SSet.yonedaEquiv (e.inv ≫ printedYonedaEmbedding (Δ[0] : SSet.{0})) =
          (printedYonedaEmbedding (Δ[0] : SSet.{0})).app (op ⦋0⦌) (SSet.yonedaEquiv e.inv) :=
        SSet.yonedaEquiv_comp e.inv (printedYonedaEmbedding (Δ[0] : SSet.{0}))
      have hPt : SSet.yonedaEquiv e.inv =
          ULift.up (stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 1)) := by
        apply ULift.ext
        exact stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
      exact hYon.trans (congrArg ((printedYonedaEmbedding (Δ[0] : SSet.{0})).app (op ⦋0⦌)) hPt)
    have h₂ : SSet.yonedaEquiv (e.inv ≫ (printedYonedaEmbedding (Δ[0] : SSet.{0}) ≫ F₂)) =
        printedPointYonedaValue.{0} := by
      rw [SSet.comp_const, SSet.comp_const, SSet.yonedaEquiv_const]
    exact h₁.trans h₂.symm
  · intro hHom
    let : FunctorToTypes.Small.{0} emptySSet := small_emptySSet
    obtain ⟨c, _, hc⟩ := admitsSmallColimits_printedPresheaves (Δ[0] : SSet.{0})
      (isInitial_emptySSet.to _)
    have hcF₁ : IsColimitDiagram (c ≫ F₁) :=
      PreservesColimitsIndexedBy.of_categoricalEquivalences smallShapes.{0, 1}
        (categoricalEquivalences.of_isIso presheaves.pointIso.{0}.hom) small_emptySSet c hc
    have hInitF₁ : LeanFormalizations.Quasicategories.IsInitial spaces.{0}
        (colimitConeApex (c ≫ F₁)) :=
      (isColimitDiagram_iff_isInitial_of_isInitial isInitial_emptySSet (c ≫ F₁)).1 hcF₁
    have hApexEq : colimitConeApex (c ≫ F₁) = F₁.app (op ⦋0⦌) (colimitConeApex c) := rfl
    rw [hApexEq] at hInitF₁
    obtain ⟨eObj⟩ := hHom.nonempty_iso_app (colimitConeApex c)
    have hF₂val : F₂.app (op ⦋0⦌) (colimitConeApex c) = printedPointYonedaValue.{0} := by
      simp [F₂, SSet.const_app]
    rw [hF₂val] at eObj
    have hHInit : SimplicialMap.IsHInitial (F₁.app (op ⦋0⦌) (colimitConeApex c)) :=
      (SimplicialMap.isHInitial_iff_isInitial _).2 hInitF₁
    obtain ⟨hi⟩ := hHInit.isInitial_homotopyCategory
    let m : HomotopyCategory.mk (F₁.app (op ⦋0⦌) (colimitConeApex c)) ⟶
        HomotopyCategory.mk (spaces.ofKan (discreteKan PEmpty.{1})) :=
      hi.to _
    exact no_hom_onePoint_to_empty.false
      (printedPointYonedaIsoOnePoint.{0}.inv ≫ eObj.inv ≫ m)

/-! ### 4. Negative/boundary witness 2: presentability / small colimits on `D` cannot be dropped -/

/-- The discrete two-point quasicategory `{false, true}` in `SSet.{1}`. -/
private abbrev twoPointQuasicategory : SSet.{1} := nerve (Discrete (ULift.{1} Bool))

/-- `twoPointQuasicategory` has no initial vertex. -/
private theorem not_isInitial_twoPointQuasicategory (x : twoPointQuasicategory _⦋0⦌) :
    ¬ LeanFormalizations.Quasicategories.IsInitial twoPointQuasicategory x := by
  intro hx
  let c : Discrete (ULift.{1} Bool) := nerveEquiv x
  have hc : nerveEquiv.symm c = x := Equiv.symm_apply_apply nerveEquiv x
  obtain ⟨hi⟩ := (isInitial_nerve_iff_nonempty_isInitial c).1 (hc ▸ hx)
  have hne : c.as.down ≠ !c.as.down := by cases c.as.down <;> decide
  exact hne (congrArg ULift.down
    (Discrete.eq_of_hom (hi.to (Discrete.mk (ULift.up (!c.as.down))))))

/-- **Boundary witness 2a**: `twoPointQuasicategory` fails `AdmitsSmallColimits` and
`IsPresentableQuasicategory`. -/
theorem twoPointQuasicategory_not_isPresentable :
    ¬ PresheafAmbient.AdmitsSmallColimits.{0, 1} twoPointQuasicategory ∧
    ¬ IsPresentableQuasicategory.{0, 1} twoPointQuasicategory := by
  have hNotCol : ¬ PresheafAmbient.AdmitsSmallColimits.{0, 1} twoPointQuasicategory := by
    intro hCol
    let : FunctorToTypes.Small.{0} emptySSet := small_emptySSet
    obtain ⟨c, _, hc⟩ := hCol (isInitial_emptySSet.to twoPointQuasicategory)
    exact not_isInitial_twoPointQuasicategory (colimitConeApex c)
      ((isColimitDiagram_iff_isInitial_of_isInitial isInitial_emptySSet c).1 hc)
  exact ⟨hNotCol, fun hPres ↦ hNotCol hPres.2⟩

/-- **Boundary witness 2b**: there is no small-colimit-preserving functor
`𝒫(Δ[0]) ⟶ twoPointQuasicategory`, and hence `yonedaRestriction` is NOT a categorical
equivalence when the target is not presentable (fails small colimits). -/
theorem yonedaRestriction_not_categoricalEquivalence_twoPoint :
    (∀ F : printedPresheaves (Δ[0] : SSet.{0}) ⟶ twoPointQuasicategory,
      ¬ PresheafUniversalProperty.PreservesSmallColimits F) ∧
    ¬ categoricalEquivalences
        (PresheafUniversalProperty.yonedaRestriction (Δ[0] : SSet.{0}) twoPointQuasicategory) := by
  have hNoColim : ∀ F : printedPresheaves (Δ[0] : SSet.{0}) ⟶ twoPointQuasicategory,
      ¬ PresheafUniversalProperty.PreservesSmallColimits F := by
    intro F hF
    let : FunctorToTypes.Small.{0} emptySSet := small_emptySSet
    obtain ⟨c, _, hc⟩ := admitsSmallColimits_printedPresheaves (Δ[0] : SSet.{0})
      (isInitial_emptySSet.to _)
    exact not_isInitial_twoPointQuasicategory (colimitConeApex (c ≫ F))
      ((isColimitDiagram_iff_isInitial_of_isInitial isInitial_emptySSet (c ≫ F)).1 (hF c hc))
  refine ⟨hNoColim, fun hCat ↦ ?_⟩
  have hEss : (mapHomotopyCategory
      (PresheafUniversalProperty.yonedaRestriction (Δ[0] : SSet.{0}) twoPointQuasicategory)).EssSurj :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hCat)).2
  let g : (SSet.uliftFunctor.{1, 0}).obj (Δ[0] : SSet.{0}) ⟶ twoPointQuasicategory :=
    SSet.const (nerveEquiv.symm (Discrete.mk (ULift.up true)))
  obtain ⟨v, _⟩ := hEss.mem_essImage (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ g))
  let v₀ := HomotopyCategory.objEquiv v
  let F := (functionSpaceVertexEquiv (printedPresheaves (Δ[0] : SSet.{0}))
    twoPointQuasicategory).symm v₀.val
  have hF : PresheafUniversalProperty.PreservesSmallColimits F :=
    (mem_fullSubcategory_obj_zero _ v₀.val).1 v₀.property
  exact hNoColim F hF

end

end HigherToposTheory.Examples.PresheafPresentabilityUniversal
