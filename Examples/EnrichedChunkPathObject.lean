module

import HigherToposTheory.Chapter4.EnrichedChunkPathObject
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment

/-! HTT A.3.4.7–8 on two different spans of the constant two-point simplicial set.
The right endpoint of their comparison interchanges the two vertices. -/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory
open HigherToposTheory HigherToposTheory.EnrichedChunkPathObject
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

local instance : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf _

attribute [local instance] kanQuillenModelCategory

private abbrev discrete := SimplicialObject.const (Type 0)
private abbrev labels := discrete.obj Bool

private def swapLabels : labels ≅ labels :=
  discrete.mapIso ((Equiv.mk Bool.not Bool.not Bool.not_not Bool.not_not).toIso)

private def chunk : ObjectProperty SSet.{0} := fun X ↦ X = labels
private abbrev labelObject : chunk.FullSubcategory := ⟨labels, rfl⟩

private theorem labelPair_fibration (l r : labels ⟶ labels) :
    Fibration (prod.lift l r) := by
  let e := PreservesLimitPair.iso discrete Bool Bool
  let p : labels ⟶ discrete.obj (Bool ⨯ Bool) :=
    prod.lift l r ≫ e.inv
  let : Fibration p := SSet.fibration_of_const _
  have he : prod.lift l r = p ≫ e.hom := by simp [p]
  rw [he]
  infer_instance

private instance : IsFibrant labels := by
  let h := Functor.isTerminalConst (SimplexCategoryᵒᵖ) Types.isTerminalPUnit
  exact (isFibrant_iff_of_isTerminal (h.from labels) h).2 (SSet.fibration_of_const _)

private instance : IsCofibrant labels :=
  (isCofibrant_iff _).2 ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance)

private theorem labelBifibrant : IsCofibrant labels ∧ IsFibrant labels :=
  ⟨inferInstance, inferInstance⟩

private def straight : Paths chunk :=
  ⟨⟨labelObject, labelObject, labelObject, 𝟙 labels, 𝟙 labels⟩,
    ⟨labelBifibrant, labelBifibrant, labelBifibrant,
      inferInstanceAs (WeakEquivalence (𝟙 labels)), inferInstanceAs (WeakEquivalence (𝟙 labels)),
      labelPair_fibration _ _⟩⟩

private def twisted : Paths chunk :=
  ⟨⟨labelObject, labelObject, labelObject, 𝟙 labels, swapLabels.hom⟩,
    ⟨labelBifibrant, labelBifibrant, labelBifibrant,
      inferInstanceAs (WeakEquivalence (𝟙 labels)), inferInstanceAs (WeakEquivalence swapLabels.hom),
      labelPair_fibration _ _⟩⟩

private def move : 𝟙_ SSet.{0} ⟶ (twisted ⟶[SSet.{0}] straight) :=
  Span.homLift (eHomEquiv SSet.{0} (𝟙 labels)) (eHomEquiv SSet.{0} (𝟙 labels))
    (eHomEquiv SSet.{0} swapLabels.hom)
    (by
      change eHomEquiv SSet.{0} (𝟙 labels) ≫ eHomWhiskerLeft SSet.{0} labels (𝟙 labels) =
        eHomEquiv SSet.{0} (𝟙 labels) ≫ eHomWhiskerRight SSet.{0} (𝟙 labels) labels
      rw [eHomWhiskerLeft_id, eHomWhiskerRight_id])
    (by
      change eHomEquiv SSet.{0} (𝟙 labels) ≫ eHomWhiskerLeft SSet.{0} labels (𝟙 labels) =
        eHomEquiv SSet.{0} swapLabels.hom ≫ eHomWhiskerRight SSet.{0} swapLabels.hom labels
      rw [eHomWhiskerLeft_id, Category.comp_id]
      have h : swapLabels.hom ≫ swapLabels.hom = 𝟙 labels := by
        change discrete.map _ ≫ discrete.map _ = _
        rw [← discrete.map_comp, ← discrete.map_id]
        congr 1
        exact ConcreteCategory.hom_ext _ _ Bool.not_not
      rw [← h, eHomEquiv_comp, eHomWhiskerRight, tensorHom_def'_assoc,
        leftUnitor_inv_naturality_assoc])

private theorem swap_moves_false : swapLabels.hom.app (Opposite.op ⦋0⦌) false = true := rfl

/-- The two actual projections of the same span map distinguish the moving label. -/
example :
    move ≫ leftEndpoint.map twisted straight = eHomEquiv SSet.{0} (𝟙 labels) ∧
    move ≫ rightEndpoint.map twisted straight ≠ move ≫ leftEndpoint.map twisted straight := by
  have hl : move ≫ leftEndpoint.map twisted straight = eHomEquiv SSet.{0} (𝟙 labels) :=
    Span.homLift_left ..
  have hr : move ≫ rightEndpoint.map twisted straight = eHomEquiv SSet.{0} swapLabels.hom :=
    Span.homLift_right ..
  refine ⟨hl, fun e ↦ ?_⟩
  rw [hr, hl] at e
  have he : swapLabels.hom = 𝟙 labels := (eHomEquiv SSet.{0}).injective e
  have hm : swapLabels.hom.app (Opposite.op ⦋0⦌) false = false :=
    ConcreteCategory.congr_hom (NatTrans.congr_app he (Opposite.op ⦋0⦌)) false
  rw [swap_moves_false] at hm
  exact Bool.noConfusion hm

/-- On this full subcategory the product maps of pairs of arrows are already
fibrations, so the first factor can be the identity of the apex. -/
private def factorization : ProductFactorization chunk where
  apex := Span.apexFunctor
  i X := 𝟙 X.apex.obj
  p X := X.joint
  fac X := Category.id_comp _
  trivial_i X := ⟨mem_cofibrations (𝟙 X.apex.obj), mem_weakEquivalences (𝟙 X.apex.obj)⟩
  fibration_p X := by
    rcases X with ⟨⟨A, ha⟩, ⟨B, hb⟩, ⟨C, hc⟩, l, r⟩
    change A = labels at ha
    change B = labels at hb
    change C = labels at hc
    subst A B C
    exact labelPair_fibration l r
  natural_i X Y := by
    simp [Span.apexFunctor]
    exact (Category.comp_id _).symm
  natural_left X Y := by
    change _ ≫ eHomWhiskerLeft SSet.{0} X.apex.obj (Y.joint ≫ prod.fst) =
      _ ≫ eHomWhiskerRight SSet.{0} (X.joint ≫ prod.fst) Y.left.obj
    rw [prod.lift_fst, prod.lift_fst]
    exact Span.comm_left X Y
  natural_right X Y := by
    change _ ≫ eHomWhiskerLeft SSet.{0} X.apex.obj (Y.joint ≫ prod.snd) =
      _ ≫ eHomWhiskerRight SSet.{0} (X.joint ≫ prod.snd) Y.right.obj
    rw [prod.lift_snd, prod.lift_snd]
    exact Span.comm_right X Y

private def labelsBifibrant : BifibrantChunk chunk := ⟨labels, rfl, labelBifibrant⟩

/-- The chosen section sends the object to the straight span. -/
example : (sectionFunctor factorization).obj labelsBifibrant = straight := by
  apply Subtype.ext
  change Span.mk labelObject labelObject labelObject
    (prod.lift (𝟙 labels) (𝟙 labels) ≫ prod.fst)
    (prod.lift (𝟙 labels) (𝟙 labels) ≫ prod.snd) = _
  rw [prod.lift_fst, prod.lift_snd]
  rfl
