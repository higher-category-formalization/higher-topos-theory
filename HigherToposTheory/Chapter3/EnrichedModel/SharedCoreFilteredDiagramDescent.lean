module

public import HigherToposTheory.Chapter3.EnrichedModel.SharedCoreModelExcellence

import all HigherToposTheory.Chapter1.CardinalAccessibleSurjectivity
import all HigherToposTheory.Chapter3.EnrichedModel.CompatibleEnlargementStability
import all HigherToposTheory.Chapter3.EnrichedModel.SharedCoreModelTests
import all HigherToposTheory.Chapter3.EnrichedModel.SharedCoreTwoOutOfThree
import HigherToposTheory.Chapter1.PresentableArrowCategories
import HigherToposTheory.Chapter1.CellTreeSaturation
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Presentable.Presheaf

/-! # Coherent descent of diagrams of enlarged weak equivalences -/

@[expose] public section

open CategoryTheory Limits MorphismProperty Cardinal.SharplyLT

namespace HigherToposTheory.EnrichedModel

universe w u

section DiagramTests

variable {M : Type u} [Category.{w} M] {K : Type w} [SmallCategory K]

/-- Evaluation preserves presentability at a regular rank above the number
of morphisms of the shape. -/
theorem evaluation_preservesCardinalPresentable_of_small_shape
    (ρ : Cardinal.{w}) [Fact ρ.IsRegular] [IsCardinalLocallyPresentable M ρ]
    [HasLimitsOfSize.{w, w} M] (hK : HasCardinalLT (Arrow K) ρ) (k : K) :
    ((evaluation K M).obj k).PreservesCardinalPresentable ρ := by
  let R := evaluationRightAdjoint M k
  have : R.IsCardinalAccessible ρ := by
    constructor
    intro J _ _
    apply preservesColimitsOfShape_of_evaluation
    intro t
    have hHom : HasCardinalLT (t ⟶ k) ρ := hK.of_injective CategoryTheory.Arrow.mk (Arrow.mk_injective t k)
    have hIndex : HasCardinalLT (Arrow (Discrete (t ⟶ k))) ρ :=
      (hasCardinalLT_arrow_iff_of_isThin _ _ (Fact.out : ρ.IsRegular).aleph0_le).2
        ((hasCardinalLT_iff_of_equiv discreteEquiv _).2 hHom)
    have := preservesColimitsOfShape_lim_of_isCardinalFiltered (M := M) ρ hIndex J
    change PreservesColimitsOfShape J (Functor.const (Discrete (t ⟶ k)) ⋙ (lim : _ ⥤ M))
    infer_instance
  exact ⟨fun X hX ↦
    (evaluationAdjunctionLeft (D := M) k).isCardinalPresentable_leftAdjoint_obj ρ X⟩

/-- A pointwise family of weak tests admits one coherent filtered presentation
of the entire diagram, with every evaluation satisfying the tests at each
presentable stage. -/
theorem exists_joint_surjectivity_presentation
    {ι : Type w} {ρ μ : Cardinal.{w}} [Fact ρ.IsRegular] [Fact μ.IsRegular]
    [IsCardinalLocallyPresentable M ρ] [HasLimitsOfSize.{w, w} M]
    (hK : HasCardinalLT (Arrow K) ρ)
    (A B : ι → M ⥤ Type w) (α : ∀ i, A i ⟶ B i)
    [∀ i, (A i).IsCardinalAccessible ρ] [∀ i, (B i).IsCardinalAccessible ρ]
    (hsharp : ρ.SharplyLT μ) (hι : HasCardinalLT ι μ)
    (hB : ∀ {f : M}, IsCardinalPresentable f ρ → ∀ i, HasCardinalLT ((B i).obj f) μ)
    {P : K ⥤ M} (hP : ∀ k i, Function.Surjective ((α i).app (P.obj k))) :
    ∃ (L : Type w) (_ : PartialOrder L) (_ : IsCardinalFiltered L μ),
      (isCardinalPresentable (K ⥤ M) μ ⊓
        (fun Q ↦ ∀ k i, Function.Surjective ((α i).app (Q.obj k)))).colimitsOfShape L P := by
  let E (k : K) := (evaluation K M).obj k
  let A' (x : K × ι) := E x.1 ⋙ A x.2
  let B' (x : K × ι) := E x.1 ⋙ B x.2
  let α' (x : K × ι) : A' x ⟶ B' x := Functor.whiskerLeft (E x.1) (α x.2)
  let (k : K) : (E k).IsCardinalAccessible ρ := ⟨fun _ _ _ ↦ inferInstance⟩
  let (x : K × ι) : (A' x).IsCardinalAccessible ρ := by dsimp only [A']; infer_instance
  let (x : K × ι) : (B' x).IsCardinalAccessible ρ := by dsimp only [B']; infer_instance
  have hObject : HasCardinalLT K μ :=
    (hK.of_injective (fun k ↦ CategoryTheory.Arrow.mk (𝟙 k))
      (fun _ _ h ↦ congrArg CategoryTheory.Arrow.left h)).of_le hsharp.le
  have hSize := hasCardinalLT_prod (Fact.out : μ.IsRegular).aleph0_le hObject hι
  have hBound {Q : K ⥤ M} (hQ : IsCardinalPresentable Q ρ) (x : K × ι) :
      HasCardinalLT ((B' x).obj Q) μ := by
    have hEval := evaluation_preservesCardinalPresentable_of_small_shape (M := M) ρ hK x.1
    exact hB (hEval.le_inverseImage_isCardinalPresentable Q hQ) x.2
  have : HasPullbacks M := inferInstance
  have : IsCardinalLocallyPresentable (K ⥤ M) ρ := inferInstance
  obtain ⟨L, _, _, ⟨q⟩⟩ := exists_small_surjectivity_presentation A' B' α' hsharp
    hSize hBound (fun x ↦ hP x.1 x.2)
  exact ⟨L, inferInstance, inferInstance, ⟨q.ofLE (fun _ h ↦ ⟨h.1, fun k i ↦ h.2 (k, i)⟩)⟩⟩

end DiagramTests

namespace SharedSmallCore

open HomotopicalAlgebra SmallObject

universe v u' x

variable {C : Type u} {D : Type u'} [Category.{w} C] [Category.{max w v} D]
  [IsLocallyPresentable.{w} C] [HasColimitsOfSize.{max w v, max w v} D]
  {F : C ⥤ D} (h : SharedSmallCore F)
  [ModelCategory C] (κ : Cardinal.{w}) [Fact κ.IsRegular] (hκ : h.rank ≤ κ)
  (G : Bool → MorphismProperty C) (hG : ∀ b, Small.{w} (G b).toSet)
  (hleft : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.left κ)
  (hright : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.right κ)
  (hI : (G true).rlp = trivialFibrations C) (hJ : (G false).rlp = fibrations C)
  (hOld : (weakEquivalences C).IsStableUnderFilteredColimits.{w, w})

include hOld in
private theorem weak_colimit_of_image_diagram
    {K : Type (max w v)} [SmallCategory K] [CategoryTheory.IsFiltered K]
    (hK : Small.{w} (Arrow K)) (P : K ⥤ Arrow D)
    (hP : ∀ k, F.mapArrow.essImage (P.obj k)) :
    letI := h.imageModelStructure κ hκ G hG hleft hright hI hJ
    (∀ k, weakEquivalences D (P.obj k).hom) → weakEquivalences D (colimit P).hom := by
  let := h.imageModelStructure κ hκ G hG hleft hright hI hJ
  let := h.preservesColimits
  let := hOld
  intro hWeak
  obtain ⟨K₀, _, ⟨e⟩⟩ := exists_smallModel_of_small_arrow K hK
  let : CategoryTheory.IsFiltered K₀ := CategoryTheory.IsFiltered.of_equivalence e.symm
  let ff := h.fullyFaithful
  let ffA : F.mapArrow.FullyFaithful :=
    { preimage m := Arrow.homMk (ff.preimage m.left) (ff.preimage m.right)
        (ff.map_injective (by
          rw [F.map_comp, F.map_comp, ff.map_preimage, ff.map_preimage]
          exact m.w))
      map_preimage m := Arrow.hom_ext _ _ (ff.map_preimage _) (ff.map_preimage _)
      preimage_map m := Arrow.hom_ext _ _ (ff.preimage_map _) (ff.preimage_map _) }
  let := ffA.full
  let := ffA.faithful
  let Q := Functor.essImage.liftFunctor (e.functor ⋙ P) F.mapArrow (fun j ↦ hP (e.functor.obj j))
  let iso : Q ⋙ F.mapArrow ≅ e.functor ⋙ P :=
    Functor.essImage.liftFunctorCompIso (e.functor ⋙ P) F.mapArrow (fun j ↦ hP (e.functor.obj j))
  have hSource (j : K₀) : weakEquivalences C (Q.obj j).hom :=
    (h.imageModelStructure_map_iff κ hκ G hG hleft hright hI hJ (Q.obj j).hom).1.1
      (((weakEquivalences D).arrow_iso_iff (iso.app j)).2 (hWeak (e.functor.obj j)))
  have hCol : weakEquivalences C (colimit Q).hom := by
    let c := colimit.cocone Q
    let hC := colimit.isColimit Q
    exact IsStableUnderColimitsOfShape.condition (W := weakEquivalences C) _ _
      (Arrow.leftFunc.mapCocone c) (Arrow.rightFunc.mapCocone c)
      (isColimitOfPreserves Arrow.leftFunc hC) (isColimitOfPreserves Arrow.rightFunc hC)
      (Functor.whiskerLeft Q Arrow.leftToRight) hSource _ (fun j ↦ (c.ι.app j).w)
  let : PreservesColimitsOfShape K₀ F.mapArrow := preservesColimitsOfShape_mapArrow F
  have hc₀ := isColimitOfPreserves F.mapArrow (colimit.isColimit Q)
  have hc₁ : IsColimit ((Cocone.precompose iso.hom).obj ((colimit.cocone P).whisker e.functor)) :=
    (IsColimit.precomposeHomEquiv iso _).2
      ((Functor.Final.isColimitWhiskerEquiv e.functor _).2 (colimit.isColimit P))
  exact ((weakEquivalences D).arrow_iso_iff (hc₀.coconePointUniqueUpToIso hc₁)).1
    ((h.imageModelStructure_map_iff κ hκ G hG hleft hright hI hJ (colimit Q).hom).1.2 hCol)

include hOld in
/-- Ordinary filtered-colimit closure on every original-small shape, even
when the individual objects are enlarged. The joint presentation descends
all component weak tests to one coherent source diagram at every stage. -/
theorem imageModelStructure_weakEquivalences_oldSmallFiltered
    {K : Type (max w v)} [SmallCategory K] [CategoryTheory.IsFiltered K]
    (hK : Small.{w} (Arrow K)) :
    letI := h.imageModelStructure κ hκ G hG hleft hright hI hJ
    (weakEquivalences D).IsStableUnderColimitsOfShape K := by
  let := h.imageModelStructure κ hκ G hG hleft hright hI hJ
  let κ' := Cardinal.lift.{v, w} κ
  have : Fact κ'.IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let := cardinalIterationOrderBot κ'
  have : Fact (Cardinal.lift.{v, w} h.rank).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have := h.isCardinalLocallyPresentable_target
  let : IsLocallyPresentable.{max w v} D := ⟨⟨Cardinal.lift.{v, w} h.rank, inferInstance, inferInstance⟩⟩
  have : HasLimitsOfSize.{max w v, max w v} D := hasLimitsOfSize_of_isLocallyPresentable
  have hDκ : IsCardinalLocallyPresentable D κ' :=
    IsCardinalLocallyPresentable.of_le _ (Cardinal.lift_le.2 hκ)
  obtain ⟨ρ₀, _, hρ₀⟩ := HasCardinalLT.exists_regular_cardinal.{w} (Arrow K)
  let ρ := Order.succ (max κ ρ₀)
  have hκρ : κ ≤ ρ := (le_max_left _ _).trans (Order.le_succ _)
  have hρ₀ρ : ρ₀ ≤ ρ := (le_max_right _ _).trans (Order.le_succ _)
  have : Fact ρ.IsRegular :=
    ⟨Cardinal.isRegular_succ ((Fact.out : κ.IsRegular).aleph0_le.trans (le_max_left _ _))⟩
  let ρ' := Cardinal.lift.{v, w} ρ
  have : Fact ρ'.IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have : IsCardinalLocallyPresentable D ρ' :=
    IsCardinalLocallyPresentable.of_le _ (Cardinal.lift_le.2 hκρ)
  let : HasColimitsOfSize.{max w v, max w v} (Arrow D) := ⟨fun _ _ ↦ Arrow.hasColimitsOfShape⟩
  have : IsCardinalLocallyPresentable (Arrow D) ρ' := {}
  have : HasLimitsOfSize.{max w v, max w v} (Arrow D) := ⟨fun _ _ ↦ Arrow.hasLimitsOfShape⟩
  have hKρ : HasCardinalLT (Arrow K) ρ' := (hasCardinalLT_lift_iff _ _).2 (hρ₀.of_le hρ₀ρ)
  obtain ⟨μ₀, _, _, hsize₀, hHom₀⟩ := h.exists_commonLiftedSmallObjectRank κ hκ G hG
  let θ := max ρ μ₀
  have hρθ : ρ ≤ θ := le_max_left _ _
  have hωθ : Cardinal.aleph0 ≤ θ := (Fact.out : ρ.IsRegular).aleph0_le.trans hρθ
  let μ := Order.succ ((2 : Cardinal.{w}) ^ θ)
  have : Fact μ.IsRegular := ⟨Cardinal.isRegular_succ (hωθ.trans (Cardinal.cantor θ).le)⟩
  let μ' := Cardinal.lift.{v, w} μ
  have : Fact μ'.IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have hθμ : θ ≤ μ := ((Cardinal.cantor θ).trans (Order.lt_succ _)).le
  have hμ₀μ : Cardinal.lift.{v, w} μ₀ ≤ μ' := Cardinal.lift_le.2 ((le_max_right _ _).trans hθμ)
  have sharp (a : Cardinal.{w}) [Fact a.IsRegular] (ha : a ≤ θ) :
      letI : Fact (Cardinal.lift.{v, w} a).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
      (Cardinal.lift.{v, w} a).SharplyLT μ' := by
    have : Fact (Cardinal.lift.{v, w} a).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    have hωlift : Cardinal.aleph0 ≤ Cardinal.lift.{v, w} θ := by
      rw [← Cardinal.lift_aleph0.{v, w}]
      exact Cardinal.lift_le.2 hωθ
    have hEq : μ' = Order.succ ((2 : Cardinal.{max w v}) ^ Cardinal.lift.{v, w} θ) := by
      dsimp only [μ', μ]
      rw [Cardinal.lift_succ, Cardinal.lift_power, Cardinal.lift_ofNat]
    have : Fact (Order.succ ((2 : Cardinal.{max w v}) ^ Cardinal.lift.{v, w} θ)).IsRegular :=
      ⟨Cardinal.isRegular_succ (hωlift.trans (Cardinal.cantor _).le)⟩
    have cast {s t : Cardinal.{max w v}} [Fact s.IsRegular] [Fact t.IsRegular]
        (e : s = t) (hs : (Cardinal.lift.{v, w} a).SharplyLT s) :
        (Cardinal.lift.{v, w} a).SharplyLT t := by cases e; exact hs
    exact cast hEq.symm (Cardinal.SharplyLT.succ_two_pow_of_le (Cardinal.lift_le.2 ha) hωlift)
  have hκμ := sharp κ (hκρ.trans hρθ)
  have hρμ := sharp ρ hρθ
  have : IsCardinalLocallyPresentable D μ' := IsCardinalLocallyPresentable.of_le _ hρμ.le
  have : IsCardinalLocallyPresentable (Arrow D) μ' := {}
  let G' := fun b ↦ imageGenerators F (G b)
  let := h.imageGenerators_isCardinalForSmallObjectArgument κ hκ (G false) (hG false) (hleft false)
  have hSmall (b : Bool) : Small.{max w v} (G' b).toSet := (hsize₀ b).small
  let : IsSmall.{max w v} (G' false) := ⟨hSmall false⟩
  have hLeft (b : Bool) : ∀ a : (G' b).toSet, IsCardinalPresentable a.1.left κ' := by
    rintro ⟨⟨_, _, _⟩, ⟨a⟩⟩
    have := hleft b a
    exact h.isCardinalPresentable_obj κ hκ a.1.left
  have hRight (b : Bool) : ∀ a : (G' b).toSet, IsCardinalPresentable a.1.right κ' := by
    rintro ⟨⟨_, _, _⟩, ⟨a⟩⟩
    have := hright b a
    exact h.isCardinalPresentable_obj κ hκ a.1.right
  let d := SmallObject.functorialFactorizationData (G' false) κ'
  let R := rightFactor d
  let : d.Z.IsCardinalAccessible κ' :=
    isCardinalAccessible_smallObject_Z (G' false) κ' (hLeft false) (hRight false)
  let rAcc : R.IsCardinalAccessible κ' := rightFactor_accessible d
  let e := equivShrink.{max w v} (G' true).toSet
  let a (i : Shrink.{max w v} (G' true).toSet) := (e.symm i).1
  let A i := R ⋙ lifts (a i)
  let B i := R ⋙ squares (a i)
  let α i : A i ⟶ B i := Functor.whiskerLeft R (liftToSquare (a i))
  let (i : Shrink.{max w v} (G' true).toSet) : (A i).IsCardinalAccessible κ' := by
    have := hRight true (e.symm i)
    have := lifts_accessible (κ := κ') (a i)
    dsimp only [A]
    infer_instance
  let (i : Shrink.{max w v} (G' true).toSet) : (B i).IsCardinalAccessible κ' := by
    have := hLeft true (e.symm i)
    have := hRight true (e.symm i)
    have := squares_accessible (κ := κ') (a i)
    dsimp only [B]
    infer_instance
  have hκρ' : κ' ≤ ρ' := Cardinal.lift_le.2 hκρ
  let (i : Shrink.{max w v} (G' true).toSet) : (A i).IsCardinalAccessible ρ' :=
    (A i).isCardinalAccessible_of_le hκρ'
  let (i : Shrink.{max w v} (G' true).toSet) : (B i).IsCardinalAccessible ρ' :=
    (B i).isCardinalAccessible_of_le hκρ'
  have hW (f : Arrow D) :
      weakEquivalences D f.hom ↔ ∀ i, Function.Surjective ((α i).app f) := by
    change (G' true).rlp (R.obj f).hom ↔ _
    constructor
    · intro hf i
      exact (liftToSquare_surjective_iff (a i) (R.obj f)).2 (hf _ (e.symm i).2)
    · intro hf X Y j hj
      let g : (G' true).toSet := ⟨CategoryTheory.Arrow.mk j, hj⟩
      have hl := (liftToSquare_surjective_iff (a (e g)) (R.obj f)).1 (hf (e g))
      change HasLiftingProperty (e.symm (e g)).1.hom _ at hl
      rw [e.symm_apply_apply] at hl
      exact hl
  have hHom (X Y : D) (hx : IsCardinalPresentable X κ') (hy : IsCardinalPresentable Y κ') :
      HasCardinalLT (X ⟶ Y) μ' := (hHom₀ _ _ hx hy).of_le hμ₀μ
  have hB {f : Arrow D} (hf : IsCardinalPresentable f ρ') (i : Shrink.{max w v} (G' true).toSet) :
      HasCardinalLT ((B i).obj f) μ' := by
    have hf' := isCardinalPresentable_of_le f hρμ.le
    obtain ⟨hX, hY⟩ := (ModelTestPairs.arrow_presentable_iff μ' f).1 hf'
    have hR : IsCardinalPresentable (R.obj f) μ' :=
      (isCardinalPresentable_smallObjectFactorArrows_of_sharplyLT hκμ (G' false)
        ((hsize₀ false).of_le hμ₀μ) (hLeft false) (hRight false) hHom f.hom).2
    obtain ⟨hL, hR'⟩ := (ModelTestPairs.arrow_presentable_iff μ' (R.obj f)).1 hR
    have := hLeft true (e.symm i)
    have := hRight true (e.symm i)
    have hX' : HasCardinalLT ((a i).left ⟶ (R.obj f).left) μ' :=
      hasCardinalLT_hom_of_isCardinalPresentable_of_sharplyLT hκμ (fun _ ↦ hHom _ _ inferInstance)
    have hY' : HasCardinalLT ((a i).right ⟶ (R.obj f).right) μ' :=
      hasCardinalLT_hom_of_isCardinalPresentable_of_sharplyLT hκμ (fun _ ↦ hHom _ _ inferInstance)
    exact (hasCardinalLT_prod (Fact.out : μ'.IsRegular).aleph0_le hX' hY').of_injective
      (fun m : a i ⟶ R.obj f ↦ (m.left, m.right))
      (fun m n hmn ↦ Arrow.hom_ext _ _ (congrArg Prod.fst hmn) (congrArg Prod.snd hmn))
  have hIndex : HasCardinalLT (Shrink.{max w v} (G' true).toSet) μ' :=
    (hasCardinalLT_iff_of_equiv e _).1 ((hsize₀ true).of_le hμ₀μ)
  have hκμold : κ ≤ μ := Cardinal.lift_le.1 hκμ.le
  have pImage (Q : K ⥤ Arrow D) (hQ : IsCardinalPresentable Q μ') (k : K) :
      F.mapArrow.essImage (Q.obj k) := by
    have hEval := evaluation_preservesCardinalPresentable_of_small_shape (M := Arrow D) μ'
      (hKρ.of_le hρμ.le) k
    have : IsCardinalPresentable (Q.obj k) μ' := hEval.le_inverseImage_isCardinalPresentable Q hQ
    obtain ⟨f, _, ⟨iso⟩⟩ := h.mem_essImage_mapArrow_of_isCardinalPresentable μ (hκ.trans hκμold) (Q.obj k)
    exact ⟨f, ⟨iso⟩⟩
  have : ObjectProperty.IsClosedUnderColimitsOfShape (fun f : Arrow D ↦ weakEquivalences D f.hom) K := by
    constructor
    rintro f ⟨p⟩
    obtain ⟨L, _, _, ⟨q⟩⟩ := exists_joint_surjectivity_presentation hKρ A B α hρμ hIndex hB
      (fun k ↦ (hW _).1 (p.prop_diag_obj k))
    let : IsCardinalFiltered L κ' := IsCardinalFiltered.of_le L hκμ.le
    let := R.preservesColimitsOfShape_of_isCardinalAccessible κ' L
    let H : (K ⥤ Arrow D) ⥤ Arrow D := colim
    have hCol : ∀ j, weakEquivalences D (H.obj (q.diag.obj j)).hom := fun j ↦
      h.weak_colimit_of_image_diagram κ hκ G hG hleft hright hI hJ hOld hK _
        (pImage _ (q.prop_diag_obj j).1)
        (fun k ↦ (hW _).2 ((q.prop_diag_obj j).2 k))
    have hFinal : weakEquivalences D (H.obj p.diag).hom := by
      apply (hW _).2
      exact surjective_of_isColimit_of_later_lifts A B α (ρ := κ')
        (J := L) (c := H.mapCocone q.cocone) (isColimitOfPreserves H q.isColimit) (fun j i y ↦ by
          obtain ⟨x, hx⟩ := (hW _).1 (hCol j) i y
          exact ⟨j, 𝟙 _, x, hx.trans (by simp)⟩)
    exact ((weakEquivalences D).arrow_iso_iff
      ((colimit.isColimit p.diag).coconePointUniqueUpToIso p.isColimit)).1 hFinal
  exact isStableUnderColimitsOfShape_of_arrow (weakEquivalences D) K

private theorem arrow_property_of_colimit {D₀ : Type u'} [Category.{x} D₀]
    (W : MorphismProperty D₀) {K : Type x} [SmallCategory K] [HasColimitsOfShape K D₀]
    (hW : W.IsStableUnderColimitsOfShape K) {P : K ⥤ Arrow D₀} {c : Cocone P} (hc : IsColimit c)
    (hP : ∀ k, W (P.obj k).hom) : W c.pt.hom :=
  hW.condition _ _ (Arrow.leftFunc.mapCocone c) (Arrow.rightFunc.mapCocone c)
    (isColimitOfPreserves Arrow.leftFunc hc) (isColimitOfPreserves Arrow.rightFunc hc)
    (Functor.whiskerLeft P Arrow.leftToRight) hP _ (fun k ↦ (c.ι.app k).w)

include hOld in
/-- Axiom (A3) at the enlarged size follows from source axiom (A3).
Reindex the given ordinary filtered diagram along a final directed poset
and use a filtered cover by original-small directed subsets. -/
theorem imageModelStructure_weakEquivalences_filtered :
    letI := h.imageModelStructure κ hκ G hG hleft hright hI hJ
    (weakEquivalences D).IsStableUnderFilteredColimits.{max w v, max w v} := by
  let := h.imageModelStructure κ hκ G hG hleft hright hI hJ
  have : Fact (Cardinal.aleph0.{max w v}).IsRegular := Cardinal.fact_isRegular_aleph0
  have : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let τ₀ := Order.succ ((2 : Cardinal.{w}) ^ κ)
  have hω : Cardinal.aleph0 ≤ κ := (Fact.out : κ.IsRegular).aleph0_le
  have : Fact τ₀.IsRegular := ⟨Cardinal.isRegular_succ (hω.trans (Cardinal.cantor κ).le)⟩
  let τ := Cardinal.lift.{v, w} τ₀
  have : Fact τ.IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have hκτ : Cardinal.lift.{v, w} κ ≤ τ :=
    Cardinal.lift_le.2 ((Cardinal.cantor κ).trans (Order.lt_succ _)).le
  have hω' : Cardinal.aleph0 ≤ Cardinal.lift.{v, w} κ := by
    rw [← Cardinal.lift_aleph0.{v, w}]
    exact Cardinal.lift_le.2 hω
  have hEq : τ = Order.succ ((2 : Cardinal.{max w v}) ^ Cardinal.lift.{v, w} κ) := by
    dsimp only [τ, τ₀]
    rw [Cardinal.lift_succ, Cardinal.lift_power, Cardinal.lift_ofNat]
  have : Fact (Order.succ ((2 : Cardinal.{max w v}) ^ Cardinal.lift.{v, w} κ)).IsRegular :=
    ⟨Cardinal.isRegular_succ (hω'.trans (Cardinal.cantor _).le)⟩
  have cast {s t : Cardinal.{max w v}} [Fact s.IsRegular] [Fact t.IsRegular]
      (e : s = t) (hs : (Cardinal.aleph0.{max w v}).SharplyLT s) :
      (Cardinal.aleph0.{max w v}).SharplyLT t := by cases e; exact hs
  have hSharp : Cardinal.aleph0.SharplyLT τ :=
    cast hEq.symm (Cardinal.SharplyLT.succ_two_pow_of_le hω' hω')
  let : HasColimitsOfSize.{max w v, max w v} (Arrow D) := ⟨fun _ _ ↦ Arrow.hasColimitsOfShape⟩
  constructor
  intro K _ _
  let W := weakEquivalences D
  have : ObjectProperty.IsClosedUnderColimitsOfShape (fun f : Arrow D ↦ W f.hom) K := by
    constructor
    rintro f ⟨p⟩
    have : IsCardinalFiltered K Cardinal.aleph0.{max w v} :=
      (isCardinalFiltered_aleph0_iff K).2 inferInstance
    obtain ⟨L, _, _, E, hE⟩ := IsCardinalFiltered.exists_cardinal_directed K Cardinal.aleph0.{max w v}
    let := hE
    let P := E ⋙ p.diag
    let S := Subtype (IsCardinalFilteredAndHasCardinalLT Cardinal.aleph0.{max w v} τ L)
    let stage : S → Set L := Subtype.val
    have hstage : Monotone stage := fun _ _ h ↦ h
    let : IsCardinalFiltered S τ := isCardinalFiltered_preorder S τ (fun T s hT ↦ by
      have hUnion : HasCardinalLT (⋃ t, stage (s t) : Set L) τ :=
        hasCardinalLT_iUnion _ ((hasCardinalLT_iff_cardinal_mk_lt _ _).2 hT) (fun t ↦ (s t).2.2)
      obtain ⟨B, hB, hFilt, hBound⟩ := hSharp.exists_isCardinalFiltered_set _ hUnion
      exact ⟨⟨B, hFilt, hBound⟩, fun t ↦ (Set.subset_iUnion (fun t ↦ stage (s t)) t).trans hB⟩)
    let : IsCardinalFiltered S (Cardinal.lift.{v, w} κ) :=
      IsCardinalFiltered.of_le S hκτ
    let : CategoryTheory.IsFiltered S := isFiltered_of_isCardinalFiltered S τ
    let : IsDirectedOrder S := CategoryTheory.IsFiltered.isDirectedOrder S
    have hCover (b : (Set.univ : Set L)) : ∃ s : S, b.val ∈ stage s := by
      obtain ⟨B, hB, hFilt, hBound⟩ := hSharp.exists_isCardinalFiltered_set
        ({b.val} : Set L) (hasCardinalLT_of_finite _ _ (Fact.out : τ.IsRegular).aleph0_le)
      exact ⟨⟨B, hFilt, hBound⟩, hB (Set.mem_singleton _)⟩
    have hc := CellTree.isColimit_stageCoconePreorder P stage hstage
      (B := Set.univ) (fun _ ↦ Set.subset_univ _) hCover
    have hPartial (s : S) : W ((CellTree.stageDiagramPreorder P stage hstage).obj s).hom := by
      let : IsCardinalFiltered (stage s) Cardinal.aleph0.{max w v} := s.2.1
      let : CategoryTheory.IsFiltered (stage s) := (isCardinalFiltered_aleph0_iff _).1 inferInstance
      have hArrow : HasCardinalLT (Arrow (stage s)) τ :=
        (hasCardinalLT_arrow_iff_of_isThin _ _ (Fact.out : τ.IsRegular).aleph0_le).2 s.2.2
      have hSmall : Small.{w} (Arrow (stage s)) := ((hasCardinalLT_lift_iff _ _).1 hArrow).small
      exact arrow_property_of_colimit W
        (h.imageModelStructure_weakEquivalences_oldSmallFiltered κ hκ G hG hleft hright hI hJ hOld hSmall)
        (colimit.isColimit (CellTree.restrict P (stage s))) (fun j ↦ p.prop_diag_obj (E.obj j.val))
    have hw : W (colimit (CellTree.restrict P Set.univ)).hom :=
      arrow_property_of_colimit W
        (h.imageModelStructure_weakEquivalences_cardinalFiltered κ hκ G hG hleft hright hI hJ S)
        hc hPartial
    let incl : ↥(Set.univ : Set L) → L := Subtype.val
    have hincl : Monotone incl := fun _ _ h ↦ h
    let : IsDirectedOrder (Set.univ : Set L) :=
      ⟨fun a b ↦ by
        let : CategoryTheory.IsFiltered L := (isCardinalFiltered_aleph0_iff _).1 inferInstance
        let : IsDirectedOrder L := CategoryTheory.IsFiltered.isDirectedOrder L
        obtain ⟨c, ha, hb⟩ := exists_ge_ge a.val b.val
        exact ⟨⟨c, Set.mem_univ _⟩, ha, hb⟩⟩
    let : hincl.functor.Final :=
      (Monotone.final_functor_iff hincl).2 (fun j ↦ ⟨⟨j, Set.mem_univ _⟩, le_rfl⟩)
    have hFinal := (Functor.Final.isColimitWhiskerEquiv (hincl.functor ⋙ E) p.cocone).2 p.isColimit
    exact (W.arrow_iso_iff ((colimit.isColimit (CellTree.restrict P Set.univ)).coconePointUniqueUpToIso
      hFinal)).1 hw
  exact isStableUnderColimitsOfShape_of_arrow W K

end SharedSmallCore

end HigherToposTheory.EnrichedModel
