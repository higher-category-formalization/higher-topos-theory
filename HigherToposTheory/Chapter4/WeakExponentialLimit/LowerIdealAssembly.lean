module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.LowerIdealFamily
public import HigherToposTheory.Chapter4.WeakExponentialLimit.QuillenConeTransfer
public import HigherToposTheory.Chapter4.KanQuillenConeMappingTests
public import HigherToposTheory.Chapter1.HomotopyColimitMultiplicationInvariance
import HigherToposTheory.Chapter1.RealizedKanComparison
import all HigherToposTheory.Chapter1.ProperDiagramModelCategories
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ModelInput

/-!
# The repaired proof of HTT Proposition A.3.6.15

[HTT Proposition A.3.6.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=920),
printed pp. 902–903. We assemble the lower-ideal lift families into the proof that the
cone of `Z` at the greatest element is a homotopy limit, for standard input data in a
combinatorial simplicial model category.

Fix a cofibrant and fibrant test object `C`. Choose a projectively cofibrant replacement
`R → Y` and a projectively cofibrant replacement `W → C × R`, so that `W(a)` presents a
homotopy product of `C` and `Y(a)`. The lift families `H` then carry an objectwise trivial
fibration `α : H → Map(C, Z(-))` and an objectwise weak equivalence
`β : H → Map(W(-), X)`; the latter is A.3.6.10 applied at each diagonal. The cone of
`Map(W(-), X)` at the greatest element is a homotopy limit because the induced map
`colim_{a < ⊤} W(a) → W(⊤)` is a weak equivalence: both sides present the homotopy product
of `C` with the homotopy colimit `Y(⊤)`, by hypothesis (iii) in its homotopy-invariant form
and hypothesis (iv). The mapping spaces then reflect the homotopy limit (A.3.3.12).
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Opposite SSet
open EnrichedOrdinaryCategory MonoidalCategory LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

set_option backward.isDefEq.respectTransparency false

local notation "Q[" M "]" => MorphismProperty.Q (weakEquivalences M)

/-! ### Objectwise cofibrancy -/

section Objectwise

variable {J : Type u} [SmallCategory J] {N : Type v} [Category.{u} N] [ModelCategory N]
  [HasColimitsOfSize.{u, u} N] [HasLimitsOfSize.{u, u} N]

/-- The values of a projectively cofibrant diagram are cofibrant. -/
theorem isCofibrant_obj_of_projectivelyCofibrant {W : J ⥤ N} (hW : ProjectivelyCofibrant W)
    (j : J) : IsCofibrant (W.obj j) := by
  have h := (injectiveCofibrations_iff _).1 (projectiveCofibrations_le_injectiveCofibrations _ hW)
  exact (isCofibrant_iff_of_isInitial (initial.to W |>.app j)
    (initialIsInitial.isInitialObj ((evaluation J N).obj j))).2 (h j)

end Objectwise

/-! ### Homotopy products -/

section HomotopyProducts

variable {N : Type v} [Category.{u} N] [ModelCategory N]

theorem presentsHomotopyProduct_flip {V A B : N} {a : V ⟶ A} {b : V ⟶ B}
    (h : PresentsHomotopyProduct a b) : PresentsHomotopyProduct b a := by
  obtain ⟨h⟩ := h
  exact ⟨BinaryFan.isLimitFlip h⟩

/-- A map between two presentations of homotopy products, compatible with weak
equivalences of the factors, is a weak equivalence. -/
theorem weakEquivalence_of_presentsHomotopyProduct {V V' A A' B B' : N}
    {p : V ⟶ A} {q : V ⟶ B} {p' : V' ⟶ A'} {q' : V' ⟶ B'}
    (eA : A ⟶ A') (eB : B ⟶ B') [WeakEquivalence eA] [WeakEquivalence eB]
    (hV : PresentsHomotopyProduct p q) (hV' : PresentsHomotopyProduct p' q') (g : V ⟶ V')
    (hp : g ≫ p' = p ≫ eA) (hq : g ≫ q' = q ≫ eB) : WeakEquivalence g := by
  rw [weakEquivalence_iff_localization_isIso]
  have iA : IsIso ((Q[N]).map eA) := (weakEquivalence_iff_localization_isIso eA).1 inferInstance
  have iB : IsIso ((Q[N]).map eB) := (weakEquivalence_iff_localization_isIso eB).1 inferInstance
  apply isIso_of_yoneda_map_bijective
  intro D
  have h₁ := (presentsHomotopyProduct_iff p q).1 hV D
  have h₂ := (presentsHomotopyProduct_iff p' q').1 hV' D
  have hpost {X Y : (weakEquivalences N).Localization} (e : X ⟶ Y) [IsIso e] :
      Function.Bijective (fun f : D ⟶ X ↦ f ≫ e) :=
    ⟨fun f f' h ↦ (cancel_mono e).1 h, fun y ↦ ⟨y ≫ inv e, by simp⟩⟩
  have h₃ := (hpost ((Q[N]).map eA)).prodMap (hpost ((Q[N]).map eB))
  have e : (fun f : D ⟶ (Q[N]).obj V' ↦ (f ≫ (Q[N]).map p', f ≫ (Q[N]).map q')) ∘
      (fun f ↦ f ≫ (Q[N]).map g) =
      Prod.map (fun f ↦ f ≫ (Q[N]).map eA) (fun f ↦ f ≫ (Q[N]).map eB) ∘
        (fun f ↦ (f ≫ (Q[N]).map p, f ≫ (Q[N]).map q)) := by
    funext f
    simp only [Function.comp_apply, Prod.map_apply, Category.assoc, ← Functor.map_comp, hp, hq]
  exact (Function.Bijective.of_comp_iff' h₂ _).1 (e ▸ h₃.comp h₁)

end HomotopyProducts

/-! ### The evaluation is a weak equivalence -/

section Beta

variable {N : Type v} [Category.{u} N] [ModelCategory N] [EnrichedOrdinaryCategory SSet.{u} N]
  [HasColimitsOfSize.{u, u} N] [HasLimitsOfSize.{u, u} N]
  (T : SimplicialTensorCotensor (C := N)) (hT : T.IsModelCompatible)
  {A : Type u} [PartialOrder A] (d : ModelDiagram A N) (C : N) (W : A ⥤ N)
  (w : W ⟶ d.Y ⋙ prod.functor.obj C)

attribute [local instance] kanQuillenModelCategory

include hT in
/-- At each vertex the lift families map to the literal pullback of A.3.6.10 by a weak
equivalence over `Map(C, Z(a))`, so `β` is a weak equivalence when the comparison of
A.3.6.10 is. -/
theorem familyBeta_weakEquivalence (hW : ProjectivelyCofibrant W)
    (hp : ∀ i, trivialFibrations N (prod.lift (d.fst.app i) (d.snd.app i))) (a : A)
    (h : StandardDiagonal d a)
    (hinv : HasSimplicialHomotopyInverse
      ((d.standardSpan a h).mappingPullbackComparison T (w.app a))) :
    WeakEquivalence ((familyBeta T d C W w).app (op a)) := by
  let := isCofibrant_obj_of_projectivelyCofibrant hW a
  let E := d.standardSpan a h
  let τ : familyObj T d C W w a ⟶ E.mappingPullback T (w.app a) :=
    pullback.lift (familyBase T d C W w a) (familyComponent T d C W w a (lowTop a))
      (familyBase_leg T d C W w a (lowTop a))
  have h₁ : τ ≫ pullback.fst _ _ = familyBase T d C W w a := pullback.lift_fst _ _ _
  have h₂ : τ ≫ E.mappingPullbackComparison T (w.app a) = (familyBeta T d C W w).app (op a) := by
    change τ ≫ pullback.snd _ _ ≫ _ = _
    rw [← Category.assoc, pullback.lift_snd]
    rfl
  have hfst := (E.mappingPullback_trivialFibrations T hT (w.app a)).2
  let : WeakEquivalence (pullback.fst (StandardWeakExponentialSpan.mappingProductLeg
      (Z := d.Z.obj (op a)) T (w.app a))
      (((eHomFunctor SSet.{u} N).obj (op (W.obj a))).map E.projection)) :=
    (weakEquivalence_iff _).2 hfst.2
  let : WeakEquivalence (familyBase T d C W w a) :=
    (weakEquivalence_iff _).2 (familyBase_trivialFibration T hT d C W w hW hp a).2
  let : WeakEquivalence τ := weakEquivalence_of_postcomp_of_fac h₁
  let : WeakEquivalence (E.mappingPullbackComparison T (w.app a)) :=
    (weakEquivalence_iff _).2 (simplicialGeometricWeakEquivalences_of_homotopyInverse hinv)
  rw [← h₂]
  infer_instance

end Beta

/-! ### Replacements and the top cocone of the test diagram -/

section Replacement

variable {N : Type v} [Category.{u} N] [ModelCategory N] [IsLocallyPresentable.{u} N]
  {I G : MorphismProperty N} [IsSmall.{u} I] [IsSmall.{u} G]
  (hI : I.rlp = trivialFibrations N) (hG : G.rlp = fibrations N)

include hI hG in
/-- A projectively cofibrant replacement by an objectwise trivial fibration. -/
theorem exists_projectiveReplacement {J : Type u} [SmallCategory J] (F : J ⥤ N) :
    ∃ (R : J ⥤ N) (r : R ⟶ F), ProjectivelyCofibrant R ∧
      ∀ j, trivialFibrations N (r.app j) := by
  let : ModelCategory (J ⥤ N) := projectiveDiagramModelCategory J N I G hI hG
  obtain ⟨hf, hw, hc⟩ := projectiveDiagramModelCategory_classes I G hI hG (J := J)
  let d := factorizationData (cofibrations (J ⥤ N)) (trivialFibrations (J ⥤ N)) (initial.to F)
  let : IsCofibrant d.Z := (isCofibrant_iff_of_isInitial d.i initialIsInitial).2
    ((cofibration_iff _).2 d.hi)
  have hP : ProjectivelyCofibrant d.Z := by
    have h : IsCofibrant d.Z := inferInstance
    rw [isCofibrant_iff, cofibration_iff] at h
    exact hc.le _ h
  refine ⟨d.Z, d.p, hP, fun j ↦ ⟨?_, ?_⟩⟩
  · exact (fibration_iff _).1 ((projectiveFibrations_iff _).1 (hf.le _ d.hp.1) j)
  · exact (weakEquivalence_iff _).1 ((diagramWeakEquivalences_iff _).1 (hw.le _ d.hp.2) j)

omit [ModelCategory N] [IsLocallyPresentable.{u} N] [IsSmall.{u} I] [IsSmall.{u} G] in
@[simp]
theorem topCocone_ι_app {A : Type u} [PartialOrder A] [OrderTop A] (F : A ⥤ N)
    (a : BelowTop A) : (topCocone F).ι.app a = F.map (homOfLE le_top) := rfl

include hI hG in
/-- **The test diagram at the greatest element.** Let `R → Y` be a projectively cofibrant
replacement and `W → C × R` one of `C × R`. Then `colim_{a < ⊤} W(a) → W(⊤)` is a weak
equivalence: both sides present the homotopy product of `C` and the homotopy colimit
`Y(⊤)`, by the homotopy-invariant form of (iii) and by (iv). -/
theorem weakEquivalence_topCocone_desc {A : Type u} [PartialOrder A] [OrderTop A]
    {Y : A ⥤ N} (hcol : ModelIsHomotopyColimit (topCocone Y)) (C : N) [IsFibrant C]
    (hmul : HomotopyProductPreservesHomotopyColimits.{u} C) {R W : A ⥤ N} (r : R ⟶ Y)
    (v : W ⟶ R ⋙ prod.functor.obj C) (hR : ProjectivelyCofibrant R)
    (hW : ProjectivelyCofibrant W) (hr : ∀ a, trivialFibrations N (r.app a))
    (hv : ∀ a, trivialFibrations N (v.app a)) (hRf : ∀ a, IsFibrant (R.obj a)) :
    WeakEquivalence (colimit.desc (belowTopInclusion ⋙ W) (topCocone W)) := by
  let : HasLimitsOfSize.{u, u} N := hasLimitsOfSize_of_isLocallyPresentable
  have hprod (a : A) : PresentsHomotopyProduct (v.app a ≫ prod.snd) (v.app a ≫ prod.fst) := by
    let := hRf a
    let : WeakEquivalence (v.app a) := (weakEquivalence_iff _).2 (hv a).2
    exact presentsHomotopyProduct_flip ((presentsHomotopyProduct_iff_of_weakEquivalence
      (v.app a) (𝟙 C) (𝟙 (R.obj a)) (a' := prod.fst) (b' := prod.snd) (by simp) (by simp)).2
        (fibrantProduct_isHomotopyProduct C (R.obj a)))
  have hvnat {a a' : A} (f : a ⟶ a') :
      W.map f ≫ v.app a' = v.app a ≫ prod.map (𝟙 C) (R.map f) := v.naturality f
  let s : belowTopInclusion ⋙ W ⟶ belowTopInclusion ⋙ R :=
    { app := fun a ↦ v.app a.val ≫ prod.snd
      naturality := fun a a' f ↦ by
        change W.map _ ≫ v.app a'.val ≫ prod.snd = (v.app a.val ≫ prod.snd) ≫ R.map _
        rw [← Category.assoc, hvnat, Category.assoc, prod.map_snd, Category.assoc] }
  let b : belowTopInclusion ⋙ W ⟶ (Functor.const (BelowTop A)).obj C :=
    { app := fun a ↦ v.app a.val ≫ prod.fst
      naturality := fun a a' f ↦ by
        change W.map _ ≫ v.app a'.val ≫ prod.fst = (v.app a.val ≫ prod.fst) ≫ 𝟙 C
        rw [← Category.assoc, hvnat, Category.assoc, prod.map_fst, Category.comp_id,
          Category.comp_id] }
  have hF := projectivelyCofibrant_restrictBelowTop hR
  have h₁ := hmul (BelowTop A) (belowTopInclusion ⋙ R) (belowTopInclusion ⋙ W) hF
    (projectivelyCofibrant_restrictBelowTop hW) s b (fun a ↦ hprod a.val)
  let e := colimit.desc (belowTopInclusion ⋙ R) (topCocone R)
  have he : e ≫ r.app ⊤ = colimit.desc (belowTopInclusion ⋙ R)
      ((Cocone.precompose (Functor.whiskerLeft belowTopInclusion r)).obj (topCocone Y)) := by
    apply colimit.hom_ext
    intro j
    rw [colimit.ι_desc_assoc, colimit.ι_desc]
    exact r.naturality _
  have hd := hcol.desc_of_projective hI hG (Functor.whiskerLeft belowTopInclusion r) hF
    ((diagramWeakEquivalences_iff _).2 fun j ↦ (weakEquivalence_iff _).2 (hr _).2)
  let : WeakEquivalence (r.app ⊤) := (weakEquivalence_iff _).2 (hr ⊤).2
  let : WeakEquivalence e := weakEquivalence_of_postcomp_of_fac he
  refine weakEquivalence_of_presentsHomotopyProduct e (𝟙 C) h₁ (hprod ⊤) _ ?_ ?_
  · apply colimit.hom_ext
    intro j
    rw [colimit.ι_desc_assoc, ι_colimMap_assoc, colimit.ι_desc, topCocone_ι_app,
      topCocone_ι_app, ← Category.assoc, hvnat]
    change (v.app j.val ≫ prod.map (𝟙 C) (R.map _)) ≫ prod.snd = (v.app j.val ≫ prod.snd) ≫ _
    rw [Category.assoc, prod.map_snd, Category.assoc]
  · apply colimit.hom_ext
    intro j
    rw [colimit.ι_desc_assoc, Category.comp_id, colimitToConstant, colimit.ι_desc,
      topCocone_ι_app, ← Category.assoc, hvnat]
    change (v.app j.val ≫ prod.map (𝟙 C) (R.map _)) ≫ prod.fst = v.app j.val ≫ prod.fst
    rw [Category.assoc, prod.map_fst, Category.comp_id]

end Replacement

/-! ### The cone of the mapping spaces into `X` -/

section HomCone

variable {N : Type v} [Category.{u} N] [ModelCategory N] [EnrichedOrdinaryCategory SSet.{u} N]
  [IsLocallyPresentable.{u} N] [HasLimitsOfSize.{u, u} N]
  {I G : MorphismProperty N} [IsSmall.{u} I] [IsSmall.{u} G]
  (hI : I.rlp = trivialFibrations N) (hG : G.rlp = fibrations N)
  (T : SimplicialTensorCotensor (C := N)) (hT : T.IsModelCompatible)

attribute [local instance] kanQuillenModelCategory

include hI hG hT in
/-- The cone of `Map(W(-), X)` at the greatest element is a homotopy limit when
`colim_{a < ⊤} W(a) → W(⊤)` is a weak equivalence (HTT Remark A.3.3.13). -/
theorem isHomotopyLimit_topCone_contravariantHom {A : Type u} [PartialOrder A] [OrderTop A]
    {W : A ⥤ N} (hW : ProjectivelyCofibrant W)
    (hc : WeakEquivalence (colimit.desc (belowTopInclusion ⋙ W) (topCocone W)))
    (X : N) [IsFibrant X] :
    IsHomotopyLimit (topCone (W.op ⋙ (eHomFunctor SSet.{u} N).flip.obj X)) := by
  have hF : ProjectivelyCofibrant (belowTopInclusion ⋙ W) :=
    projectivelyCofibrant_restrictBelowTop hW
  let := isCofibrant_obj_of_projectivelyCofibrant hW ⊤
  let : ModelCategory (BelowTop A ⥤ N) := projectiveDiagramModelCategory _ N I G hI hG
  obtain ⟨_, _, hcof⟩ := projectiveDiagramModelCategory_classes I G hI hG (J := BelowTop A)
  have hF' : projectiveCofibrations (BelowTop A) N
      ((Functor.isInitialConst (BelowTop A) initialIsInitial).to (belowTopInclusion ⋙ W)) := by
    have : IsCofibrant (belowTopInclusion ⋙ W) := by
      rw [isCofibrant_iff, cofibration_iff, hcof]
      exact hF
    have h := (isCofibrant_iff_of_isInitial
      ((Functor.isInitialConst (BelowTop A) initialIsInitial).to (belowTopInclusion ⋙ W))
      (Functor.isInitialConst (BelowTop A) initialIsInitial)).1 this
    rw [cofibration_iff, hcof] at h
    exact h
  have : IsCofibrant (topCocone W).pt := isCofibrant_obj_of_projectivelyCofibrant hW ⊤
  exact isHomotopyLimit_contravariantHom_of_projectiveClasses ⟨T, hT⟩ I G hI hG hF'
    (topCocone W) hc X

end HomCone

/-! ### The repaired proof -/

section Main

variable {N : Type v} [Category.{u} N] [ModelCategory N] [EnrichedOrdinaryCategory SSet.{u} N]
  [IsLocallyPresentable.{u} N] [HasLimitsOfSize.{u, u} N]
  {I G : MorphismProperty N} [IsSmall.{u} I] [IsSmall.{u} G]
  (hI : I.rlp = trivialFibrations N) (hG : G.rlp = fibrations N)
  (T : SimplicialTensorCotensor (C := N)) (hT : T.IsModelCompatible)

attribute [local instance] kanQuillenModelCategory

include hI hG hT in
/-- **HTT Proposition A.3.6.15 for standard data**, by the repaired argument of the
printed proof. Let `N` be a combinatorial simplicial model category and let the input
`d` be standard: `X`, every `Y(a)` and every `Z(a)` are fibrant and every
`P(a, b) → Z(a) × Y(b)` is a trivial fibration. Assume

* the diagonal comparisons of A.3.6.10 are simplicial homotopy equivalences for every
  homotopy-product presentation `V → W × Y(a)` with `W`, `V` cofibrant (this is how the
  weak-exponential hypothesis (ii) enters, through HTT Proposition A.3.6.10);
* (iii), in its homotopy-invariant form, for every cofibrant-fibrant object;
* (iv): the cocone of `Y` at the greatest element is a homotopy colimit.

Then the cone of `Z` at the greatest element is a homotopy limit. -/
theorem isHomotopyLimit_zCone_of_standard {A : Type u} [PartialOrder A] [OrderTop A]
    (d : ModelDiagram A N) (hX : IsFibrant d.X) (hY : ∀ a, IsFibrant (d.Y.obj a))
    (hZ : ∀ a, IsFibrant (d.Z.obj (op a)))
    (hp : ∀ i, trivialFibrations N (prod.lift (d.fst.app i) (d.snd.app i)))
    (hpb : ∀ (a : A) (h : StandardDiagonal d a) {W V : N} [IsCofibrant W] [IsCofibrant V]
      (q : V ⟶ W ⨯ d.Y.obj a), PresentsHomotopyProduct (q ≫ prod.fst) (q ≫ prod.snd) →
        HasSimplicialHomotopyInverse ((d.standardSpan a h).mappingPullbackComparison T q))
    (hmul : ∀ C : N, IsCofibrant C → IsFibrant C → HomotopyProductPreservesHomotopyColimits.{u} C)
    (hcol : ModelIsHomotopyColimit d.yCocone) :
    IsHomotopyLimit d.zCone := by
  have hstd (a : A) : StandardDiagonal d a := ⟨hX, hY a, hZ a, hp (diagonal a)⟩
  have : IsFibrant d.zCone.pt := hZ ⊤
  refine isHomotopyLimit_of_mappingSpaces hI hG T hT d.zCone (fun j ↦ hZ _) ?_
  intro C _ _
  rw [d.zCone_eq_topCone, topCone_mapCone]
  obtain ⟨R, r, hR, hr⟩ := exists_projectiveReplacement hI hG d.Y
  obtain ⟨W, v, hW, hv⟩ := exists_projectiveReplacement hI hG (R ⋙ prod.functor.obj C)
  let w : W ⟶ d.Y ⋙ prod.functor.obj C := v ≫ Functor.whiskerRight r (prod.functor.obj C)
  have hRf (a : A) : IsFibrant (R.obj a) := by
    let := hY a
    let : Fibration (r.app a) := (fibration_iff _).2 (hr a).1
    exact isFibrant_of_fibration (r.app a)
  have hw (a : A) : PresentsHomotopyProduct (w.app a ≫ prod.fst) (w.app a ≫ prod.snd) := by
    let := hRf a
    let : WeakEquivalence (v.app a) := (weakEquivalence_iff _).2 (hv a).2
    let : WeakEquivalence (r.app a) := (weakEquivalence_iff _).2 (hr a).2
    have h₀ := (presentsHomotopyProduct_iff_of_weakEquivalence (v.app a) (𝟙 C) (𝟙 (R.obj a))
      (a := v.app a ≫ prod.fst) (b := v.app a ≫ prod.snd)
      (a' := prod.fst) (b' := prod.snd) (by simp) (by simp)).2
        (fibrantProduct_isHomotopyProduct C (R.obj a))
    have e₁ : w.app a ≫ prod.fst = v.app a ≫ prod.fst := by
      change (v.app a ≫ prod.map (𝟙 C) (r.app a)) ≫ prod.fst = _
      rw [Category.assoc, prod.map_fst, Category.comp_id]
    have e₂ : w.app a ≫ prod.snd = (v.app a ≫ prod.snd) ≫ r.app a := by
      change (v.app a ≫ prod.map (𝟙 C) (r.app a)) ≫ prod.snd = _
      rw [Category.assoc, prod.map_snd, Category.assoc]
    rw [e₁, e₂]
    exact (presentsHomotopyProduct_iff_of_weakEquivalence (𝟙 (W.obj a)) (𝟙 C) (r.app a)
      (by simp) (by simp)).1 h₀
  have hα (a : Aᵒᵖ) : WeakEquivalence ((familyAlpha T d C W w).app a) :=
    (weakEquivalence_iff _).2 (familyBase_trivialFibration T hT d C W w hW hp a.unop).2
  have hβ (a : Aᵒᵖ) : WeakEquivalence ((familyBeta T d C W w).app a) := by
    let := isCofibrant_obj_of_projectivelyCofibrant hW a.unop
    exact familyBeta_weakEquivalence T hT d C W w hW hp a.unop (hstd _)
      (hpb a.unop (hstd _) (w.app a.unop) (hw _))
  have hcolW := weakEquivalence_topCocone_desc hI hG (d.yCocone_eq_topCocone ▸ hcol) C
    (hmul C inferInstance inferInstance) r v hR hW hr hv hRf
  refine (isHomotopyLimit_topCone_iff_kanQuillen (familyAlpha T d C W w) hα).1
    ((isHomotopyLimit_topCone_iff_kanQuillen (familyBeta T d C W w) hβ).2 ?_)
  let := hX
  exact isHomotopyLimit_topCone_contravariantHom hI hG T hT hW hcolW d.X

include hT in
/-- **HTT Proposition A.3.6.15 for standard data in a simplicial model category.** Under
the model hypotheses (i)–(iv) of the printed statement (with (iii) the strict condition
(∗) of A.3.6.5 for every fibrant object), standard input data in a combinatorial
simplicial model category has a homotopy limit cone of `Z` at the greatest element. -/
theorem isHomotopyLimit_zCone_of_modelHypotheses {A : Type u} [PartialOrder A] [OrderTop A]
    (d : ModelDiagram A N) (H : ModelHypotheses.{u, v, u, u} d) (hX : IsFibrant d.X)
    (hY : ∀ a, IsFibrant (d.Y.obj a)) (hZ : ∀ a, IsFibrant (d.Z.obj (op a)))
    (hp : ∀ i, trivialFibrations N (prod.lift (d.fst.app i) (d.snd.app i))) :
    IsHomotopyLimit d.zCone := by
  obtain ⟨I', G', hSI, hSG, hI', hG'⟩ := H.generators
  let := hSI
  let := hSG
  refine isHomotopyLimit_zCone_of_standard hI' hG' T hT d hX hY hZ hp ?_ ?_ H.colimit
  · intro a h W V _ _ q hq
    exact d.diagonal_mappingPullback H a h T hT q hq
  · intro C _ hC
    let := hC
    exact (H.multiplication C hC).homotopyProduct (IsCombinatorialModelCategory.of_rlp hI' hG')

end Main

end

end HigherToposTheory.WeakExponentialLimit
