module

public import HigherToposTheory.Chapter4.SimplicialChunkPathFactorization
public import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma
import HigherToposTheory.Chapter1.SimplicialCategoryCoproducts

/-!
# Localized classes of enriched diagrams in a simplicial chunk

The weak-equivalence spans of the original full bifibrant subcategory give
the comparison in HTT A.3.4.10 (April 2017, printed pp. 888–889).
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty MonoidalCategory
open HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.EnrichedChunkPathObject

universe s a h

namespace HigherToposTheory.StrictSimplicialDiagrams

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section ShrinkTarget

variable {C : SmallSimplicialCategory.{s}}
  {B : Type a} [EnrichedCategory SSet.{s} B] [Small.{s} B]

/-- Present a functor to the original enriched category on its small target.
The source and all original maps on hom objects are retained. -/
def shrinkTarget (F : EnrichedFunctor SSet.{s} C B) : C ⟶ smallModel B where
  obj x := equivShrink B (F.obj x)
  map _ _ := transportHom F ((equivShrink B).symm_apply_apply _).symm
    ((equivShrink B).symm_apply_apply _).symm
  map_id _ := transportHom_id F _
  map_comp _ _ _ := transportHom_comp F _ _ _

@[simp]
theorem shrinkTarget_toOriginal (F : EnrichedFunctor SSet.{s} C B) :
    (shrinkTarget F).comp SSet.{s} (toOriginal B) = F := by
  refine EnrichedFunctor.ext _ (fun x ↦ (equivShrink B).symm_apply_apply _) (fun x y ↦ ?_)
  change (_ ≫ 𝟙 _) ≫ eqToHom _ = _
  rw [Category.comp_id]
  change (_ ≫ eqToHom _) ≫ eqToHom _ = _
  rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

@[simp]
theorem toOriginal_shrinkTarget (F : C ⟶ smallModel B) :
    shrinkTarget (F.comp SSet.{s} (toOriginal B)) = F := by
  refine EnrichedFunctor.ext _ (fun x ↦ (equivShrink B).apply_symm_apply _) (fun x y ↦ ?_)
  change (_ ≫ eqToHom _) ≫ eqToHom _ = _
  rw [Category.assoc]
  change ((F.map x y ≫ 𝟙 _) ≫ _) = _
  rw [Category.comp_id, eqToHom_trans, eqToHom_refl]
  exact Category.comp_id _

private theorem smallMap_toOriginal {E : Type h} [EnrichedCategory SSet.{s} E] [Small.{s} E]
    (G : EnrichedFunctor SSet.{s} B E) :
    (smallMap G).comp SSet.{s} (toOriginal E) = (toOriginal B).comp SSet.{s} G := by
  refine EnrichedFunctor.ext _ (fun x ↦ (equivShrink E).symm_apply_apply _) (fun x y ↦ ?_)
  change (_ ≫ 𝟙 _) ≫ eqToHom _ = 𝟙 _ ≫ _
  rw [Category.comp_id, Category.id_comp]
  change (_ ≫ eqToHom _) ≫ eqToHom _ = _
  rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rfl

@[simp]
theorem shrinkTarget_comp_smallMap {E : Type h} [EnrichedCategory SSet.{s} E] [Small.{s} E]
    (F : EnrichedFunctor SSet.{s} C B) (G : EnrichedFunctor SSet.{s} B E) :
    shrinkTarget F ≫ smallMap G = shrinkTarget (F.comp SSet.{s} G) := by
  apply_fun fun f : C ⟶ smallModel E ↦ f.comp SSet.{s} (toOriginal E) using
    Function.LeftInverse.injective toOriginal_shrinkTarget
  change (shrinkTarget F).comp SSet.{s} ((smallMap G).comp SSet.{s} (toOriginal E)) =
    (shrinkTarget (F.comp SSet.{s} G)).comp SSet.{s} (toOriginal E)
  rw [shrinkTarget_toOriginal, smallMap_toOriginal]
  change ((shrinkTarget F).comp SSet.{s} (toOriginal B)).comp SSet.{s} G = _
  rw [shrinkTarget_toOriginal]

end ShrinkTarget

section Spans

variable {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory SSet.{s} A]
  [ModelCategory A] {U : ObjectProperty A} {C : SmallSimplicialCategory.{s}}

local notation "Diagram" => EnrichedFunctorCategory SSet C A

/-- A functor of spans retains its original enriched action on the apex. -/
def apexDiagram (H : EnrichedFunctor SSet.{s} C (Paths U)) : Diagram :=
  EnrichedFunctorCategory.of {
    obj x := (H.obj x).val.apex.obj
    map x y := H.map x y ≫ Span.apexMap _ _
    map_id x := by rw [← Category.assoc, H.map_id]; exact Span.id_apex _
    map_comp x y z := by
      rw [← Category.assoc, H.map_comp, Category.assoc]
      change (_ ⊗ₘ _) ≫ Span.comp _ _ _ ≫ _ = _
      rw [Span.comp_apex, ← tensorHom_comp_tensorHom_assoc] }

/-- Forget membership and bifibrancy, keeping the enriched functor itself. -/
@[expose]
def underlyingDiagram (F : EnrichedFunctor SSet.{s} C (BifibrantChunk U)) : Diagram :=
  EnrichedFunctorCategory.of {
    obj x := (F.obj x).obj
    map := F.map
    map_id := F.map_id
    map_comp := F.map_comp }

/-- The left leg as an actual enriched natural transformation. -/
def diagramLeft (H : EnrichedFunctor SSet.{s} C (Paths U)) :
    apexDiagram H ⟶ underlyingDiagram (H.comp SSet.{s} leftEndpoint) :=
  homOfOrdinaryComponents (fun x ↦ (H.obj x).val.l) (fun x y ↦ by
    change (_ ≫ Span.apexMap _ _) ≫ _ = (_ ≫ Span.leftMap _ _) ≫ _
    simpa only [Category.assoc] using!
      congrArg (fun p ↦ H.map x y ≫ p) (Span.comm_left (H.obj x).val (H.obj y).val))

/-- The right leg as an actual enriched natural transformation. -/
def diagramRight (H : EnrichedFunctor SSet.{s} C (Paths U)) :
    apexDiagram H ⟶ underlyingDiagram (H.comp SSet.{s} rightEndpoint) :=
  homOfOrdinaryComponents (fun x ↦ (H.obj x).val.r) (fun x y ↦ by
    change (_ ≫ Span.apexMap _ _) ≫ _ = (_ ≫ Span.rightMap _ _) ≫ _
    simpa only [Category.assoc] using!
      congrArg (fun p ↦ H.map x y ≫ p) (Span.comm_right (H.obj x).val (H.obj y).val))

/-- A strict span of enriched natural transformations defines the corresponding
enriched functor to the category of spans. -/
def spanDiagram (F G : EnrichedFunctor SSet.{s} C (BifibrantChunk U))
    (Z : Diagram) (hZ : diagramsIn C U Z)
    (l : Z ⟶ underlyingDiagram F) (r : Z ⟶ underlyingDiagram G) :
    EnrichedFunctor SSet.{s} C (Span U) where
  obj x := ⟨⟨Z.toEnrichedFunctor.obj x, hZ x⟩, ⟨(F.obj x).obj, (F.obj x).property.1⟩,
    ⟨(G.obj x).obj, (G.obj x).property.1⟩, component l x, component r x⟩
  map x y := Span.homLift (Z.toEnrichedFunctor.map x y) (F.map x y) (G.map x y)
    (component_naturality l x y) (component_naturality r x y)
  map_id x := by
    apply Span.hom_ext
    · change (_ ≫ Span.homLift _ _ _ _ _) ≫ _ = Span.id _ ≫ Span.apexMap _ _
      simp only [Category.assoc, Span.homLift_apex, Span.id_apex, EnrichedFunctor.map_id]
    · change (_ ≫ Span.homLift _ _ _ _ _) ≫ _ = Span.id _ ≫ Span.leftMap _ _
      simp only [Category.assoc, Span.homLift_left, Span.id_left, EnrichedFunctor.map_id]
      rfl
    · change (_ ≫ Span.homLift _ _ _ _ _) ≫ _ = Span.id _ ≫ Span.rightMap _ _
      simp only [Category.assoc, Span.homLift_right, Span.id_right, EnrichedFunctor.map_id]
      rfl
  map_comp x y z := by
    apply Span.hom_ext
    · change (_ ≫ Span.homLift _ _ _ _ _) ≫ _ = _ ≫ Span.comp _ _ _ ≫ Span.apexMap _ _
      rw [Category.assoc, Span.homLift_apex, Span.comp_apex,
        tensorHom_comp_tensorHom_assoc, Span.homLift_apex, Span.homLift_apex]
      exact Z.toEnrichedFunctor.map_comp x y z
    · change (_ ≫ Span.homLift _ _ _ _ _) ≫ _ = _ ≫ Span.comp _ _ _ ≫ Span.leftMap _ _
      rw [Category.assoc, Span.homLift_left, Span.comp_left,
        tensorHom_comp_tensorHom_assoc, Span.homLift_left, Span.homLift_left]
      exact F.map_comp x y z
    · change (_ ≫ Span.homLift _ _ _ _ _) ≫ _ = _ ≫ Span.comp _ _ _ ≫ Span.rightMap _ _
      rw [Category.assoc, Span.homLift_right, Span.comp_right,
        tensorHom_comp_tensorHom_assoc, Span.homLift_right, Span.homLift_right]
      exact G.map_comp x y z

private theorem spanDiagram_map_left
    (F G : EnrichedFunctor SSet.{s} C (BifibrantChunk U))
    (Z : Diagram) (hZ : diagramsIn C U Z)
    (l : Z ⟶ underlyingDiagram F) (r : Z ⟶ underlyingDiagram G) (x y : C) :
    let H := spanDiagram F G Z hZ l r
    H.map x y ≫ Span.leftMap (H.obj x) (H.obj y) = F.map x y := by
  simp only [spanDiagram, Span.homLift_left]

private theorem spanDiagram_map_right
    (F G : EnrichedFunctor SSet.{s} C (BifibrantChunk U))
    (Z : Diagram) (hZ : diagramsIn C U Z)
    (l : Z ⟶ underlyingDiagram F) (r : Z ⟶ underlyingDiagram G) (x y : C) :
    let H := spanDiagram F G Z hZ l r
    H.map x y ≫ Span.rightMap (H.obj x) (H.obj y) = G.map x y := by
  simp only [spanDiagram, Span.homLift_right]

end Spans

section Localized

open JoyalBergner
open scoped Simplicial

attribute [local instance] kanQuillenModelCategory

variable {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory SSet.{s} A]
  [ModelCategory A] {U : ObjectProperty A} [Small.{s} U.FullSubcategory]
  {C : SmallSimplicialCategory.{s}} [ModelCategory SmallSimplicialCategory.{s}]

local notation "B" => smallModel (BifibrantChunk U)
local notation "Diagram" => EnrichedFunctorCategory SSet C A
local notation "L" => bergnerWeakEquivalences.Q

private def toSingleton (D : SmallSimplicialCategory.{s}) :
    D ⟶ SimplicialCategoryCoproduct.singleton where
  obj _ := PUnit.unit
  map _ _ := CartesianMonoidalCategory.isTerminalTensorUnit.from _
  map_id _ := CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
  map_comp _ _ _ := CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _

private def singletonIsTerminal : IsTerminal SimplicialCategoryCoproduct.singleton.{s} :=
  IsTerminal.ofUniqueHom toSingleton (fun _ F ↦ by
    refine EnrichedFunctor.ext _ (fun _ ↦ Subsingleton.elim (α := PUnit) _ _) (fun _ _ ↦ ?_)
    apply CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext)

/-- For the printed Bergner classes, small simplicial categories with Kan
mapping simplicial sets are fibrant. -/
theorem isFibrant_of_locallyKan (D : SmallSimplicialCategory.{s})
    [∀ x y : D, (x ⟶[SSet.{s}] y).KanComplex]
    (hC : cofibrations SmallSimplicialCategory.{s} = weakSaturation.{s} bergnerGenerators)
    (hW : weakEquivalences SmallSimplicialCategory.{s} = bergnerWeakEquivalences) :
    IsFibrant D := by
  let (x y : SimplicialCategoryCoproduct.singleton.{s}) : (x ⟶[SSet.{s}] y).KanComplex :=
    (isFibrant_iff_of_isTerminal (𝟙 (𝟙_ SSet.{s}))
      CartesianMonoidalCategory.isTerminalTensorUnit).2 inferInstance
  apply (isFibrant_iff_of_isTerminal (toSingleton D) singletonIsTerminal).2
  apply fibration_of_bergnerConditions hC hW
  constructor
  · intro x y
    exact (isFibrant_iff_of_isTerminal (toSingleton D |>.map x y)
      CartesianMonoidalCategory.isTerminalTensorUnit).1 inferInstance
  · intro x y v _
    have hy : (toSingleton D).obj x = y := Subsingleton.elim (α := PUnit) _ _
    let w := (eId SSet.{s} x).app (Opposite.op (SimplexCategory.mk 0)) PUnit.unit
    refine ⟨x, hy, w, ?_, ?_⟩
    · rw [LeanFormalizations.Quasicategories.SimplicialComponents.homMk_id]
      infer_instance
    · exact Subsingleton.elim (α := PUnit) _ _

private theorem exists_homotopy_in_good_path [IsCofibrant C] {Y : SmallSimplicialCategory.{s}}
    (P : PathObject Y) [P.IsGood] {f g : C ⟶ Y} (h : RightHomotopyRel f g) :
    Nonempty (P.RightHomotopy f g) := by
  obtain ⟨P', hP', ⟨h'⟩⟩ := h.exists_very_good_pathObject
  let := hP'
  let sq : CommSq P.ι P'.ι P.p P'.p := ⟨by
    apply prod.hom_ext <;> simp⟩
  exact ⟨{
    h := h'.h ≫ sq.lift
    h₀ := by rw [Category.assoc, ← P.p_fst, sq.fac_right_assoc, P'.p_fst]; exact h'.h₀
    h₁ := by rw [Category.assoc, ← P.p_snd, sq.fac_right_assoc, P'.p_snd]; exact h'.h₁ }⟩

/-- Equality of the actual localized maps is represented by a functor to the
specified weak-equivalence-span path object. -/
theorem localized_eq_iff_chunkPath [IsCofibrant C] [IsFibrant B]
    (T : EnrichedTensors SSet.{s} A) (R : EnrichedCotensors SSet.{s} A)
    (hT : T.IsModelCompatible) (K : ProductFactorization.{s} U)
    (hC : cofibrations SmallSimplicialCategory.{s} = weakSaturation.{s} bergnerGenerators)
    (hW : weakEquivalences SmallSimplicialCategory.{s} = bergnerWeakEquivalences)
    (f g : C ⟶ B) :
    (L).map f = (L).map g ↔ ∃ k : C ⟶ smallModel (Paths U),
      k ≫ smallMap leftEndpoint = f ∧ k ≫ smallMap rightEndpoint = g := by
  let : (L).IsLocalization (weakEquivalences SmallSimplicialCategory.{s}) := by
    rw [hW]
    infer_instance
  let P := modelPathObject T R hT K hW
  let : P.IsGood := modelPathObject_isGood T R hT K hC hW
  rw [← RightHomotopyRel.iff_map_eq L]
  exact ⟨fun h ↦ by
    obtain ⟨k⟩ := exists_homotopy_in_good_path P h
    exact ⟨k.h, k.h₀, k.h₁⟩,
    fun ⟨k, h₀, h₁⟩ ↦ ⟨P, ⟨⟨k, h₀, h₁⟩⟩⟩⟩

variable [ModelCategory (EnrichedFunctorCategory SSet.{s} C A)]

omit [ModelCategory SmallSimplicialCategory.{s}] in
private theorem chunkPath_gives_diagramSpan
    (hW : weakEquivalences Diagram = EnrichedFunctorCategory.diagramWeakEquivalences)
    (f g : C ⟶ B) (k : C ⟶ smallModel (Paths U))
    (h₀ : k ≫ smallMap leftEndpoint = f) (h₁ : k ≫ smallMap rightEndpoint = g) :
    ∃ (Z : Diagram) (_ : diagramsIn C U Z),
      (∃ l : Z ⟶ underlyingDiagram (f.comp SSet.{s} (toOriginal _)), WeakEquivalence l) ∧
      (∃ r : Z ⟶ underlyingDiagram (g.comp SSet.{s} (toOriginal _)), WeakEquivalence r) := by
  let H := k.comp SSet.{s} (toOriginal (Paths U))
  have hl : H.comp SSet.{s} leftEndpoint = f.comp SSet.{s} (toOriginal _) := by
    rw [← h₀]
    change k.comp SSet.{s} ((toOriginal _).comp SSet.{s} leftEndpoint) =
      k.comp SSet.{s} ((smallMap leftEndpoint).comp SSet.{s} (toOriginal _))
    rw [smallMap_toOriginal]
  have hr : H.comp SSet.{s} rightEndpoint = g.comp SSet.{s} (toOriginal _) := by
    rw [← h₁]
    change k.comp SSet.{s} ((toOriginal _).comp SSet.{s} rightEndpoint) =
      k.comp SSet.{s} ((smallMap rightEndpoint).comp SSet.{s} (toOriginal _))
    rw [smallMap_toOriginal]
  refine ⟨apexDiagram H, fun x ↦ (H.obj x).val.apex.property, ?_, ?_⟩
  · rw [← hl]
    refine ⟨diagramLeft H, (weakEquivalence_iff _).2 ?_⟩
    rw [hW]
    intro x
    rw [diagramLeft, component_homOfOrdinaryComponents, ← weakEquivalence_iff]
    exact (H.obj x).property.2.2.2.1
  · rw [← hr]
    refine ⟨diagramRight H, (weakEquivalence_iff _).2 ?_⟩
    rw [hW]
    intro x
    rw [diagramRight, component_homOfOrdinaryComponents, ← weakEquivalence_iff]
    exact (H.obj x).property.2.2.2.2.1

omit [ModelCategory SmallSimplicialCategory.{s}] in
/-- A pointwise cofibrant weak-equivalence span can be refactored using the
chosen enriched ambient product factorization. Its two actual endpoint
functors have the same localized class. -/
theorem localized_eq_of_diagramSpan
    (T : EnrichedTensors SSet.{s} A) (R : EnrichedCotensors SSet.{s} A)
    (hT : T.IsModelCompatible) (K : ProductFactorization.{s} U)
    (hW : weakEquivalences Diagram = EnrichedFunctorCategory.diagramWeakEquivalences)
    (F G : EnrichedFunctor SSet.{s} C (BifibrantChunk U))
    (Z : Diagram) (hZ : diagramsIn C U Z)
    (hcof : ∀ x : C, IsCofibrant (Z.toEnrichedFunctor.obj x))
    (l : Z ⟶ underlyingDiagram F) (r : Z ⟶ underlyingDiagram G)
    [WeakEquivalence l] [WeakEquivalence r] :
    (L).map (shrinkTarget F) = (L).map (shrinkTarget G) := by
  let H := spanDiagram F G Z hZ l r
  have wl (x : C) : WeakEquivalence (component l x) :=
    (weakEquivalence_iff _).2
      ((hW ▸ mem_weakEquivalences l : EnrichedFunctorCategory.diagramWeakEquivalences l) x)
  have wr (x : C) : WeakEquivalence (component r x) :=
    (weakEquivalence_iff _).2
      ((hW ▸ mem_weakEquivalences r : EnrichedFunctorCategory.diagramWeakEquivalences r) x)
  let H' := H.comp SSet.{s} K.replace
  let k : EnrichedFunctor SSet.{s} C (Paths U) :=
    { obj x := ⟨H'.obj x, K.isPath_replace (H.obj x) (hcof x)
        (F.obj x).property.2 (G.obj x).property.2 (wl x) (wr x)⟩
      map := H'.map
      map_id := H'.map_id
      map_comp := H'.map_comp }
  have hl : k.comp SSet.{s} leftEndpoint = F := by
    refine EnrichedFunctor.ext _ (fun x ↦ rfl) (fun x y ↦ ?_)
    change ((H.map x y ≫ _) ≫ Span.leftMap _ _) ≫ eqToHom _ = _
    rw [eqToHom_refl, Category.comp_id, Category.assoc]
    have e : K.replace.map (H.obj x) (H.obj y) ≫
        Span.leftMap (K.replace.obj (H.obj x)) (K.replace.obj (H.obj y)) =
        Span.leftMap (H.obj x) (H.obj y) := by
      simp only [ProductFactorization.replace, Span.homLift_left]
    rw [e]
    exact spanDiagram_map_left F G Z hZ l r x y
  have hr : k.comp SSet.{s} rightEndpoint = G := by
    refine EnrichedFunctor.ext _ (fun x ↦ rfl) (fun x y ↦ ?_)
    change ((H.map x y ≫ _) ≫ Span.rightMap _ _) ≫ eqToHom _ = _
    rw [eqToHom_refl, Category.comp_id, Category.assoc]
    have e : K.replace.map (H.obj x) (H.obj y) ≫
        Span.rightMap (K.replace.obj (H.obj x)) (K.replace.obj (H.obj y)) =
        Span.rightMap (H.obj x) (H.obj y) := by
      simp only [ProductFactorization.replace, Span.homLift_right]
    rw [e]
    exact spanDiagram_map_right F G Z hZ l r x y
  have hl' : shrinkTarget k ≫ smallMap leftEndpoint = shrinkTarget F := by simp [hl]
  have hr' : shrinkTarget k ≫ smallMap rightEndpoint = shrinkTarget G := by simp [hr]
  let : IsIso ((L).map (smallSection K)) :=
    Localization.inverts L bergnerWeakEquivalences _ (section_bergnerWeakEquivalence T R hT K)
  have hp : (L).map (smallMap (leftEndpoint (U := U))) = (L).map (smallMap rightEndpoint) := by
    rw [← cancel_epi ((L).map (smallSection K)), ← (L).map_comp, ← (L).map_comp]
    rw [smallMap_comp, smallMap_comp, section_left, section_right]
  rw [← hl', ← hr', (L).map_comp, (L).map_comp, hp]

end Localized

section Projective

attribute [local instance] kanQuillenModelCategory

variable {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory SSet.{s} A]
  [ModelCategory A] {U : ObjectProperty A} {C : SmallSimplicialCategory.{s}}
  {T : EnrichedTensors SSet.{s} A} (M : ProjectiveModel C T)

local notation "Diagram" => EnrichedFunctorCategory SSet C A

/-- The empty coproduct clause gives a cofibrant replacement inside the
specified chunk, with the original projective trivial fibration. -/
theorem SimplicialChunk.exists_cofibrantReplacement
    {D : Type a} [Category.{h} D] [EnrichedOrdinaryCategory SSet.{s} D] [ModelCategory D]
    {P : ObjectProperty D} (K : SimplicialChunk P) (X : D) (hX : P X) :
    ∃ (Y : D) (p : Y ⟶ X), P Y ∧ IsCofibrant Y ∧ trivialFibrations D p := by
  let fan : FiniteFan D false := ⟨0, X, Fin.elim0, fun j ↦ Fin.elim0 j⟩
  let d := K.factorCoproduct fan hX (fun j ↦ Fin.elim0 j)
  let hInit : IsInitial (∐ fan.branch) :=
    IsInitial.ofUniqueHom
      (fun Y ↦ Sigma.desc (fun j ↦ Fin.elim0 j : ∀ j, fan.branch j ⟶ Y))
      (fun _ _ ↦ Sigma.hom_ext _ _ (fun j ↦ Fin.elim0 j))
  exact ⟨d.val.Z, d.val.p, d.property,
    (isCofibrant_iff_of_isInitial d.val.i hInit).2 ((cofibration_iff _).2 d.val.hi), d.val.hp⟩

/-- The empty product clause gives a fibrant replacement in the chunk. -/
theorem SimplicialChunk.exists_fibrantReplacement
    {D : Type a} [Category.{h} D] [EnrichedOrdinaryCategory SSet.{s} D] [ModelCategory D]
    {P : ObjectProperty D} (K : SimplicialChunk P) (X : D) (hX : P X) :
    ∃ (Y : D) (i : X ⟶ Y), P Y ∧ IsFibrant Y ∧ trivialCofibrations D i := by
  let fan : FiniteFan D true := ⟨0, X, Fin.elim0, fun j ↦ Fin.elim0 j⟩
  let d := K.factorProduct fan hX (fun j ↦ Fin.elim0 j)
  let hTerm : IsTerminal (∏ᶜ fan.branch) :=
    IsTerminal.ofUniqueHom
      (fun Y ↦ Pi.lift (fun j ↦ Fin.elim0 j : ∀ j, Y ⟶ fan.branch j))
      (fun _ _ ↦ Pi.hom_ext _ _ (fun j ↦ Fin.elim0 j))
  exact ⟨d.val.Z, d.val.i, d.property,
    (isFibrant_iff_of_isTerminal d.val.p hTerm).2 ((fibration_iff _).2 d.val.hp), d.val.hi⟩

/-- The two empty-family clauses produce a bifibrant representative of each
original weak-equivalence class in the chunk. -/
theorem SimplicialChunk.exists_bifibrantRepresentative
    {D : Type a} [Category.{h} D] [EnrichedOrdinaryCategory SSet.{s} D] [ModelCategory D]
    {P : ObjectProperty D} (K : SimplicialChunk P) (X : D) (hX : P X) :
    ∃ (Y : D), P Y ∧ IsCofibrant Y ∧ IsFibrant Y ∧
      Nonempty ((weakEquivalences D).Q.obj Y ≅ (weakEquivalences D).Q.obj X) := by
  obtain ⟨Z, p, hZ, hc, hp⟩ := K.exists_cofibrantReplacement X hX
  obtain ⟨Y, i, hY, hf, hi⟩ := K.exists_fibrantReplacement Z hZ
  let := hc
  let : Cofibration i := (cofibration_iff _).2 hi.1
  let Q := (weakEquivalences D).Q
  let : IsIso (Q.map p) := Localization.inverts Q _ _ hp.2
  let : IsIso (Q.map i) := Localization.inverts Q _ _ hi.2
  exact ⟨Y, hY, isCofibrant_of_cofibration i, hf, ⟨(asIso (Q.map i)).symm ≪≫ asIso (Q.map p)⟩⟩

/-- Fibrancy in the literal projective model is checked on the original
values of the diagram. -/
theorem ProjectiveModel.isFibrant_of_values (F : Diagram) :
    letI := M.model
    (∀ x : C, IsFibrant (F.toEnrichedFunctor.obj x)) → IsFibrant F := by
  let := M.model
  intro hF
  apply (fibration_iff _).2
  rw [M.fibrations_eq]
  intro x
  let (Z : A) : (eCoyoneda SSet.{s} Z).IsRightAdjoint :=
    (T.tensorParameterAdjunction Z).isRightAdjoint
  let : Enriched.HasConicalLimitsOfShape (Discrete PEmpty.{1}) SSet.{s} A := ⟨fun _ ↦ {}⟩
  let := evaluation_preservesLimitsOfShape (V := SSet.{s}) (A := A) (J := Discrete PEmpty.{1}) x
  let hterm := IsTerminal.isTerminalObj (evaluation (V := SSet.{s}) (A := A) x) _ terminalIsTerminal
  exact (fibration_iff _).1
    ((isFibrant_iff_of_isTerminal _ hterm).1 (hF x))

variable (R : EnrichedCotensors SSet.{s} A)

include R in
/-- Two pointwise bifibrant diagrams isomorphic in the projective localization
have a common weak-equivalence span in the chunk with pointwise cofibrant apex. -/
theorem ProjectiveModel.exists_diagramSpan_of_iso
    (K : letI := M.model; SimplicialChunk (diagramsIn C U))
    (F G : EnrichedFunctor SSet.{s} C (BifibrantChunk U)) :
    letI := M.model
    let Q := (weakEquivalences Diagram).Q
    (Q.obj (underlyingDiagram F) ≅ Q.obj (underlyingDiagram G)) →
      ∃ (Z : Diagram) (_ : diagramsIn C U Z) (_ : ∀ x : C, IsCofibrant (Z.toEnrichedFunctor.obj x)),
        (∃ l : Z ⟶ underlyingDiagram F, WeakEquivalence l) ∧
        (∃ r : Z ⟶ underlyingDiagram G, WeakEquivalence r) := by
  let := M.model
  let Q := (weakEquivalences Diagram).Q
  change (Q.obj (underlyingDiagram F) ≅ Q.obj (underlyingDiagram G)) → _
  intro e
  obtain ⟨Z, l, hZ, hZc, hl⟩ :=
    K.exists_cofibrantReplacement (underlyingDiagram F) (fun x ↦ (F.obj x).property.1)
  let := hZc
  let : IsFibrant (underlyingDiagram F) :=
    M.isFibrant_of_values _ (fun x ↦ (F.obj x).property.2.2)
  let : IsFibrant (underlyingDiagram G) :=
    M.isFibrant_of_values _ (fun x ↦ (G.obj x).property.2.2)
  let : Fibration l := (fibration_iff _).2 hl.1
  let : WeakEquivalence l := (weakEquivalence_iff _).2 hl.2
  let : IsFibrant Z := isFibrant_of_fibration l
  let : IsIso (Q.map l) := Localization.inverts Q _ _ hl.2
  obtain ⟨r, hr⟩ := map_surjective_of_isLocalization Q Z (underlyingDiagram G) (Q.map l ≫ e.hom)
  refine ⟨Z, hZ, fun x ↦ (ProjectiveModel.bifibrant_evaluation C T R M Z hZc inferInstance x).1,
    ⟨l, inferInstance⟩, ⟨r, (weakEquivalence_iff_localization_isIso r).2 ?_⟩⟩
  change IsIso (Q.map r)
  rw [hr]
  infer_instance

include R in
/-- A good path on a cofibrant index gives a weak-equivalence span in the
original projective diagram category. Only the ambient chunk is needed
to extract the span. -/
theorem projective_diagrams_iso_of_localized_eq_of_isCofibrant
    [Small.{s} U.FullSubcategory] [ModelCategory SmallSimplicialCategory.{s}] [IsCofibrant C]
    (hT : T.IsModelCompatible) (K₀ : SimplicialChunk U)
    (hC : cofibrations SmallSimplicialCategory.{s} =
      weakSaturation.{s} JoyalBergner.bergnerGenerators)
    (hW : weakEquivalences SmallSimplicialCategory.{s} = JoyalBergner.bergnerWeakEquivalences)
    (F G : EnrichedFunctor SSet.{s} C (BifibrantChunk U))
    (he : JoyalBergner.bergnerWeakEquivalences.Q.map (shrinkTarget F) =
      JoyalBergner.bergnerWeakEquivalences.Q.map (shrinkTarget G)) :
    letI := M.model
    let Q := (weakEquivalences Diagram).Q
    Nonempty (Q.obj (underlyingDiagram F) ≅ Q.obj (underlyingDiagram G)) := by
  let := M.model
  let Q := (weakEquivalences Diagram).Q
  let F₀ := SimplicialChunk.pathProductFactorization T K₀
  let (x y : smallModel (BifibrantChunk U)) : (x ⟶[SSet.{s}] y).KanComplex := by
    let : IsCofibrant (originalObject (BifibrantChunk U) x).obj :=
      (originalObject (BifibrantChunk U) x).property.2.1
    let : IsFibrant (originalObject (BifibrantChunk U) y).obj :=
      (originalObject (BifibrantChunk U) y).property.2.2
    exact T.kanComplex_hom R hT _ _
  let := isFibrant_of_locallyKan (smallModel (BifibrantChunk U)) hC hW
  obtain ⟨k, h₀, h₁⟩ := (localized_eq_iff_chunkPath T R hT F₀ hC hW _ _).1 he
  obtain ⟨_, _, ⟨l, hl⟩, ⟨r, hr⟩⟩ := chunkPath_gives_diagramSpan M.weakEquivalences_eq _ _ k h₀ h₁
  let : IsIso (Q.map l) := Localization.inverts Q _ _ ((weakEquivalence_iff _).1 hl)
  let : IsIso (Q.map r) := Localization.inverts Q _ _ ((weakEquivalence_iff _).1 hr)
  have e := (asIso (Q.map l)).symm ≪≫ asIso (Q.map r)
  exact ⟨by simpa only [shrinkTarget_toOriginal] using e⟩

include R in
/-- HTT A.3.4.10 for the chosen simplicial chunk path object. The right-hand
side is isomorphism in the localization of the actual projective diagram
category. All representatives on the left use the original enriched homs. -/
theorem localized_eq_iff_projective_diagrams_iso [Small.{s} U.FullSubcategory]
    [ModelCategory SmallSimplicialCategory.{s}] [IsCofibrant C]
    (hT : T.IsModelCompatible) (K₀ : SimplicialChunk U)
    (K : letI := M.model; SimplicialChunk (diagramsIn C U))
    (hC : cofibrations SmallSimplicialCategory.{s} =
      weakSaturation.{s} JoyalBergner.bergnerGenerators)
    (hW : weakEquivalences SmallSimplicialCategory.{s} = JoyalBergner.bergnerWeakEquivalences)
    (F G : EnrichedFunctor SSet.{s} C (BifibrantChunk U)) :
    letI := M.model
    let Q := (weakEquivalences Diagram).Q
    JoyalBergner.bergnerWeakEquivalences.Q.map (shrinkTarget F) =
      JoyalBergner.bergnerWeakEquivalences.Q.map (shrinkTarget G) ↔
        Nonempty (Q.obj (underlyingDiagram F) ≅ Q.obj (underlyingDiagram G)) := by
  let := M.model
  constructor
  · exact projective_diagrams_iso_of_localized_eq_of_isCofibrant M R hT K₀ hC hW F G
  · rintro ⟨e⟩
    obtain ⟨Z, hZ, hZc, ⟨l, hl⟩, ⟨r, hr⟩⟩ := M.exists_diagramSpan_of_iso R K F G e
    let := hl
    let := hr
    exact localized_eq_of_diagramSpan T R hT (SimplicialChunk.pathProductFactorization T K₀)
      M.weakEquivalences_eq F G Z hZ hZc l r

end Projective

section Quotient

open JoyalBergner

attribute [local instance] kanQuillenModelCategory

variable {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory SSet.{s} A]
  [ModelCategory A] (U : ObjectProperty A) (C : SmallSimplicialCategory.{s})
  (T : EnrichedTensors SSet.{s} A) (R : EnrichedCotensors SSet.{s} A)
  (M : ProjectiveModel C T)

local notation "Diagram" => EnrichedFunctorCategory SSet C A
local notation "Original" => ObjectProperty.FullSubcategory (diagramsIn C U)
local notation "Pointwise" => EnrichedFunctor SSet C (BifibrantChunk U)

private def weakClassSetoid {D : Type*} [Category* D] [ModelCategory D]
    (P : ObjectProperty D) : Setoid P.FullSubcategory where
  r X Y := Nonempty ((weakEquivalences D).Q.obj X.obj ≅ (weakEquivalences D).Q.obj Y.obj)
  iseqv := ⟨fun _ ↦ ⟨Iso.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩,
    fun ⟨e⟩ ⟨e'⟩ ↦ ⟨e ≪≫ e'⟩⟩

/-- The weak-equivalence classes of diagrams with values in the specified
chunk, using the localization of the original projective diagram category. -/
def chunkDiagramClasses : Type (max a s) :=
  letI := M.model
  Quotient (weakClassSetoid (diagramsIn C U))

/-- The class of a diagram in the original full chunk. -/
def chunkDiagramClass (F : Original) : chunkDiagramClasses U C T M :=
  letI := M.model
  Quotient.mk _ F

private def forgetPointwise (F : Pointwise) : Original :=
  ⟨underlyingDiagram F, fun x ↦ (F.obj x).property.1⟩

private def pointwiseClassSetoid : Setoid Pointwise :=
  letI := M.model
  Setoid.comap (forgetPointwise U C) (weakClassSetoid (diagramsIn C U))

include R in
private theorem pointwiseClasses_bijective
    (K : letI := M.model; SimplicialChunk (diagramsIn C U)) :
    Function.Bijective
      (Quotient.map (forgetPointwise U C) (fun _ _ h ↦ h) :
        Quotient (pointwiseClassSetoid U C T M) → chunkDiagramClasses U C T M) := by
  let := M.model
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y (fun F G h ↦ ?_)
    have h' := Quotient.exact (s := weakClassSetoid (diagramsIn C U)) (by
      exact h : Quotient.mk _ (forgetPointwise U C F) = Quotient.mk _ (forgetPointwise U C G))
    exact Quotient.sound h'
  · intro y
    refine Quotient.inductionOn y (fun F ↦ ?_)
    obtain ⟨G, hG, hc, hf, ⟨e⟩⟩ := K.exists_bifibrantRepresentative F.obj F.property
    let G' : Pointwise :=
      { obj x := ⟨G.toEnrichedFunctor.obj x, hG x,
          ProjectiveModel.bifibrant_evaluation C T R M G hc hf x⟩
        map := G.toEnrichedFunctor.map
        map_id := G.toEnrichedFunctor.map_id
        map_comp := G.toEnrichedFunctor.map_comp }
    exact ⟨Quotient.mk _ G', Quotient.sound ⟨e⟩⟩

variable [Small.{s} U.FullSubcategory] [ModelCategory SmallSimplicialCategory.{s}]
  [IsCofibrant C]

local notation "B" => smallModel (BifibrantChunk U)
local notation "L" => bergnerWeakEquivalences.Q

/-- The cofibrant-source case of the simplicial chunk comparison of HTT
A.3.4.12. The equivalence takes the original bifibrant representatives to
their actual localized enriched functors. -/
def chunkDiagramClassesEquivLocalizedHom
    (hT : T.IsModelCompatible) (K₀ : SimplicialChunk U)
    (K : letI := M.model; SimplicialChunk (diagramsIn C U))
    (hC : cofibrations SmallSimplicialCategory.{s} = weakSaturation.{s} bergnerGenerators)
    (hW : weakEquivalences SmallSimplicialCategory.{s} = bergnerWeakEquivalences) :
    chunkDiagramClasses U C T M ≃ ((L).obj C ⟶ (L).obj B) := by
  let cmp := localized_eq_iff_projective_diagrams_iso M R hT K₀ K hC hW
  let φ : Quotient (pointwiseClassSetoid U C T M) → ((L).obj C ⟶ (L).obj B) :=
    Quotient.lift (fun F ↦ (L).map (shrinkTarget F)) (fun F G h ↦ (cmp F G).2 h)
  refine (Equiv.ofBijective _ (pointwiseClasses_bijective U C T R M K)).symm.trans
    (Equiv.ofBijective φ ⟨?_, ?_⟩)
  · intro x y
    refine Quotient.inductionOn₂ x y (fun F G h ↦ ?_)
    exact Quotient.sound ((cmp F G).1 h)
  · intro f
    let (x y : B) : (x ⟶[SSet.{s}] y).KanComplex := by
      let : IsCofibrant (originalObject (BifibrantChunk U) x).obj :=
        (originalObject (BifibrantChunk U) x).property.2.1
      let : IsFibrant (originalObject (BifibrantChunk U) y).obj :=
        (originalObject (BifibrantChunk U) y).property.2.2
      exact T.kanComplex_hom R hT _ _
    let := isFibrant_of_locallyKan B hC hW
    let : (L).IsLocalization (weakEquivalences SmallSimplicialCategory.{s}) := by
      rw [hW]
      infer_instance
    obtain ⟨g, rfl⟩ := map_surjective_of_isLocalization L C B f
    exact ⟨Quotient.mk _ (g.comp SSet.{s} (toOriginal _)),
      congrArg (L).map (toOriginal_shrinkTarget g)⟩

/-- The quotient comparison sends each pointwise bifibrant representative
to the localized class of its original enriched functor. -/
theorem chunkDiagramClassesEquivLocalizedHom_apply
    (hT : T.IsModelCompatible) (K₀ : SimplicialChunk U)
    (K : letI := M.model; SimplicialChunk (diagramsIn C U))
    (hC : cofibrations SmallSimplicialCategory.{s} = weakSaturation.{s} bergnerGenerators)
    (hW : weakEquivalences SmallSimplicialCategory.{s} = bergnerWeakEquivalences)
    (F : Pointwise) :
    chunkDiagramClassesEquivLocalizedHom U C T R M hT K₀ K hC hW
      (chunkDiagramClass U C T M ⟨underlyingDiagram F, fun x ↦ (F.obj x).property.1⟩) =
        (L).map (shrinkTarget F) := by
  let := M.model
  let e := Equiv.ofBijective _ (pointwiseClasses_bijective U C T R M K)
  have he : e (Quotient.mk _ F) =
      chunkDiagramClass U C T M ⟨underlyingDiagram F, fun x ↦ (F.obj x).property.1⟩ := rfl
  have he' := (Equiv.symm_apply_eq e).2 he.symm
  unfold chunkDiagramClassesEquivLocalizedHom
  rw [Equiv.trans_apply]
  erw [he']
  rfl

end Quotient

end

end HigherToposTheory.StrictSimplicialDiagrams
