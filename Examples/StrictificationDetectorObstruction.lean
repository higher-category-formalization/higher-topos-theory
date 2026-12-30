module

import HigherToposTheory.Chapter4.OrdinaryWeakFibrantReplacement
import HigherToposTheory.Chapter4.StrictificationTransfiniteLifts
import HigherToposTheory.Chapter1.WalkingArrowProductNoncofibrancy
import HigherToposTheory.Chapter1.EnrichedModelCategories
import HigherToposTheory.Chapter1.ModelCategoryAxioms
import Mathlib.CategoryTheory.Limits.Preorder
import Mathlib.CategoryTheory.MorphismProperty.IsSmall
import Mathlib.Logic.Small.Basic

/-!
# Small fibrancy detectors over the actual weighted replacement

In the inclusion category of subsets of a large type, weak equivalences
preserve and reflect nonemptiness. For a singleton to fail a right lifting
test over the whole type, a trivial cofibration must start at that singleton.
A small test family therefore misses some nonfibrant singleton.

The whole type occurs as a value of the chosen fibrant replacement of a
nonconstant weighted strictification. In this model all objects are
cofibrant, and the chosen replacement already supplies the bifibrant cover.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.Examples.StrictificationDetectorObstruction

noncomputable section

private abbrev Ω := Type
private abbrev L := Set Ω

private def presence : L ⥤ Prop :=
  (show Monotone (fun (S : L) ↦ S.Nonempty) from fun _ _ h hs ↦ hs.mono h).functor

private abbrev W := (isomorphisms Prop).inverseImage presence

private theorem weak_iff {X Y : L} (p : X ⟶ Y) : W p ↔ (X.Nonempty ↔ Y.Nonempty) := by
  change IsIso (presence.map p) ↔ _
  constructor
  · intro hp
    exact ⟨(presence.map p).le, (inv (presence.map p)).le⟩
  · intro h
    exact ⟨⟨(show Y.Nonempty ≤ X.Nonempty from h.mpr).hom, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

private theorem empty_fibration {X Y : L} (p : X ⟶ Y) (hX : ¬ X.Nonempty) : W.rlp p := by
  intro U V i hi
  constructor
  intro a b sq
  have hV : V = ∅ := Set.not_nonempty_iff_eq_empty.mp
    (fun h ↦ hX (((weak_iff i).1 hi).2 h |>.mono a.le))
  have hl : V ≤ X := by rw [hV]; exact bot_le
  exact ⟨⟨hl.hom, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

private theorem rlp_weak_iso {X Y : L} (p : X ⟶ Y) (hf : W.rlp p) (hw : W p) : IsIso p := by
  let := hf p hw
  let sq : CommSq (𝟙 X) p p (𝟙 Y) := ⟨Subsingleton.elim _ _⟩
  exact ⟨⟨sq.lift, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

local instance : CategoryWithCofibrations L := ⟨⊤⟩
local instance : CategoryWithFibrations L := ⟨W.rlp⟩
local instance : CategoryWithWeakEquivalences L := ⟨W⟩

local instance model : ModelCategory L where
  cm2 := by change W.HasTwoOutOfThreeProperty; infer_instance
  cm3a := by change W.IsStableUnderRetracts; infer_instance
  cm3b := by change W.rlp.IsStableUnderRetracts; infer_instance
  cm3c := ⟨fun _ _ ↦ by trivial⟩
  cm4a i p _ hw hf := by
    have hf' := hf.mem
    change W.rlp p at hf'
    exact hf' i hw.mem
  cm4b i p _ hf hw := by
    let := rlp_weak_iso p hf.mem hw.mem
    infer_instance
  cm5a := ⟨fun {X Y} p ↦ by
    by_cases h : X.Nonempty
    · refine ⟨⟨Y, p, 𝟙 _, by simp, ⟨?_, ?_⟩, W.rlp_of_isIso _⟩⟩
      · exact (show (⊤ : MorphismProperty L) p from trivial)
      · exact (weak_iff p).2 ⟨fun _ ↦ h.mono p.le, fun _ ↦ h⟩
    · refine ⟨⟨X, 𝟙 _, p, by simp, ⟨?_, W.id_mem X⟩, empty_fibration p h⟩⟩
      exact (show (⊤ : MorphismProperty L) (𝟙 X) from trivial)⟩
  cm5b := ⟨fun {X Y} p ↦ by
    refine ⟨⟨Y, p, 𝟙 _, by simp, ?_, ⟨?_, W.id_mem Y⟩⟩⟩
    · trivial
    · change W.rlp (𝟙 Y)
      exact W.rlp_of_isIso _⟩

private abbrev root : L := Set.univ
private abbrev point (x : Ω) : L := {x}

private def rootTerminal : IsTerminal root :=
  IsTerminal.ofUniqueHom (fun _ ↦ le_top.hom) (fun _ _ ↦ Subsingleton.elim _ _)

private theorem rootFibrant : IsFibrant root :=
  (isFibrant_iff_of_isTerminal (𝟙 root) rootTerminal).2 inferInstance

private theorem pointCofibrant (x : Ω) : IsCofibrant (point x) := ⟨trivial⟩

private theorem pointWeak (x : Ω) : WeakEquivalence (rootTerminal.from (point x)) :=
  ⟨(weak_iff _).2 ⟨fun _ ↦ Set.univ_nonempty, fun _ ↦ Set.singleton_nonempty x⟩⟩

private theorem pointNotFibrant (x : Ω) : ¬ IsFibrant (point x) := by
  intro h
  have hf := (isFibrant_iff_of_isTerminal (rootTerminal.from (point x)) rootTerminal).1 h
  let := rlp_weak_iso (rootTerminal.from (point x)) hf.mem (pointWeak x).mem
  have hsub : root ≤ point x := (inv (rootTerminal.from (point x))).le
  have hp : PUnit.{1} = x := Set.mem_singleton_iff.1 (hsub (Set.mem_univ PUnit.{1}))
  have he : Empty = x := Set.mem_singleton_iff.1 (hsub (Set.mem_univ Empty))
  exact (show PUnit.{1} ≠ Empty from fun h ↦ (cast h PUnit.unit).elim) (hp.trans he.symm)

private theorem lift_if_no_point_domain (G : MorphismProperty L)
    (hG : G ≤ trivialCofibrations L) (x : Ω) (h : ¬ ∃ g : G.toSet, g.val.left = point x) :
    G.rlp (rootTerminal.from (point x)) := by
  intro U V f hf
  constructor
  intro a b sq
  have hn : ¬ U.Nonempty := by
    intro hU
    have hEq : U = point x :=
      le_antisymm a.le (Set.singleton_subset_iff.2 (by
        obtain ⟨y, hy⟩ := hU
        obtain rfl := Set.mem_singleton_iff.1 (a.le hy)
        exact hy))
    exact h ⟨⟨Arrow.mk f, hf⟩, hEq⟩
  have hV : V = ∅ := Set.not_nonempty_iff_eq_empty.mp
    (fun hV ↦ hn (((weak_iff f).1 (hG f hf).2).2 hV))
  have hl : V ≤ point x := by rw [hV]; exact bot_le
  exact ⟨⟨hl.hom, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- No small class of trivial cofibrations detects fibrancy even just on the
cofibrant domains of weak equivalences to the terminal object in this model. -/
theorem no_small_detector_for_weak_maps_to_top
    (G : MorphismProperty L) [IsSmall.{0} G] (hG : G ≤ trivialCofibrations L) :
    ¬ (∀ {U : L} (p : U ⟶ root),
      IsCofibrant U → WeakEquivalence p → G.rlp p → IsFibrant U) := by
  intro detect
  have witness (x : Ω) : ∃ g : G.toSet, g.val.left = point x := by
    by_contra h
    exact pointNotFibrant x (detect _ (pointCofibrant x) (pointWeak x)
      (lift_if_no_point_domain G hG x h))
  let f (x : Ω) : G.toSet := (witness x).choose
  have hf (x : Ω) : (f x).val.left = point x := (witness x).choose_spec
  have hinj : Function.Injective f := by
    intro x y h
    have heq : point x = point y := (hf x).symm.trans ((congrArg (fun g : G.toSet ↦ g.val.left) h).trans (hf y))
    exact Set.singleton_injective heq
  exact not_small_type (small_of_injective hinj)

open Opposite SSet MonoidalCategory WalkingArrowProduct
open scoped Simplicial

attribute [local instance] kanQuillenModelCategory kanQuillen_isMonoidalModelCategory

private abbrev hasVertex (K : SSet.{0}) := Nonempty (K _⦋0⦌)
private abbrev labelHom (X Y : L) := labelNerve (PLift (X ≤ Y))

private def labelHomOfVertices {K : SSet.{0}} {X Y : L}
    (h : hasVertex K → X ≤ Y) : K ⟶ labelHom X Y :=
  labelLift (fun v ↦ ⟨h ⟨v⟩⟩)

private theorem inclusionOfVertex {K : SSet.{0}} {X Y : L}
    (f : K ⟶ labelHom X Y) (h : hasVertex K) : X ≤ Y :=
  let ⟨v⟩ := h
  (f.app _ v 0).down

private theorem labelHom_ext {K : SSet.{0}} {X Y : L} (f g : K ⟶ labelHom X Y) : f = g :=
  label_eq_on_vertices (fun _ ↦ Subsingleton.elim _ _)

private theorem hasVertex_unit : hasVertex (𝟙_ SSet.{0}) :=
  ⟨(CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{0})).from
    (Δ[0] : SSet.{0}) |>.app _ (stdSimplex.obj₀Equiv.symm 0)⟩

local instance enrichment : EnrichedOrdinaryCategory SSet.{0} L where
  Hom := labelHom
  id _ := labelHomOfVertices (fun _ ↦ le_rfl)
  comp _ _ _ := labelLift (fun v ↦ ⟨le_trans (v.1 0).down (v.2 0).down⟩)
  id_comp _ _ := labelHom_ext _ _
  comp_id _ _ := labelHom_ext _ _
  assoc _ _ _ _ := labelHom_ext _ _
  homEquiv :=
    { toFun := fun f ↦ labelHomOfVertices (fun _ ↦ f.le)
      invFun := fun f ↦ (inclusionOfVertex f hasVertex_unit).hom
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ labelHom_ext _ _ }
  homEquiv_id _ := labelHom_ext _ _
  homEquiv_comp _ _ := labelHom_ext _ _

private def tensorObj (X : L) (K : SSet.{0}) : L := by
  classical
  exact if hasVertex K then X else ∅
private def cotensorObj (Y : L) (K : SSet.{0}) : L := by
  classical
  exact if hasVertex K then Y else Set.univ

private theorem hasVertex_tensor {K M : SSet.{0}} (hK : hasVertex K) (hM : hasVertex M) :
    hasVertex (K ⊗ M) := by
  obtain ⟨k⟩ := hK
  obtain ⟨m⟩ := hM
  exact ⟨(k, m)⟩

private def thinTensors : EnrichedTensors SSet.{0} L where
  tensor := tensorObj
  unit X K := labelHomOfVertices (fun h ↦ by rw [tensorObj, ite_eq_left h])
  represents X Y K M := by
    refine ⟨fun f g _ ↦ labelHom_ext f g, fun g ↦ ?_⟩
    let f : M ⟶ labelHom (tensorObj X K) Y := labelHomOfVertices (fun hM ↦ by
      by_cases hK : hasVertex K
      · rw [tensorObj, ite_eq_left hK]
        exact inclusionOfVertex g (hasVertex_tensor hK hM)
      · rw [tensorObj, ite_eq_right hK]
        exact bot_le)
    exact ⟨f, labelHom_ext _ _⟩

private def thinCotensors : EnrichedCotensors SSet.{0} L where
  cotensor := cotensorObj
  counit Y K := labelHomOfVertices (fun h ↦ by rw [cotensorObj, ite_eq_left h])
  represents Y X K M := by
    refine ⟨fun f g _ ↦ labelHom_ext f g, fun g ↦ ?_⟩
    let f : M ⟶ labelHom X (cotensorObj Y K) := labelHomOfVertices (fun hM ↦ by
      by_cases hK : hasVertex K
      · rw [cotensorObj, ite_eq_left hK]
        exact inclusionOfVertex g (hasVertex_tensor hM hK)
      · rw [cotensorObj, ite_eq_right hK]
        exact le_top)
    exact ⟨f, labelHom_ext _ _⟩

private theorem hasVertex_of_weak {K M : SSet.{0}} (j : K ⟶ M)
    (hj : simplicialGeometricWeakEquivalences j) (hM : hasVertex M) : hasVertex K := by
  obtain ⟨m⟩ := hM
  let := simplicialGeometricWeakEquivalences_invertedBy_components j hj
  obtain ⟨k, _⟩ := SSet.π₀.mk_surjective (inv (π₀Functor.map j) (SSet.π₀.mk m))
  exact ⟨k⟩

private theorem thinTensorCompatible : thinTensors.IsModelCompatible := by
  intro X Y K M i j P _ _
  refine ⟨trivial, fun hw ↦ (weak_iff P.ι).2 ⟨fun h ↦ h.mono P.ι.le, fun ht ↦ ?_⟩⟩
  change (tensorObj Y M).Nonempty at ht
  have hM : hasVertex M := by
    by_contra h
    rw [tensorObj, ite_eq_right h] at ht
    exact Set.not_nonempty_empty ht
  have hY : Y.Nonempty := by simpa only [tensorObj, ite_eq_left hM] using ht
  rcases hw with hi | hj
  · have hX : (tensorObj X M).Nonempty := by
      rw [tensorObj, ite_eq_left hM]
      exact ((weak_iff i).1 hi).2 hY
    exact hX.mono P.inr.le
  · have hK : hasVertex K := hasVertex_of_weak j hj hM
    have hY' : (tensorObj Y K).Nonempty := by simpa only [tensorObj, ite_eq_left hK] using hY
    exact hY'.mono P.inl.le

private theorem modelSimplicial : IsSimplicialModelCategory.{0} L :=
  isEnrichedModelCategory_iff_isSimplicialModelCategory.1
    (isEnrichedModelCategory_iff_exists.2 ⟨⟨thinCotensors⟩, thinTensors, thinTensorCompatible⟩)

open HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.OrdinaryCofibrantStrictification

private abbrev seed := span (bot_le.hom : (∅ : L) ⟶ root) (𝟙 (∅ : L))
private abbrev augmentation := coherentRealizationOrdinaryAugmentation WalkingSpan
private abbrev coherent :=
  (restriction L augmentation).obj (EnrichedFunctorCategory.of (DiscreteIndex.enrich seed))

private theorem allCofibrant (X : L) : IsCofibrant X := ⟨trivial⟩

private theorem seedBifibrant (j : WalkingSpan) :
    IsCofibrant (seed.obj j) ∧ IsFibrant (seed.obj j) := by
  refine ⟨allCofibrant _, ?_⟩
  have hEmpty : IsFibrant (∅ : L) :=
    (isFibrant_iff_of_isTerminal (rootTerminal.from (∅ : L)) rootTerminal).2
      ⟨empty_fibration _ Set.not_nonempty_empty⟩
  cases j with
  | none => exact hEmpty
  | some j =>
    cases j
    · exact rootFibrant
    · exact hEmpty

private theorem coherentCofibrant (x : coherentRealization.obj (nerve WalkingSpan)) :
    IsCofibrant (coherent.toEnrichedFunctor.obj x) :=
  (seedBifibrant (augmentation.obj x)).1

private def weighted : Result coherent :=
  strictification thinTensors thinCotensors thinTensorCompatible coherent coherentCofibrant

private def chosen := weakFibrantDiagramReplacement modelSimplicial weighted.strict

private theorem nonempty_fibrant_eq_top (X : L) (hX : X.Nonempty) (hF : IsFibrant X) :
    X = root := by
  let p := rootTerminal.from X
  have hf := (isFibrant_iff_of_isTerminal p rootTerminal).1 hF
  have hw := (weak_iff p).2 ⟨fun _ ↦ Set.univ_nonempty, fun _ ↦ hX⟩
  let := rlp_weak_iso p hf.mem hw
  exact le_antisymm p.le (inv p).le

/-- In the original simplicial model on subsets of a large type, the chosen
fibrant replacement of this moving weighted span has no small family of
trivial cofibrations detecting fibrancy of weak covers. All values of the
replacement are bifibrant, so the identity itself is a bifibrant weak cover. -/
theorem movingWeightedSpan_no_small_detector :
    ModelCategoryAxioms.{1,1,0,0} L ∧ IsSimplicialModelCategory.{0} L ∧ LocallySmall.{0} L ∧
    IsEmpty (chosen.target.obj WalkingSpan.left ≅ chosen.target.obj WalkingSpan.zero) ∧
    (∀ j, IsCofibrant (chosen.target.obj j) ∧ IsFibrant (chosen.target.obj j)) ∧
    ∀ (G : MorphismProperty L) [IsSmall.{0} G], G ≤ trivialCofibrations L →
      ¬ (∀ j {U : L} (p : U ⟶ chosen.target.obj j),
        IsCofibrant U → WeakEquivalence p → G.rlp p → IsFibrant U) := by
  obtain ⟨q, hq⟩ := OrdinaryWeightedCofibrantCover.strictification_exists_weakCover seed
    (𝟙 coherent) thinTensors thinCotensors thinTensorCompatible coherentCofibrant
    (fun x ↦ by rw [component_id]; infer_instance)
  have hcomp (j : WalkingSpan) : (chosen.target.obj j).Nonempty ↔ (seed.obj j).Nonempty :=
    ((weak_iff _).1 (chosen.weakEquivalence j).mem).symm.trans ((weak_iff _).1 (hq j).mem)
  have hleft : (chosen.target.obj WalkingSpan.left).Nonempty :=
    (hcomp WalkingSpan.left).2 Set.univ_nonempty
  have hzero : ¬ (chosen.target.obj WalkingSpan.zero).Nonempty :=
    fun h ↦ Set.not_nonempty_empty ((hcomp WalkingSpan.zero).1 h)
  have hEq := nonempty_fibrant_eq_top _ hleft (chosen.fibrant WalkingSpan.left)
  refine ⟨modelCategoryAxioms_of_modelCategory L, modelSimplicial,
    ⟨fun _ _ ↦ small_of_injective (f := fun _ ↦ PUnit.unit) (fun _ _ _ ↦ Subsingleton.elim _ _)⟩,
    ⟨fun e ↦ hzero (hleft.mono e.hom.le)⟩, fun j ↦ ⟨allCofibrant _, chosen.fibrant j⟩, ?_⟩
  intro G hSmall hG detect
  have h := @detect WalkingSpan.left
  rw [hEq] at h
  exact no_small_detector_for_weak_maps_to_top G hG h

/-- The countable extension still gives a strict bifibrant factorization in
this model, where the actual target admits no small fibrancy detector. A
singleton in the colimit lies in a stage, which suffices for lifting any
nonempty value onto its target. -/
theorem movingWeightedSpan_countableLiftExtension :
    ∃ (H : WalkingSpan ⥤ L) (i : weighted.strict ⟶ H) (p : H ⟶ chosen.target),
      i ≫ p = chosen.η ∧
      (∀ j, trivialCofibrations L (i.app j) ∧ IsIso (p.app j) ∧
        IsCofibrant (H.obj j) ∧ IsFibrant (H.obj j)) ∧
      IsEmpty (H.obj WalkingSpan.left ≅ H.obj WalkingSpan.zero) := by
  obtain ⟨H, i, p, T, fac, hi, hLift⟩ := exists_transfiniteLiftExtension chosen.η ℕ
  have hpWeak (j : WalkingSpan) : WeakEquivalence (p.app j) := by
    let := ((mem_trivialCofibrations_iff _).1 (hi j)).2
    let := chosen.weakEquivalence j
    exact weakEquivalence_of_precomp_of_fac (NatTrans.congr_app fac j)
  have hpIso (j : WalkingSpan) : IsIso (p.app j) := by
    suffices hback : chosen.target.obj j ≤ H.obj j from
      ⟨⟨hback.hom, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
    by_cases h : (H.obj j).Nonempty
    · obtain ⟨x, hx⟩ := h
      let F := T.F ⋙ (evaluation WalkingSpan L).obj j
      have hc := isColimitOfPreserves ((evaluation WalkingSpan L).obj j) T.isColimit
      let U : L := ⋃ n : ℕ, F.obj n
      have upper : U ∈ upperBounds (Set.range F.obj) := by
        rintro _ ⟨n, rfl⟩
        exact Set.subset_iUnion (fun n ↦ F.obj n) n
      have hsub : H.obj j ≤ U := (hc.desc (Preorder.coconeOfUpperBound F upper)).le
      obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp (hsub hx)
      let a : point x ⟶ (T.F.obj n).obj j := (Set.singleton_subset_iff.2 hxn).hom
      let g : point x ⟶ chosen.target.obj j :=
        (Set.singleton_subset_iff.2 ((p.app j).le hx)).hom
      have hg : trivialCofibrations L g :=
        ⟨trivial, (weak_iff g).2 ⟨fun _ ↦ ⟨x, (p.app j).le hx⟩,
          fun _ ↦ Set.singleton_nonempty x⟩⟩
      obtain ⟨l, _, _⟩ := hLift n j g hg a (𝟙 _) ⟨Subsingleton.elim _ _⟩
      exact l.le
    · have hy : ¬ (chosen.target.obj j).Nonempty :=
        fun hy ↦ h (((weak_iff _).1 (hpWeak j).mem).2 hy)
      rw [Set.not_nonempty_iff_eq_empty.mp hy]
      exact bot_le
  refine ⟨H, i, p, fac, fun j ↦ ?_, ⟨fun e ↦ ?_⟩⟩
  · let := hpIso j
    let := chosen.fibrant j
    exact ⟨hi j, hpIso j, allCofibrant _, isFibrant_of_fibration (p.app j)⟩
  · obtain ⟨_, _, _, hmoves, _, _⟩ := movingWeightedSpan_no_small_detector
    let := hpIso WalkingSpan.left
    let := hpIso WalkingSpan.zero
    exact hmoves.false ((asIso (p.app WalkingSpan.left)).symm ≪≫ e ≪≫ asIso (p.app WalkingSpan.zero))

end

end HigherToposTheory.Examples.StrictificationDetectorObstruction
