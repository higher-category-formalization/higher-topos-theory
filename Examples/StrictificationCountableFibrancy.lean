module

import HigherToposTheory.Chapter1.WalkingArrowProductNoncofibrancy
import HigherToposTheory.Chapter1.DiagramModelStructures
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter6.LocalModelStructure.FibrantLocality
import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting
import HigherToposTheory.Chapter4.OrdinaryWeightedCofibrantCover
import HigherToposTheory.Chapter4.OrdinaryWeakFibrantReplacement

/-!
# Countable colimits and injective fibrancy

An injectively fibrant simplicial diagram on a countable span can have all
binary labels available at its first finitely many leaves. In the colimit
every leaf has both labels, but a central vertex still has finite support.
This gives an explicit failed lifting square at the colimit.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite SSet
open HigherToposTheory HigherToposTheory.WalkingArrowProduct
open scoped Simplicial

namespace HigherToposTheory.Examples.StrictificationCountableFibrancy

noncomputable section

private abbrev C := WidePullbackShape ℕ
private abbrev J := Cᵒᵖ
private abbrev D := J ⥤ SSet.{0}
private abbrev center : J := op none
private abbrev leaf (k : ℕ) : J := op (some k)
private abbrev edge (k : ℕ) : center ⟶ leaf k := Quiver.Hom.op (V := C) (WidePullbackShape.Hom.term k)

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

private abbrev labels (A : Type) (B : ℕ → Type) (f : ∀ k, A → B k) : D :=
  (WidePullbackShape.wideCospan (op (labelNerve A)) (fun k ↦ op (labelNerve (B k))) (fun k ↦ (labelMap (f k)).op)).leftOp

private def spanNatTrans {F G : D} (a : F.obj center ⟶ G.obj center)
    (b : ∀ k, F.obj (leaf k) ⟶ G.obj (leaf k))
    (h : ∀ k, F.map (edge k) ≫ b k = a ≫ G.map (edge k)) : F ⟶ G where
  app x := match x with
    | ⟨none⟩ => a
    | ⟨some k⟩ => b k
  naturality {x y} f := by
    rcases x with ⟨x⟩
    rcases y with ⟨y⟩
    obtain ⟨g, rfl⟩ : ∃ g : y ⟶ x, g.op = f := ⟨f.unop, rfl⟩
    change WidePullbackShape.Hom y x at g
    cases g with
    | id x => change F.map (𝟙 _) ≫ _ = _ ≫ G.map (𝟙 _); simp
    | term k => exact h k

private theorem labelMap_mono {A B : Type} (f : A → B) (hf : Function.Injective f) :
    Mono (labelMap f) := by
  constructor
  intro Z a b h
  apply label_eq_on_vertices
  intro x
  exact hf (congrFun (ConcreteCategory.congr_hom (NatTrans.congr_app h _) x) 0)

private theorem labelMap_weak {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) :
    WeakEquivalence (labelMap f) := by
  have hc (X : Type) [Nonempty X] : WeakEquivalence (labelMap (fun _ : X ↦ PUnit.unit)) := by
    have h : trivialFibrations SSet.{0} (labelMap (fun _ : X ↦ PUnit.unit)) := by
      rw [← cofibrations_rlp, SSet.modelCategoryQuillen.cofibrations_eq]
      exact labelMap_rlp_monomorphisms (fun y ↦ ⟨Classical.arbitrary X, Subsingleton.elim _ _⟩)
    exact (mem_trivialFibrations_iff _).1 h |>.2
  let := hc A
  let := hc B
  exact weakEquivalence_of_postcomp_of_fac (f := labelMap f)
    (g := labelMap (fun _ : B ↦ PUnit.unit)) (fg := labelMap (fun _ : A ↦ PUnit.unit)) rfl

private theorem extendLabels {U V : SSet.{0}} (m : U ⟶ V) [Mono m]
    {A : Type} [Nonempty A] (a : U ⟶ labelNerve A) : ∃ l : V ⟶ labelNerve A, m ≫ l = a := by
  let p := labelMap (fun _ : A ↦ PUnit.unit)
  let t : V ⟶ labelNerve PUnit := labelLift (fun _ ↦ PUnit.unit)
  let := labelMap_lifts_monos (q := fun _ : A ↦ PUnit.unit)
    (fun y ↦ ⟨Classical.arbitrary A, Subsingleton.elim _ _⟩) m
  let sq : CommSq a m p t := ⟨label_eq_on_vertices (fun _ ↦ Subsingleton.elim _ _)⟩
  exact ⟨sq.lift, sq.fac_left⟩

private theorem labelLift_vertex {X : SSet.{0}} {A : Type} (f : X _⦋0⦌ → A) (v : X _⦋0⦌) :
    (labelLift f).app _ v 0 = f v := by
  change f (X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v) = f v
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id, X.map_id]
  rfl

private abbrev Bit (n k : ℕ) := { b : Bool // b = true → k < n }
private def zeroBit (n k : ℕ) : Bit n k := ⟨false, fun h ↦ (Bool.false_ne_true h).elim⟩
private def allZero (n : ℕ) : ∀ k, Bit n k := zeroBit n
private instance (n k : ℕ) : Nonempty (Bit n k) := ⟨zeroBit n k⟩
private instance (n : ℕ) : Nonempty (∀ k, Bit n k) := ⟨allZero n⟩

private abbrev stage (n : ℕ) : D := labels (∀ k, Bit n k) (Bit n) (fun k x ↦ x k)
private def includeBit {m n : ℕ} (h : m ≤ n) (k : ℕ) (b : Bit m k) : Bit n k :=
  ⟨b.val, fun hb ↦ (b.property hb).trans_le h⟩

private def stageMap {m n : ℕ} (h : m ≤ n) : stage m ⟶ stage n :=
  spanNatTrans (labelMap (fun x k ↦ includeBit h k (x k))) (fun k ↦ labelMap (includeBit h k))
    (fun _ ↦ rfl)

private abbrev stages : ℕ ⥤ D where
  obj := stage
  map f := stageMap (leOfHom f)
  map_id n := by
    apply NatTrans.ext
    funext j
    rcases j with ⟨_ | k⟩ <;> apply label_eq_on_vertices <;> intro x <;> rfl
  map_comp f g := by
    apply NatTrans.ext
    funext j
    rcases j with ⟨_ | k⟩ <;> apply label_eq_on_vertices <;> intro x <;> rfl

private theorem stages_cofibrations {m n : ℕ} (f : m ⟶ n) :
    injectiveCofibrations J SSet.{0} (stages.map f) := by
  apply (injectiveCofibrations_iff _).2
  rintro ⟨_ | k⟩
  · change Cofibration (labelMap (fun x : ∀ k, Bit m k ↦ fun k ↦ includeBit (leOfHom f) k (x k)))
    exact (SSet.modelCategoryQuillen.cofibration_iff _).2 (labelMap_mono _ (fun x y h ↦
      funext (fun k ↦ Subtype.ext (congrArg (fun z : Bit n k ↦ z.val) (congrFun h k)))))
  · change Cofibration (labelMap (includeBit (leOfHom f) k))
    exact (SSet.modelCategoryQuillen.cofibration_iff _).2 (labelMap_mono _
      (fun x y h ↦ Subtype.ext (congrArg (fun z : Bit n k ↦ z.val) h)))

private theorem stages_weakEquivalences {m n : ℕ} (f : m ⟶ n) :
    diagramWeakEquivalences J SSet.{0} (stages.map f) := by
  apply (diagramWeakEquivalences_iff _).2
  rintro ⟨_ | k⟩
  · exact labelMap_weak (fun x : ∀ k, Bit m k ↦ fun k ↦ includeBit (leOfHom f) k (x k))
  · exact labelMap_weak (includeBit (leOfHom f) k)

private theorem stage_injectiveFibrations (n : ℕ) :
    injectiveFibrations J SSet.{0} (terminal.from (stage n)) := by
  intro U V g hg
  have hMono (j : J) : Mono (g.app j) := (SSet.modelCategoryQuillen.cofibration_iff _).1
    ((injectiveCofibrations_iff g).1 hg.1 j)
  constructor
  intro a b sq
  have hLeaf (k : ℕ) := extendLabels (A := Bit n k) (g.app (leaf k)) (a.app (leaf k))
  choose l hl using hLeaf
  let f (x : (V.obj center) _⦋0⦌) (k : ℕ) : Bit n k := (l k).app _ ((V.map (edge k)).app _ x) 0
  let L : V ⟶ stage n := spanNatTrans (labelLift f) l (fun k ↦ label_eq_on_vertices (fun x ↦ by
    change f x k = (labelLift f).app _ x 0 k
    rw [labelLift_vertex]))
  refine ⟨⟨L, ?_, terminalIsTerminal.hom_ext _ _⟩⟩
  apply NatTrans.ext
  funext j
  rcases j with ⟨_ | k⟩
  · apply label_eq_on_vertices
    intro x
    apply funext
    intro k
    have hn := ConcreteCategory.congr_hom (NatTrans.congr_app (g.naturality (edge k)) (op ⦋0⦌)) x
    have ha := ConcreteCategory.congr_hom (NatTrans.congr_app (a.naturality (edge k)) (op ⦋0⦌)) x
    have h := congrFun (ConcreteCategory.congr_hom (NatTrans.congr_app (hl k) (op ⦋0⦌))
      ((U.map (edge k)).app _ x)) 0
    change (labelLift f).app _ ((g.app center).app _ x) 0 k = (a.app center).app _ x 0 k
    rw [labelLift_vertex]
    change (l k).app _ ((V.map (edge k)).app _ ((g.app center).app _ x)) 0 = _
    change (g.app (leaf k)).app _ ((U.map (edge k)).app _ x) = _ at hn
    exact (congrArg (fun v ↦ (l k).app _ v 0) hn.symm).trans (h.trans (congrFun ha 0))
  · exact hl k

private abbrev allLabels : D := labels (ℕ → Bool) (fun _ ↦ Bool) (fun k x ↦ x k)

private def stageToAllLabels (n : ℕ) : stage n ⟶ allLabels :=
  spanNatTrans (labelMap (fun x : ∀ k, Bit n k ↦ fun k ↦ (x k).val))
    (fun k ↦ labelMap (fun x : Bit n k ↦ x.val)) (fun _ ↦ rfl)

private def allLabelsCocone : Cocone stages where
  pt := allLabels
  ι :=
    { app := stageToAllLabels
      naturality := by
        intro m n f
        apply NatTrans.ext
        funext j
        rcases j with ⟨_ | k⟩ <;> apply label_eq_on_vertices <;> intro x <;> rfl }

private abbrev H := colimit stages
private def read : H ⟶ allLabels := colimit.desc stages allLabelsCocone

private theorem stage_read (n : ℕ) : colimit.ι stages n ≫ read = stageToAllLabels n :=
  colimit.ι_desc _ _

private abbrev testSource : D := labels PUnit (fun _ ↦ Bool) (fun _ _ ↦ false)
private abbrev testTarget : D := labels Bool (fun _ ↦ Bool) (fun _ ↦ id)

private def test : testSource ⟶ testTarget :=
  spanNatTrans (labelMap (fun _ ↦ false)) (fun _ ↦ 𝟙 _) (fun _ ↦ rfl)

private def chooseBit (k : ℕ) (b : Bool) : Bit (k + 1) k := ⟨b, fun _ ↦ Nat.lt_succ_self k⟩

private def zeroAt (n : ℕ) : labelNerve PUnit ⟶ (stage n).obj center :=
  labelMap (fun _ ↦ allZero n)

private def fullLeaf (k : ℕ) : labelNerve Bool ⟶ H.obj (leaf k) :=
  labelMap (chooseBit k) ≫ (colimit.ι stages (k + 1)).app (leaf k)

private theorem fullLeaf_read (k : ℕ) : fullLeaf k ≫ read.app (leaf k) = 𝟙 _ := by
  have h := NatTrans.congr_app (stage_read (k + 1)) (leaf k)
  change (colimit.ι stages (k + 1)).app (leaf k) ≫ read.app (leaf k) = _ at h
  rw [fullLeaf, Category.assoc, h]
  rfl

private def testTop : testSource ⟶ H :=
  spanNatTrans (zeroAt 0 ≫ (colimit.ι stages 0).app center) fullLeaf (fun k ↦ by
    let f : (0 : ℕ) ⟶ k + 1 := homOfLE (Nat.zero_le _)
    have hzero : zeroAt 0 ≫ (stages.map f).app center = zeroAt (k + 1) := rfl
    have hι := NatTrans.congr_app (colimit.w stages f) center
    change _ ≫ _ = _ at hι
    calc
      testSource.map (edge k) ≫ fullLeaf k =
          zeroAt (k + 1) ≫ (stage (k + 1)).map (edge k) ≫ (colimit.ι stages (k + 1)).app (leaf k) := rfl
      _ = zeroAt (k + 1) ≫ (colimit.ι stages (k + 1)).app center ≫ H.map (edge k) := by
        rw [(colimit.ι stages (k + 1)).naturality]
      _ = (zeroAt 0 ≫ (colimit.ι stages 0).app center) ≫ H.map (edge k) := by
        rw [← hzero, Category.assoc, ← Category.assoc ((stages.map f).app center), hι, Category.assoc])

private theorem test_cofibration : injectiveCofibrations J SSet.{0} test := by
  apply (injectiveCofibrations_iff _).2
  rintro ⟨_ | k⟩
  · exact (SSet.modelCategoryQuillen.cofibration_iff _).2
      (labelMap_mono (fun _ : PUnit ↦ false) (fun _ _ _ ↦ Subsingleton.elim _ _))
  · change Cofibration (𝟙 (labelNerve Bool))
    infer_instance

private theorem test_weak : diagramWeakEquivalences J SSet.{0} test := by
  apply (diagramWeakEquivalences_iff _).2
  rintro ⟨_ | k⟩
  · exact labelMap_weak (fun _ : PUnit ↦ false)
  · change WeakEquivalence (𝟙 (labelNerve Bool))
    infer_instance

private theorem colimit_not_injectivelyFibrant : ¬ injectiveFibrations J SSet.{0} (terminal.from H) := by
  intro h
  let := h test ⟨test_cofibration, test_weak⟩
  let sq : CommSq testTop test (terminal.from H) (terminal.from testTarget) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  let l := sq.lift
  let v : (testTarget.obj center) _⦋0⦌ := fun _ ↦ true
  let x := (l.app center).app _ v
  let ev := (evaluation J SSet.{0}).obj center ⋙ (evaluation SimplexCategoryᵒᵖ (Type 0)).obj (op ⦋0⦌)
  have hc := isColimitOfPreserves ev (colimit.isColimit stages)
  obtain ⟨n, z, hz⟩ := Types.jointly_surjective_of_isColimit hc x
  change ((colimit.ι stages n).app center).app _ z = x at hz
  have hLeft (k : ℕ) : l.app (leaf k) = fullLeaf k := by
    have e := NatTrans.congr_app sq.fac_left (leaf k)
    change 𝟙 _ ≫ l.app (leaf k) = fullLeaf k at e
    rwa [Category.id_comp] at e
  have hTrue (k : ℕ) : (read.app center).app _ x 0 k = true := by
    have hl := ConcreteCategory.congr_hom (NatTrans.congr_app (l.naturality (edge k)) (op ⦋0⦌)) v
    change (l.app (leaf k)).app _ v = (H.map (edge k)).app _ x at hl
    have hr := ConcreteCategory.congr_hom (NatTrans.congr_app (read.naturality (edge k)) (op ⦋0⦌)) x
    have hp := ConcreteCategory.congr_hom (NatTrans.congr_app (fullLeaf_read k) (op ⦋0⦌)) v
    change (read.app (leaf k)).app _ ((fullLeaf k).app _ v) = v at hp
    rw [hLeft k] at hl
    change (read.app (leaf k)).app _ ((H.map (edge k)).app _ x) =
      (allLabels.map (edge k)).app _ ((read.app center).app _ x) at hr
    rw [← hl, hp] at hr
    exact (congrFun hr 0).symm
  exact (Nat.lt_irrefl n) ((z 0 n).property (by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (stage_read n) center)
      (op ⦋0⦌)) z
    change (read.app center).app _ (((colimit.ι stages n).app center).app _ z) = _ at h
    rw [hz] at h
    exact (congrFun (congrFun h 0) n).symm.trans (hTrue n)))


local instance : EnrichedOrdinaryCategory SSet.{0} D :=
  LocalModelStructure.diagramSimplicialEnrichment J

private theorem exists_simplicialInjectiveModel :
    ∃ (M : ModelCategory D), letI := M
      cofibrations D = injectiveCofibrations J SSet.{0} ∧
      weakEquivalences D = diagramWeakEquivalences J SSet.{0} ∧
      fibrations D = injectiveFibrations J SSet.{0} ∧ IsSimplicialModelCategory.{0} D := by
  let : IsLocallyPresentable.{0} SSet.{0} := KanModelStructure.combinatorial.1
  let : IsSmall.{0} modelCategoryQuillen.I.{0} := KanModelStructure.combinatorial.2.1
  have hI : modelCategoryQuillen.I.rlp = trivialFibrations SSet.{0} := by
    rw [← SSet.rlp_monomorphisms, ← modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]
  obtain ⟨M, _, _, _, _, hC, hW, hF, _⟩ := exists_injectiveDiagramModelCategory J SSet.{0}
    modelCategoryQuillen.I modelCategoryQuillen.J hI modelCategoryQuillen.fibrations_eq.symm
  let := M
  exact ⟨M, hC, hW, hF, LocalModelStructure.diagramSimplicialTensorCotensor J,
    LocalModelStructure.isModelCompatible_injective (C := C) M hC hW⟩

/-- Even a sequence of bifibrant objects connected by trivial cofibrations
can have a nonfibrant colimit in a simplicial model category. Here the
comparison to the terminal diagram fails the explicit countable-span
lifting square. -/
theorem countableColimit_of_bifibrants_loses_fibrancy :
    ∃ (M : ModelCategory D) (F : ℕ ⥤ D), letI := M
      IsSimplicialModelCategory.{0} D ∧
      (∀ n, IsCofibrant (F.obj n) ∧ IsFibrant (F.obj n)) ∧
      (∀ {m n} (f : m ⟶ n), trivialCofibrations D (F.map f)) ∧
      ¬ IsFibrant (colimit F) := by
  obtain ⟨M, hC, hW, hF, hA⟩ := exists_simplicialInjectiveModel
  let := M
  refine ⟨M, stages, hA, fun n ↦ ⟨?_, ?_⟩,
    fun f ↦ ?_, ?_⟩
  · exact LocalModelStructure.isCofibrant_of_injectiveCofibrations J hC _
  · rw [isFibrant_iff, fibration_iff, hF]
    exact stage_injectiveFibrations n
  · exact ⟨hC ▸ stages_cofibrations f, hW ▸ stages_weakEquivalences f⟩
  · rw [isFibrant_iff, fibration_iff, hF]
    exact colimit_not_injectivelyFibrant

private def labelTerminal : IsTerminal (labelNerve PUnit) :=
  IsTerminal.ofUniqueHom (fun _ ↦ labelLift (fun _ ↦ PUnit.unit))
    (fun _ _ ↦ label_eq_on_vertices (fun _ ↦ Subsingleton.elim _ _))

private theorem label_weakToTerminal (B : Type) [Nonempty B] {Z : SSet.{0}} (hZ : IsTerminal Z)
    (q : labelNerve B ⟶ Z) : WeakEquivalence q := by
  let p := labelMap (fun _ : B ↦ PUnit.unit)
  let e := labelTerminal.uniqueUpToIso hZ
  have he : p ≫ e.hom = q := hZ.hom_ext _ _
  let : WeakEquivalence p := labelMap_weak _
  rw [← he]
  infer_instance

private theorem stage_weakToTerminal (n : ℕ) :
    diagramWeakEquivalences J SSet.{0} (terminal.from (stage n)) := by
  apply (diagramWeakEquivalences_iff _).2
  rintro ⟨_ | k⟩
  · exact label_weakToTerminal (∀ k, Bit n k)
      (terminalIsTerminal.isTerminalObj ((evaluation J SSet.{0}).obj center) _) _
  · exact label_weakToTerminal (Bit n k)
      (terminalIsTerminal.isTerminalObj ((evaluation J SSet.{0}).obj (leaf k)) _) _

private def zeroSection (n : ℕ) : ⊤_ D ⟶ stage n :=
  spanNatTrans (labelLift (fun _ ↦ allZero n)) (fun k ↦ labelLift (fun _ ↦ zeroBit n k))
    (fun k ↦ label_eq_on_vertices (fun x ↦ by
      change (labelLift (fun _ ↦ zeroBit n k)).app _ _ 0 =
        (labelLift (fun _ ↦ allZero n)).app _ x 0 k
      rw [labelLift_vertex, labelLift_vertex]
      rfl))

private theorem countableTail_over_weaklyTerminal {M : ModelCategory D}
    (hC : @cofibrations D _ M.categoryWithCofibrations = injectiveCofibrations J SSet.{0})
    (hW : @weakEquivalences D _ M.categoryWithWeakEquivalences = diagramWeakEquivalences J SSet.{0})
    (hF : @fibrations D _ M.categoryWithFibrations = injectiveFibrations J SSet.{0})
    {G Y : D} (η : G ⟶ Y) : letI := M
    WeakEquivalence η → IsFibrant Y → WeakEquivalence (terminal.from Y) →
    ∃ (F : ℕ ⥤ D) (p : F ⟶ (Functor.const ℕ).obj Y) (i : G ⟶ F.obj 0),
      i ≫ p.app 0 = η ∧ trivialCofibrations D i ∧
      (∀ n, trivialFibrations D (p.app n)) ∧
      (∀ {m n} (f : m ⟶ n), trivialCofibrations D (F.map f)) ∧
      (∀ n, trivialCofibrations D (colimit.ι F n)) ∧
      WeakEquivalence (colimit.desc F ⟨Y, p⟩) ∧ ¬ IsFibrant (colimit F) := by
  let := M
  intro hη hY hwY
  let d := factorizationData (trivialCofibrations D) (fibrations D) η
  let X := d.Z
  let F := stages ⋙ prod.functor.obj X
  let p : F ⟶ (Functor.const ℕ).obj Y :=
    { app _ := prod.fst ≫ d.p
      naturality _ _ f := by
        change prod.map (𝟙 X) (stages.map f) ≫ prod.fst ≫ d.p = _ ≫ 𝟙 Y
        rw [prod.map_fst_assoc, Category.id_comp, Category.comp_id] }
  let z : X ⟶ F.obj 0 := prod.lift (𝟙 X) (terminal.from X ≫ zeroSection 0)
  have hz : z ≫ prod.fst = 𝟙 X := prod.lift_fst _ _
  let i := d.i ≫ z
  have hstage (n : ℕ) : trivialFibrations D (terminal.from (stage n)) :=
    ⟨hF.symm ▸ stage_injectiveFibrations n, hW.symm ▸ stage_weakToTerminal n⟩
  have hproj (n : ℕ) : trivialFibrations D (prod.fst : F.obj n ⟶ X) :=
    (trivialFibrations D).of_isPullback
      (IsPullback.of_hasBinaryProduct' X (stage n)).flip (hstage n)
  let := ((mem_trivialCofibrations_iff _).1 d.hi).2
  have hp : WeakEquivalence d.p := weakEquivalence_of_precomp_of_fac d.fac
  have hps (n : ℕ) : trivialFibrations D (p.app n) :=
    (trivialFibrations D).comp_mem _ _ (hproj n) ⟨d.hp, hp.mem⟩
  have hCmono : ∀ {U V : D} (g : U ⟶ V), Cofibration g ↔ Mono g := by
    intro U V g
    rw [cofibration_iff, hC, injectiveCofibrations_iff, NatTrans.mono_iff_mono_app]
    exact forall_congr' (fun _ ↦ SSet.modelCategoryQuillen.cofibration_iff _)
  have hzTC : trivialCofibrations D z := by
    let : Mono z := mono_of_mono_fac hz
    let := ((mem_trivialFibrations_iff _).1 (hproj 0)).2
    exact (mem_trivialCofibrations_iff _).2 ⟨(hCmono _).2 inferInstance,
      weakEquivalence_of_postcomp_of_fac hz⟩
  have htrans {m n : ℕ} (f : m ⟶ n) : trivialCofibrations D (F.map f) := by
    let : Mono (stages.map f) := (hCmono _).1 ((cofibration_iff _).2 (hC.symm ▸ stages_cofibrations f))
    let : Mono (F.map f) := inferInstanceAs (Mono (prod.map (𝟙 X) (stages.map f)))
    let := ((mem_trivialFibrations_iff _).1 (hps m)).2
    let := ((mem_trivialFibrations_iff _).1 (hps n)).2
    have hfac : F.map f ≫ p.app n = p.app m :=
      (p.naturality f).trans (Category.comp_id (p.app m))
    exact (mem_trivialCofibrations_iff _).2 ⟨(hCmono _).2 inferInstance,
      weakEquivalence_of_postcomp_of_fac hfac⟩
  let T : (trivialCofibrations D).TransfiniteCompositionOfShape ℕ (colimit.ι F 0) :=
    { F := F, isoBot := Iso.refl _, incl := (colimit.cocone F).ι,
      isColimit := colimit.isColimit F, map_mem := fun _ _ ↦ htrans _ }
  have hι (n : ℕ) : trivialCofibrations D (colimit.ι F n) := by
    let : OrderBot (Set.Ici n) := Set.Ici.orderBot
    let A := T.ici n
    have hle : trivialCofibrations D ≤ (fibrations D).llp := by rw [fibrations_llp]
    have h : (fibrations D).llp (colimit.ι F n) :=
      (fibrations D).llp.transfiniteCompositionsOfShape_le (Set.Ici n) _ ((A.ofLE hle).mem _)
    rwa [fibrations_llp] at h
  let q := colimit.desc F (Cocone.mk Y p)
  let := ((mem_trivialCofibrations_iff _).1 (hι 0)).2
  let := ((mem_trivialFibrations_iff _).1 (hps 0)).2
  have hqFac : colimit.ι F 0 ≫ q = p.app 0 := colimit.ι_desc _ _
  have hq : WeakEquivalence q := weakEquivalence_of_precomp_of_fac hqFac
  refine ⟨F, p, i, ?_, (trivialCofibrations D).comp_mem _ _ d.hi hzTC, hps, (fun f ↦ htrans f), hι, hq, ?_⟩
  · change (d.i ≫ z) ≫ prod.fst ≫ d.p = η
    rw [Category.assoc d.i, ← Category.assoc z, hz, Category.id_comp, d.fac]
  · intro hFib
    have hX : IsFibrant X := by
      let := (fibration_iff d.p).2 d.hp
      exact isFibrant_of_fibration d.p
    let := hp
    let s : ⊤_ D ⟶ X := by
      let f := terminal.from X
      have hf : trivialFibrations D f := by
        refine (mem_trivialFibrations_iff f).2 ⟨(isFibrant_iff _).1 hX, ?_⟩
        rw [show f = d.p ≫ terminal.from Y from terminalIsTerminal.hom_ext _ _]
        infer_instance
      have ht := LocalModelStructure.isCofibrant_of_injectiveCofibrations J hC (⊤_ D)
      let := hasLiftingProperty_of_wfs _ _ ((isCofibrant_iff _).1 ht).mem hf
      let sq : CommSq (initial.to X) (initial.to (⊤_ D)) f (𝟙 _) := ⟨initialIsInitial.hom_ext _ _⟩
      exact sq.lift
    let forward : stages ⟶ F :=
      { app n := prod.lift (terminal.from _ ≫ s) (𝟙 _)
        naturality m n f := by
          change stages.map f ≫ prod.lift (terminal.from (stage n) ≫ s) (𝟙 (stage n)) =
            prod.lift (terminal.from (stage m) ≫ s) (𝟙 (stage m)) ≫ prod.map (𝟙 X) (stages.map f)
          apply prod.hom_ext
          · simp only [Category.assoc, prod.map_fst, Category.comp_id, prod.lift_fst]
            rw [← Category.assoc, terminal.comp_from]
          · simp only [Category.assoc, prod.map_snd, prod.lift_snd, prod.lift_snd_assoc,
              Category.id_comp, Category.comp_id] }
    let backward : F ⟶ stages :=
      { app _ := prod.snd
        naturality _ _ f := prod.map_snd _ _ }
    have hsplit : forward ≫ backward = 𝟙 stages := by
      apply NatTrans.ext
      funext n
      exact prod.lift_snd _ _
    let col : (ℕ ⥤ D) ⥤ D := colim
    have hsplit' : col.map forward ≫ col.map backward = 𝟙 H := by
      rw [← col.map_comp, hsplit, col.map_id]
      rfl
    let r : RetractArrow (terminal.from H) (terminal.from (colimit F)) :=
      { i := Arrow.homMk (col.map forward) (𝟙 _) (terminalIsTerminal.hom_ext _ _)
        r := Arrow.homMk (col.map backward) (𝟙 _) (terminalIsTerminal.hom_ext _ _)
        retract := Arrow.hom_ext _ _ hsplit' (Category.id_comp _) }
    apply colimit_not_injectivelyFibrant
    rw [← hF]
    exact (fibrations D).of_retract r ((fibration_iff _).1 ((isFibrant_iff _).1 hFib))

open HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.OrdinaryCofibrantStrictification

attribute [local instance] kanQuillen_isMonoidalModelCategory

private abbrev K := Discrete PUnit
private abbrev vertex : K := ⟨PUnit.unit⟩
private abbrev terminalSeed : K ⥤ D := (Functor.const K).obj (⊤_ D)
private abbrev augmentation := coherentRealizationOrdinaryAugmentation K
private abbrev terminalCoherent :=
  (restriction D augmentation).obj (EnrichedFunctorCategory.of (DiscreteIndex.enrich terminalSeed))

private def terminalWeighted (M : ModelCategory D)
    (hA : letI := M; IsSimplicialModelCategory.{0} D)
    (hG : letI := M; ∀ x, IsCofibrant (terminalCoherent.toEnrichedFunctor.obj x)) :
    Result terminalCoherent := by
  let := M
  let hM := isEnrichedModelCategory_iff_isSimplicialModelCategory.2 hA
  let T := hM.tensored.some
  let S := hM.cotensored.some
  exact strictification T S ((T.isLeftQuillenBifunctor_iff S).1 (hM.tensor T)) terminalCoherent hG

/-- In the injective simplicial model, the actual weighted output of the
terminal seed admits a countable sequence over its chosen fibrant replacement
with componentwise trivial-cofibration transitions. Every stage comparison
is a trivial fibration. The colimit still compares by a weak equivalence to
that same target and has a nonfibrant source. A trivial-cofibration factor
of the colimit comparison retracts over every stage and has no single
retraction over the chosen target. -/
theorem actualWeightedComparison_has_nonfibrant_countableColimit :
    ∃ (M : ModelCategory D), letI := M
      ∃ (hA : IsSimplicialModelCategory.{0} D)
        (hG : ∀ x, IsCofibrant (terminalCoherent.toEnrichedFunctor.obj x)),
        let w := terminalWeighted M hA hG
        let r := weakFibrantDiagramReplacement hA w.strict
        ∃ (F : ℕ ⥤ D) (p : F ⟶ (Functor.const ℕ).obj (r.target.obj vertex))
          (i : w.strict.obj vertex ⟶ F.obj 0),
          i ≫ p.app 0 = r.η.app vertex ∧ trivialCofibrations D i ∧
          (∀ n, trivialFibrations D (p.app n)) ∧
          (∀ {m n} (f : m ⟶ n), trivialCofibrations D (F.map f)) ∧
          let lim := colimit.desc F (Cocone.mk (r.target.obj vertex) p)
          WeakEquivalence lim ∧ ¬ IsFibrant (colimit F) ∧
          ∃ (E : D) (m : colimit F ⟶ E) (q : E ⟶ r.target.obj vertex),
            trivialCofibrations D m ∧ Fibration q ∧ m ≫ q = lim ∧
            (∀ n : ℕ, ∃ l : E ⟶ colimit F, l ≫ lim = q ∧
              colimit.ι F n ≫ m ≫ l = colimit.ι F n) ∧
            ¬ ∃ l : E ⟶ colimit F, l ≫ lim = q ∧ m ≫ l = 𝟙 _ := by
  obtain ⟨M, hC, hW, hF, hA⟩ := exists_simplicialInjectiveModel
  let := M
  have hG (x) : IsCofibrant (terminalCoherent.toEnrichedFunctor.obj x) :=
    LocalModelStructure.isCofibrant_of_injectiveCofibrations J hC _
  let w := terminalWeighted M hA hG
  let r := weakFibrantDiagramReplacement hA w.strict
  let hM := isEnrichedModelCategory_iff_isSimplicialModelCategory.2 hA
  let T := hM.tensored.some
  let S := hM.cotensored.some
  obtain ⟨q, hq⟩ := OrdinaryWeightedCofibrantCover.strictification_exists_weakCover terminalSeed
    (𝟙 terminalCoherent) T S ((T.isLeftQuillenBifunctor_iff S).1 (hM.tensor T)) hG
    (fun x ↦ by rw [component_id]; infer_instance)
  have hq₀ : WeakEquivalence (q.app vertex) := hq vertex
  have hqFac : r.η.app vertex ≫ terminal.from (r.target.obj vertex) = q.app vertex :=
    terminalIsTerminal.hom_ext _ _
  have hcomp : weakEquivalences D (r.η.app vertex ≫ terminal.from (r.target.obj vertex)) := by
    rw [hqFac]
    exact (weakEquivalence_iff _).1 hq₀
  have hY : WeakEquivalence (terminal.from (r.target.obj vertex)) :=
    (weakEquivalence_iff _).2 ((weakEquivalences D).of_precomp _ _
      ((weakEquivalence_iff _).1 (r.weakEquivalence vertex)) hcomp)
  obtain ⟨F, p, i, hfac, hi, hps, htrans, hι, hWeak, hNonfib⟩ :=
    countableTail_over_weaklyTerminal hC hW hF (r.η.app vertex)
      (r.weakEquivalence vertex) (r.fibrant vertex) hY
  let lim := colimit.desc F (Cocone.mk (r.target.obj vertex) p)
  let d := factorizationData (trivialCofibrations D) (fibrations D) lim
  refine ⟨M, hA, hG, F, p, i, hfac, hi, hps, htrans, hWeak, hNonfib,
    d.Z, d.i, d.p, d.hi, (fibration_iff _).2 d.hp, d.fac, ?_, ?_⟩
  · intro n
    let leg := colimit.ι F n
    have hp : leg ≫ lim = p.app n := colimit.ι_desc _ _
    let sq : CommSq (𝟙 _) (leg ≫ d.i) (p.app n) d.p :=
      ⟨by rw [Category.id_comp, Category.assoc, d.fac, hp]⟩
    let := hasLiftingProperty_of_wfs _ _ ((trivialCofibrations D).comp_mem leg d.i (hι n) d.hi) (hps n).1
    refine ⟨sq.lift ≫ leg, by rw [Category.assoc, hp, sq.fac_right], ?_⟩
    calc
      leg ≫ d.i ≫ (sq.lift ≫ leg) = ((leg ≫ d.i) ≫ sq.lift) ≫ leg := by simp only [Category.assoc]
      _ = leg := by rw [sq.fac_left, Category.id_comp]
  · rintro ⟨l, hl, hr⟩
    let comparison : RetractArrow lim d.p :=
      { i := Arrow.homMk d.i (𝟙 _) (d.fac.trans (Category.comp_id _).symm)
        r := Arrow.homMk l (𝟙 _) (hl.trans (Category.comp_id _).symm)
        retract := Arrow.hom_ext _ _ hr (Category.id_comp _) }
    let := (fibration_iff lim).2 ((fibrations D).of_retract comparison d.hp)
    let := r.fibrant vertex
    exact hNonfib (isFibrant_of_fibration lim)

end

end HigherToposTheory.Examples.StrictificationCountableFibrancy
