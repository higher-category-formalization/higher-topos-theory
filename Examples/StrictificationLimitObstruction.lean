module

import HigherToposTheory.Chapter1.WalkingArrowProductNoncofibrancy
import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import HigherToposTheory.Chapter1.SimplicialModelCategoryOpposite
import HigherToposTheory.Chapter4.StrictDiagramMappingPath
import HigherToposTheory.Chapter4.StrictificationCoinducedCompression
import HigherToposTheory.Chapter4.StrictificationProjectivePresheafCover
import HigherToposTheory.Chapter4.OrdinaryWeightedCofibrantCover
import HigherToposTheory.Chapter4.OrdinaryWeakFibrantReplacement
import Mathlib.Data.ZMod.Basic
import all HigherToposTheory.Chapter1.ProperDiagramModelCategories
import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerProjectiveSimplicial
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
import Mathlib.CategoryTheory.Limits.Types.Products
import LeanFormalizations.Quasicategories.WalkingIdempotent

/-!
# An inverse limit can lose cofibrancy during strictification

The ambient model category is the projective Kan–Quillen category of
simplicial diagrams on the walking idempotent. A projectively cofibrant
diagram has at most two vertices over any image of its idempotent. This
constraint can fail in the product of two bifibrant diagrams.
-/

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MorphismProperty Opposite SSet
open HigherToposTheory HigherToposTheory.WalkingArrowProduct
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.StrictificationLimitObstruction

noncomputable section

set_option backward.isDefEq.respectTransparency false

abbrev Index := WalkingIdempotent.{0}
abbrev D := Index ⥤ SSet.{0}

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory
local instance : ModelCategory D := projectiveKanQuillenModelCategory Index

private abbrev j : Index := SingleObj.star _
private abbrev e : j ⟶ j := ULift.up WalkingIdempotentEnd.idempotent

private abbrev Vertices (X : D) : Type := (X.obj j) _⦋0⦌

private def action (X : D) (v : Vertices X) : Vertices X :=
  (X.map e).app _ v

private theorem action_idem (X : D) (v : Vertices X) :
    action X (action X v) = action X v := by
  have h := (X.map_comp e e).symm
  change X.map e ≫ X.map e = X.map e at h
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) v

private theorem commutes {X Y : D} (f : X ⟶ Y) (v : Vertices X) :
    (f.app j).app _ (action X v) = action Y ((f.app j).app _ v) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality e) (op ⦋0⦌)) v

private def labelAction {V : Type} (t : V → V) (ht : ∀ v, t (t v) = t v) : D where
  obj _ := labelNerve V
  map f :=
    match f.down with
    | .identity => 𝟙 _
    | .idempotent => labelMap t
  map_id _ := rfl
  map_comp {_ _ _} f g := by
    rcases f with ⟨f⟩
    rcases g with ⟨g⟩
    cases f <;> cases g
    · exact (Category.id_comp _).symm
    · exact (Category.id_comp _).symm
    · exact (Category.comp_id _).symm
    · apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro x
      funext k
      exact (ht (x k)).symm

private def mapLabels {U V : Type} {s : U → U} {t : V → V} {hs ht}
    (p : U → V) (hp : ∀ u, p (s u) = t (p u)) : labelAction s hs ⟶ labelAction t ht where
  app _ := labelMap p
  naturality _ _ f := by
    rcases f with ⟨f⟩
    cases f
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro x
      funext k
      exact hp (x k)

private def readLabels (X : D) : X ⟶ labelAction (action X) (action_idem X) where
  app x := labelLift (fun v ↦ (X.map (eqToHom (Subsingleton.elim x j))).app _ v)
  naturality x y f := by
    have hx : x = j := Subsingleton.elim _ _
    have hy : y = j := Subsingleton.elim _ _
    subst x
    subst y
    rcases f with ⟨f⟩
    cases f
    · change X.map (𝟙 j) ≫ _ = _ ≫ 𝟙 _
      rw [X.map_id, Category.id_comp, Category.comp_id]
    · apply label_eq_on_vertices
      intro v
      have hd : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 _ := Subsingleton.elim _ _
      simp only [eqToHom_refl, X.map_id, NatTrans.id_app, types_id_apply]
      change (X.obj j).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (action X v) =
        action X ((X.obj j).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v)
      rw [hd, CategoryTheory.Functor.map_id]
      rfl

private theorem readLabels_vertex (X : D) (v : Vertices X) :
    ((readLabels X).app j).app (op ⦋0⦌) v 0 = v := by
  have hd : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 _ := Subsingleton.elim _ _
  change (X.map (eqToHom _)).app _ ((X.obj j).map _ v) = v
  simp only [eqToHom_refl, X.map_id, NatTrans.id_app, types_id_apply, hd, CategoryTheory.Functor.map_id]

private def freeLabels (V : Type) (a : V × Bool) : V × Bool := (a.1, true)

private def freeLabelProjection (X : D) (a : Vertices X × Bool) : Vertices X :=
  if a.2 then action X a.1 else a.1

private def labelCover (X : D) :
    labelAction (freeLabels (Vertices X)) (fun _ ↦ rfl) ⟶
      labelAction (action X) (action_idem X) :=
  mapLabels (freeLabelProjection X) (fun ⟨x,b⟩ ↦ by
    cases b
    · rfl
    · exact (action_idem X x).symm)

private theorem labelCover_trivial (X : D) : trivialFibrations D (labelCover X) := by
  have h (k : Index) : trivialFibrations SSet.{0} ((labelCover X).app k) := by
    rw [← cofibrations_rlp, SSet.modelCategoryQuillen.cofibrations_eq]
    exact labelMap_rlp_monomorphisms
      (show Function.Surjective (freeLabelProjection X) from fun v ↦ ⟨(v, false), rfl⟩)
  constructor
  · rw [projectiveKanQuillenModelCategory_fibrations]
    exact fun k ↦ (h k).1
  · rw [projectiveKanQuillenModelCategory_weakEquivalences]
    exact fun k ↦ (h k).2

private theorem cofibrant_three_vertices {X : D} (hX : IsCofibrant X)
    (a b c : Vertices X) (hab : action X a = action X b) (hbc : action X b = action X c) :
    a = b ∨ a = c ∨ b = c := by
  let p := labelCover X
  let _ : IsCofibrant X := hX
  let : HasLiftingProperty (initial.to X) p :=
    hasLiftingProperty_of_wfs (initial.to X) p (mem_cofibrations _) (labelCover_trivial X)
  let sq : CommSq (initial.to _) (initial.to X) p (readLabels X) :=
    ⟨initial.hom_ext _ _⟩
  let l := sq.lift
  have hl : l ≫ p = readLabels X := sq.fac_right
  let name (v : Vertices X) := (l.app j).app (op ⦋0⦌) v 0
  have hname (v : Vertices X) : freeLabelProjection X (name v) = v := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app hl j) (op ⦋0⦌)) v
    exact (congrFun h 0).trans (readLabels_vertex X v)
  have hfst (v : Vertices X) : (name (action X v)).1 = (name v).1 := by
    have h := commutes l v
    change (l.app j).app _ (action X v) =
      (fun k : Fin 1 ↦ freeLabels (Vertices X) ((l.app j).app _ v k)) at h
    have h' := congrArg (fun a : Fin 1 → Vertices X × Bool ↦ (a 0).1) h
    exact h'
  have hkey {v w : Vertices X} (hvw : action X v = action X w) :
      (name v).1 = (name w).1 :=
    (hfst v).symm.trans ((congrArg (fun x ↦ (name x).1) hvw).trans (hfst w))
  have hinj {v w : Vertices X} (hk : (name v).1 = (name w).1) (hb : (name v).2 = (name w).2) : v = w :=
    (hname v).symm.trans ((congrArg (freeLabelProjection X) (Prod.ext hk hb)).trans (hname w))
  have color : (name a).2 = (name b).2 ∨ (name a).2 = (name c).2 ∨ (name b).2 = (name c).2 := by
    cases (name a).2 <;> cases (name b).2 <;> cases (name c).2 <;> decide
  exact color.imp (hinj (hkey hab)) (Or.imp (hinj (hkey (hab.trans hbc))) (hinj (hkey hbc)))


private abbrev point : SSet.{0} := Δ[0]
private abbrev freeEval := evaluationLeftAdjoint SSet.{0} j
private abbrev regular := freeEval.obj point

private theorem cofibrant_regular : IsCofibrant regular := by
  let : freeEval.IsLeftAdjoint := ⟨_, ⟨evaluationAdjunctionRight SSet.{0} j⟩⟩
  have h₀ := initialIsInitial.isInitialObj freeEval (⊥_ SSet.{0})
  apply (isCofibrant_iff_of_isInitial (freeEval.map (initial.to point)) h₀).2
  rw [cofibration_iff, projectiveKanQuillenModelCategory_cofibrations]
  intro U V p hp
  apply ((evaluationAdjunctionRight SSet.{0} j).hasLiftingProperty_iff (initial.to point) p).2
  have hi : Cofibration (initial.to point) :=
    (SSet.modelCategoryQuillen.cofibration_iff (initial.to point)).2 inferInstance
  exact hasLiftingProperty_of_wfs (W₁ := cofibrations SSet.{0})
    (W₂ := trivialFibrations SSet.{0}) _ _ ((cofibration_iff _).1 hi) ⟨hp.1 j, hp.2 j⟩

private abbrev absorbing (x : Index) : j ⟶ x :=
  ULift.up WalkingIdempotentEnd.idempotent

private def terminalSection : ⊤_ D ⟶ regular where
  app x := SSet.stdSimplex.isTerminalObj₀.from _ ≫ Sigma.ι (fun _ : j ⟶ x ↦ point) (absorbing x)
  naturality x y f := by
    have h : absorbing x ≫ f = absorbing y := by
      rcases f with ⟨f⟩
      cases f <;> rfl
    rw [← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext
      ((⊤_ D).map f ≫ SSet.stdSimplex.isTerminalObj₀.from _)
      (SSet.stdSimplex.isTerminalObj₀.from _), Category.assoc]
    congr 1
    symm
    change Sigma.ι _ (absorbing x) ≫ Sigma.desc
      (fun g : j ⟶ x ↦ Sigma.ι (fun _ : j ⟶ y ↦ point) (g ≫ f)) = _
    rw [Sigma.ι_comp_desc, h]

private theorem cofibrant_terminal : IsCofibrant (⊤_ D) := by
  let r : RetractArrow (initial.to (⊤_ D)) (initial.to regular) :=
    ⟨Arrow.homMk (𝟙 _) terminalSection (initial.hom_ext _ _),
      Arrow.homMk (𝟙 _) (terminal.from regular) (initial.hom_ext _ _),
      Arrow.hom_ext _ _ (Category.id_comp _) (terminal.hom_ext _ _)⟩
  exact (cofibration_iff _).2
    ((cofibrations D).of_retract r ((cofibration_iff _).1 cofibrant_regular))

private abbrev pointVertex : point _⦋0⦌ := SSet.yonedaEquiv (𝟙 point)

private def regularVertex (f : j ⟶ j) : Vertices regular :=
  (Sigma.ι (fun _ : j ⟶ j ↦ point) f).app _ pointVertex

private theorem regularVertex_moves :
    action regular (regularVertex (𝟙 j)) = regularVertex e := by
  have h : Sigma.ι (fun _ : j ⟶ j ↦ point) (𝟙 j) ≫ regular.map e =
      Sigma.ι (fun _ : j ⟶ j ↦ point) e := by
    change Sigma.ι _ (𝟙 j) ≫ Sigma.desc
      (fun g : j ⟶ j ↦ Sigma.ι (fun _ : j ⟶ j ↦ point) (g ≫ e)) = _
    rw [Sigma.ι_comp_desc, Category.id_comp]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) pointVertex

private theorem regularVertex_ne : regularVertex (𝟙 j) ≠ regularVertex e := by
  let flag (f : j ⟶ j) : Bool :=
    match f.down with
    | .identity => false
    | .idempotent => true
  let g : regular.obj j ⟶ labelNerve Bool :=
    Sigma.desc (fun f : j ⟶ j ↦ SSet.const (fun _ : Fin 1 ↦ flag f))
  have hg (f : j ⟶ j) : g.app (op ⦋0⦌) (regularVertex f) 0 = flag f := by
    have h : Sigma.ι _ f ≫ g = SSet.const (fun _ : Fin 1 ↦ flag f) := Sigma.ι_comp_desc _ f
    exact congrFun (ConcreteCategory.congr_hom (NatTrans.congr_app h _) pointVertex) 0
  intro h
  have h' := (hg (𝟙 j)).symm.trans ((congrArg (fun v ↦ g.app _ v 0) h).trans (hg e))
  exact Bool.false_ne_true h'

private abbrev evVertices : D ⥤ Type :=
  (CategoryTheory.evaluation Index SSet.{0}).obj j ⋙
    (CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type 0)).obj (op ⦋0⦌)

private def vertexProduct (B : D) : Vertices (B ⨯ B) ≅ Vertices B × Vertices B :=
  asIso (prodComparison evVertices B B) ≪≫ Types.binaryProductIso _ _

private theorem vertexProduct_fst (B : D) (v : Vertices (B ⨯ B)) :
    ((vertexProduct B).hom v).1 = ((prod.fst : B ⨯ B ⟶ B).app j).app _ v := by
  have h : (vertexProduct B).hom ≫ ↾Prod.fst = evVertices.map (prod.fst : B ⨯ B ⟶ B) := by
    change (prodComparison evVertices B B ≫ (Types.binaryProductIso _ _).hom) ≫
      ↾Prod.fst = _
    rw [Category.assoc, Types.binaryProductIso_hom_comp_fst, prodComparison_fst]
  exact ConcreteCategory.congr_hom h v

private theorem vertexProduct_snd (B : D) (v : Vertices (B ⨯ B)) :
    ((vertexProduct B).hom v).2 = ((prod.snd : B ⨯ B ⟶ B).app j).app _ v := by
  have h : (vertexProduct B).hom ≫ ↾Prod.snd = evVertices.map (prod.snd : B ⨯ B ⟶ B) := by
    change (prodComparison evVertices B B ≫ (Types.binaryProductIso _ _).hom) ≫
      ↾Prod.snd = _
    rw [Category.assoc, Types.binaryProductIso_hom_comp_snd, prodComparison_snd]
  exact ConcreteCategory.congr_hom h v

private theorem vertexProduct_action (B : D) (v : Vertices (B ⨯ B)) :
    (vertexProduct B).hom (action (B ⨯ B) v) =
      Prod.map (action B) (action B) ((vertexProduct B).hom v) := by
  apply Prod.ext
  · simp only [vertexProduct_fst, Prod.map_fst]
    exact commutes (prod.fst : B ⨯ B ⟶ B) v
  · simp only [vertexProduct_snd, Prod.map_snd]
    exact commutes (prod.snd : B ⨯ B ⟶ B) v

private theorem product_noncofibrant {B : D} {x y : Vertices B}
    (hne : x ≠ y) (he : action B x = action B y) : ¬ IsCofibrant (B ⨯ B) := by
  intro h
  let eqv := (vertexProduct B).toEquiv
  let a := eqv.symm (x, x)
  let b := eqv.symm (x, y)
  let c := eqv.symm (y, x)
  have ha : eqv (action (B ⨯ B) a) = (action B x, action B x) := by
    change (vertexProduct B).hom (action (B ⨯ B) a) = _
    rw [vertexProduct_action]
    change Prod.map (action B) (action B) (eqv a) = _
    rw [Equiv.apply_symm_apply]
    rfl
  have hb : eqv (action (B ⨯ B) b) = (action B x, action B y) := by
    change (vertexProduct B).hom (action (B ⨯ B) b) = _
    rw [vertexProduct_action]
    change Prod.map (action B) (action B) (eqv b) = _
    rw [Equiv.apply_symm_apply]
    rfl
  have hc : eqv (action (B ⨯ B) c) = (action B y, action B x) := by
    change (vertexProduct B).hom (action (B ⨯ B) c) = _
    rw [vertexProduct_action]
    change Prod.map (action B) (action B) (eqv c) = _
    rw [Equiv.apply_symm_apply]
    rfl
  have hab : action (B ⨯ B) a = action (B ⨯ B) b :=
    eqv.injective (ha.trans ((congrArg (fun u ↦ (action B x, u)) he).trans hb.symm))
  have hbc : action (B ⨯ B) b = action (B ⨯ B) c :=
    eqv.injective (hb.trans ((Prod.ext he he.symm).trans hc.symm))
  rcases cofibrant_three_vertices h a b c hab hbc with h' | h' | h'
  · apply hne
    have hh := congrArg (fun v ↦ (eqv v).2) h'
    simpa only [a, b, Equiv.apply_symm_apply] using hh
  · apply hne
    have hh := congrArg (fun v ↦ (eqv v).1) h'
    simpa only [a, c, Equiv.apply_symm_apply] using hh
  · apply hne
    have hh := congrArg (fun v ↦ (eqv v).1) h'
    simpa only [b, c, Equiv.apply_symm_apply] using hh


open HigherToposTheory.WeakExponentialLimit.Dugger

local instance : EnrichedOrdinaryCategory SSet.{0} D :=
  projectivePresheafEnrichedOrdinaryCategory Index

/-- In the projective simplicial model category on the walking idempotent,
the cospan `B ⟶ * ← B` has bifibrant values and trivial fibration legs.
The pointwise trivial cofibration from the terminal cospan induces a weak
equivalence to its inverse limit, which is fibrant and fails to be cofibrant.
The idempotent moves a vertex of `B`. -/
theorem inverseSpan_limit_loses_cofibrancy :
    IsSimplicialModelCategory.{0} D ∧
    ∃ (B : D) (ι : ⊤_ D ⟶ B),
      IsCofibrant (⊤_ D) ∧ IsCofibrant B ∧
      trivialFibrations D (terminal.from B) ∧ trivialCofibrations D ι ∧
      (∃ v : Vertices B, action B v ≠ v) ∧
      IsFibrant (B ⨯ B) ∧ WeakEquivalence (prod.lift ι ι) ∧
      ¬ IsCofibrant (B ⨯ B) ∧ ¬ Cofibration (prod.lift ι ι) := by
  let : IsCofibrant regular := cofibrant_regular
  let : IsCofibrant (⊤_ D) := cofibrant_terminal
  let d := factorizationData (cofibrations D) (trivialFibrations D)
    (terminal.from ((⊤_ D) ⨿ regular))
  let B := d.Z
  let ι : ⊤_ D ⟶ B := coprod.inl ≫ d.i
  let k : regular ⟶ B := coprod.inr ≫ d.i
  let : Cofibration d.i := (cofibration_iff _).2 d.hi
  have hι : Cofibration ι := inferInstanceAs (Cofibration (coprod.inl ≫ d.i))
  have hk : Cofibration k := inferInstanceAs (Cofibration (coprod.inr ≫ d.i))
  let _ : Cofibration ι := hι
  have hB : IsCofibrant B := isCofibrant_of_cofibration ι
  have hterm : trivialFibrations D (terminal.from B) := by
    rw [terminal.hom_ext (terminal.from B) d.p]
    exact d.hp
  let _ := ((mem_trivialFibrations_iff _).1 hterm).1
  let _ := ((mem_trivialFibrations_iff _).1 hterm).2
  have hιw : WeakEquivalence ι := by
    have h : ι ≫ terminal.from B = 𝟙 (⊤_ D) := terminal.hom_ext _ _
    exact weakEquivalence_of_postcomp_of_fac h
  have hp : projectiveCofibrations Index SSet.{0} k := by
    rw [← projectiveKanQuillenModelCategory_cofibrations]
    exact (cofibration_iff _).1 hk
  have hmono : Mono (k.app j) :=
    (SSet.modelCategoryQuillen.cofibration_iff _).1
      ((injectiveCofibrations_iff k).1 (projectiveCofibrations_le_injectiveCofibrations k hp) j)
  let _ : Mono (k.app j) := hmono
  have hinj : Function.Injective ((k.app j).app (op ⦋0⦌)) :=
    (mono_iff_injective _).1 inferInstance
  let x : Vertices B := (k.app j).app _ (regularVertex (𝟙 j))
  let y : Vertices B := (k.app j).app _ (regularVertex e)
  have hxy : x ≠ y := fun h ↦ regularVertex_ne (hinj h)
  have hmove : action B x = y :=
    (commutes k (regularVertex (𝟙 j))).symm.trans
      (congrArg (fun v ↦ (k.app j).app (op ⦋0⦌) v) regularVertex_moves)
  have hprod : ¬ IsCofibrant (B ⨯ B) :=
    product_noncofibrant hxy (by rw [← hmove, action_idem])
  have hfst : trivialFibrations D (prod.fst : B ⨯ B ⟶ B) :=
    (trivialFibrations D).of_isPullback (IsPullback.of_hasBinaryProduct' B B).flip hterm
  have htermProd : trivialFibrations D (terminal.from (B ⨯ B)) := by
    rw [terminal.hom_ext (terminal.from (B ⨯ B)) (prod.fst ≫ terminal.from B)]
    exact (trivialFibrations D).comp_mem _ _ hfst hterm
  let _ := ((mem_trivialFibrations_iff _).1 htermProd).2
  have hweak : WeakEquivalence (prod.lift ι ι) :=
    weakEquivalence_of_postcomp_of_fac
      (terminal.hom_ext (prod.lift ι ι ≫ terminal.from (B ⨯ B)) (𝟙 (⊤_ D)))
  refine ⟨projectivePresheaf_isSimplicialModelCategory Index, B, ι, cofibrant_terminal, hB, hterm,
    ⟨(cofibration_iff _).1 hι, (weakEquivalence_iff _).1 hιw⟩, ⟨x, hmove ▸ Ne.symm hxy⟩,
    ((mem_trivialFibrations_iff _).1 htermProd).1, hweak, hprod, ?_⟩
  intro h
  let _ := h
  exact hprod (isCofibrant_of_cofibration (prod.lift ι ι))

private theorem cofibrant_op {X : D} (hX : IsFibrant X) : IsCofibrant (op X) := by
  let := hX
  exact (isCofibrant_iff_of_isInitial (terminal.from X).op terminalIsTerminal.op).2
    ((cofibration_op_iff (terminal.from X)).2 inferInstance)

private theorem fibrant_op_iff {X : D} : IsFibrant (op X) ↔ IsCofibrant X :=
  (isFibrant_iff_of_isTerminal (initial.to X).op initialIsInitial.op).trans
    (fibration_op_iff _)

/-- The dual direct span has bifibrant values and trivial cofibration legs.
Its induced weak equivalence to the initial value has a cofibrant, nonfibrant
source, even though the individual comparison maps are trivial fibrations. -/
theorem directSpan_colimit_loses_fibrancy :
    IsSimplicialModelCategory.{0} Dᵒᵖ ∧
    ∃ (B : D) (ι : ⊤_ D ⟶ B),
      (IsCofibrant (op (⊤_ D)) ∧ IsFibrant (op (⊤_ D))) ∧
      (IsCofibrant (op B) ∧ IsFibrant (op B)) ∧
      trivialCofibrations Dᵒᵖ (terminal.from B).op ∧ trivialFibrations Dᵒᵖ ι.op ∧
      (∃ v : Vertices B, action B v ≠ v) ∧
      IsPushout (terminal.from B).op (terminal.from B).op
        (prod.fst : B ⨯ B ⟶ B).op (prod.snd : B ⨯ B ⟶ B).op ∧
      ((prod.fst : B ⨯ B ⟶ B).op ≫ (prod.lift ι ι).op = ι.op) ∧
      ((prod.snd : B ⨯ B ⟶ B).op ≫ (prod.lift ι ι).op = ι.op) ∧
      IsCofibrant (op (B ⨯ B)) ∧ WeakEquivalence (prod.lift ι ι).op ∧
      ¬ IsFibrant (op (B ⨯ B)) ∧ ¬ Fibration (prod.lift ι ι).op := by
  obtain ⟨hD, B, ι, ht, hB, htf, htc, hm, hp, hw, hc, hi⟩ := inverseSpan_limit_loses_cofibrancy
  obtain ⟨htf, htfw⟩ := (mem_trivialFibrations_iff _).1 htf
  obtain ⟨htc, htcw⟩ := (mem_trivialCofibrations_iff _).1 htc
  have ht' : IsFibrant (⊤_ D) :=
    (isFibrant_iff_of_isTerminal (𝟙 (⊤_ D)) terminalIsTerminal).2 inferInstance
  refine ⟨hD.op, B, ι, ⟨cofibrant_op ht', fibrant_op_iff.2 ht⟩,
    ⟨cofibrant_op htf, fibrant_op_iff.2 hB⟩,
    (mem_trivialCofibrations_iff _).2 ⟨(cofibration_op_iff _).2 htf, (weakEquivalences_op_iff _).2 htfw⟩,
    (mem_trivialFibrations_iff _).2 ⟨(fibration_op_iff _).2 htc, (weakEquivalences_op_iff _).2 htcw⟩,
    hm, (IsPullback.of_hasBinaryProduct' B B).flip.op, ?_, ?_, cofibrant_op hp,
    (weakEquivalences_op_iff _).2 hw,
    mt fibrant_op_iff.1 hc, mt (fibration_op_iff _).1 hi⟩
  · simpa only [op_comp] using congrArg Quiver.Hom.op (prod.lift_fst ι ι)
  · simpa only [op_comp] using congrArg Quiver.Hom.op (prod.lift_snd ι ι)

section FreeAttachment

open CategoryTheory.ComposableArrows

private def zeroTo (j : Fin 2) : (0 : Fin 2) ⟶ j :=
  homOfLE (Fin.zero_le j)

private def freeAtZero :
    (Functor.const (Fin 2) : Dᵒᵖ ⥤ _) ⊣ (evaluation (Fin 2) Dᵒᵖ).obj 0 :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X G ↦
        { toFun := fun t ↦ t.app 0
          invFun := fun f ↦
            { app := fun j ↦ f ≫ G.map (zeroTo j)
              naturality := fun i j a ↦ by
                change 𝟙 X ≫ _ = _
                rw [Category.id_comp, Category.assoc, ← G.map_comp]
                rfl }
          left_inv := fun t ↦ by
            apply NatTrans.ext
            funext j
            have e := t.naturality (zeroTo j)
            change 𝟙 X ≫ t.app j = t.app 0 ≫ G.map (zeroTo j) at e
            rw [Category.id_comp] at e
            exact e.symm
          right_inv := fun f ↦ by
            change f ≫ G.map (zeroTo 0) = f
            rw [show zeroTo 0 = 𝟙 _ from Subsingleton.elim _ _, G.map_id]
            exact Category.comp_id _ }
      homEquiv_naturality_left_symm := fun f g ↦ by
        apply NatTrans.ext
        funext j
        exact Category.assoc f g _
      homEquiv_naturality_right := fun _ _ ↦ rfl }

private theorem projective_initial_mk₁ {S B : Dᵒᵖ} (hS : IsInitial S) (f : S ⟶ B)
    (hf : Cofibration f) :
    HigherToposTheory.projectiveCofibrations (Fin 2) Dᵒᵖ (initial.to (mk₁ f)) := by
  apply (HigherToposTheory.projectiveCofibrations_iff _).2
  intro P Q p hP hW
  constructor
  intro a η sq
  let l₀ := hS.to (P.obj 0)
  have h₀ : l₀ ≫ p.app 0 = η.app 0 := hS.hom_ext _ _
  let s : CommSq (l₀ ≫ P.map (zeroTo 1)) f (p.app 1) (η.app 1) := ⟨by
    have he := p.naturality (zeroTo 1)
    change P.map (zeroTo 1) ≫ p.app 1 = p.app 0 ≫ Q.map (zeroTo 1) at he
    rw [Category.assoc, he, ← Category.assoc, h₀]
    exact (η.naturality (zeroTo 1)).symm⟩
  have hp : trivialFibrations Dᵒᵖ (p.app 1) := ⟨hP 1, hW 1⟩
  let hl := hasLiftingProperty_of_wfs _ _ ((cofibration_iff _).1 hf) hp
  let := hl.sq_hasLift s
  let l : mk₁ f ⟶ P := homMk₁ l₀ s.lift (by
    change f ≫ s.lift = l₀ ≫ P.map (zeroTo 1)
    exact s.fac_left)
  refine ⟨⟨l, initialIsInitial.hom_ext _ _, ?_⟩⟩
  apply hom_ext₁
  · exact h₀
  · exact s.fac_right

/-- Even a single free trivial cofibration can lose fibrancy at another
vertex of a projectively cofibrant diagram. The actual free pushout over a
constant fibrant diagram is pointwise cofibrant and weakly equivalent to
that diagram. -/
theorem freeTrivialCofibrationAttachment_loses_fibrancy :
    ∃ (S B : Dᵒᵖ) (f : S ⟶ B) (q : B ⟶ S)
      (G H : Fin 2 ⥤ Dᵒᵖ) (a : (Functor.const (Fin 2)).obj S ⟶ G)
      (i : G ⟶ H) (d : (Functor.const (Fin 2)).obj B ⟶ H)
      (η : G ⟶ (Functor.const (Fin 2)).obj S)
      (p : H ⟶ (Functor.const (Fin 2)).obj S),
      Nonempty ((Functor.const (Fin 2) : Dᵒᵖ ⥤ _) ⊣ (evaluation (Fin 2) Dᵒᵖ).obj 0) ∧
      IsFibrant S ∧ IsFibrant B ∧ trivialCofibrations Dᵒᵖ f ∧ trivialFibrations Dᵒᵖ q ∧
      IsIso (a.app 0) ∧ HigherToposTheory.projectiveCofibrations (Fin 2) Dᵒᵖ (initial.to G) ∧
      (∀ j, IsCofibrant (G.obj j) ∧ IsFibrant (G.obj j)) ∧
      IsPushout a ((Functor.const (Fin 2)).map f) i d ∧
      i ≫ p = η ∧ d ≫ p = (Functor.const (Fin 2)).map q ∧
      (∀ j, IsCofibrant (H.obj j) ∧ WeakEquivalence (p.app j)) ∧
      ¬ IsFibrant (H.obj 1) ∧ ¬ Fibration (p.app 1) := by
  obtain ⟨_, B, ι, hS, hB, hf, hq, _, hpo, hu, hv, hC, hp, hn, hnq⟩ :=
    directSpan_colimit_loses_fibrancy
  let S := op (⊤_ D)
  let f := (terminal.from B).op
  let q := ι.op
  let u := (prod.fst : B ⨯ B ⟶ B).op
  let v := (prod.snd : B ⨯ B ⟶ B).op
  let r := (prod.lift ι ι).op
  let G := mk₁ f
  let H := mk₁ v
  let a : (Functor.const (Fin 2)).obj S ⟶ G := homMk₁ (𝟙 S) f (by
    change 𝟙 S ≫ f = 𝟙 S ≫ f
    rfl)
  let d : (Functor.const (Fin 2)).obj (op B) ⟶ H := homMk₁ (𝟙 _) v (by
    change 𝟙 (op B) ≫ v = 𝟙 (op B) ≫ v
    rfl)
  let i : G ⟶ H := homMk₁ f u hpo.w
  have hqf : f ≫ q = 𝟙 S := terminalIsTerminal.op.hom_ext _ _
  let η : G ⟶ (Functor.const (Fin 2)).obj S := homMk₁ (𝟙 S) q (by
    change f ≫ q = 𝟙 S ≫ 𝟙 S
    rw [Category.id_comp, hqf])
  let p : H ⟶ (Functor.const (Fin 2)).obj S := homMk₁ q r (by
    change v ≫ r = q ≫ 𝟙 S
    rw [Category.comp_id]
    exact hv)
  refine ⟨S, op B, f, q, G, H, a, i, d, η, p, ⟨freeAtZero⟩, hS.2, hB.2, hf, hq, ?_,
    projective_initial_mk₁ terminalIsTerminal.op f ((mem_trivialCofibrations_iff _).1 hf).1,
    ?_, ?_, ?_, ?_, ?_, hn, hnq⟩
  · change IsIso (𝟙 S)
    infer_instance
  · intro j
    fin_cases j
    · exact hS
    · exact hB
  · apply IsPushout.of_forall_isPushout_app
    intro j
    fin_cases j
    · exact IsPushout.of_id_fst (f := f)
    · exact hpo
  · exact hom_ext₁ hqf hu
  · exact hom_ext₁ (Category.id_comp _) hv
  · intro j
    fin_cases j
    · exact ⟨hB.1, ((mem_trivialFibrations_iff _).1 hq).2⟩
    · exact ⟨hC, hp⟩

/-- The actual mapping path over the nonfibrant endpoint of the free-cell
example still has a nonfibrant value there. Even its endpoint map to the
fibrant target fails the fibration test. -/
theorem mappingPath_after_freeAttachment_loses_fibrancy :
    ∃ (S : Dᵒᵖ) (H : Fin 2 ⥤ Dᵒᵖ) (p : H ⟶ (Functor.const (Fin 2)).obj S)
      (T : EnrichedTensors SSet.{0} Dᵒᵖ) (R : EnrichedCotensors SSet.{0} Dᵒᵖ)
      (hT : T.IsModelCompatible) (hY : ∀ j, IsFibrant (((Functor.const (Fin 2)).obj S).obj j)),
      let P := StrictDiagramMappingPath.mappingPathFactorization T R hT p hY
      (∀ j, IsCofibrant (H.obj j) ∧ WeakEquivalence (p.app j)) ∧
        (∀ j, trivialFibrations Dᵒᵖ ((P.endpoints ≫ prod.fst).app j)) ∧
        ¬ IsFibrant (P.middle.obj 1) ∧ ¬ Fibration ((P.endpoints ≫ prod.snd).app 1) := by
  let := kanQuillen_isMonoidalModelCategory.{0}
  have hA := directSpan_colimit_loses_fibrancy.1
  have hM := isEnrichedModelCategory_iff_isSimplicialModelCategory.2 hA
  obtain ⟨⟨R⟩, T, hT⟩ := isEnrichedModelCategory_iff_exists.1 hM
  obtain ⟨S, B, f, q, G, H, a, i, d, η, p, _, hS, _, _, _, _, _, _, _, _, _, hH, hnf, _⟩ :=
    freeTrivialCofibrationAttachment_loses_fibrancy
  let hY (j : Fin 2) : IsFibrant (((Functor.const (Fin 2)).obj S).obj j) := hS
  let P := StrictDiagramMappingPath.mappingPathFactorization T R hT p hY
  exact ⟨S, H, p, T, R, hT, hY, hH, P.first_trivialFibration,
    mt (P.isFibrant_middle_iff 1).1 hnf, mt (P.last_fibration_iff 1 (hY 1)).1 hnf⟩

end FreeAttachment

section Coinduction

local instance : IsMonoidalModelCategory SSet.{0} := kanQuillen_isMonoidalModelCategory

open HigherToposTheory.StrictificationCoinducedCover

private abbrev BG := SingleObj (Multiplicative (ZMod 2))
private abbrev o : BG := SingleObj.star _
private abbrev swap : o ⟶ o := Multiplicative.ofAdd 1

private theorem swap_sq : swap ≫ swap = 𝟙 o := by
  change (1 : ZMod 2) + 1 = 0
  decide

private theorem swap_ne : swap ≠ 𝟙 o := one_ne_zero (α := ZMod 2)

private theorem arrow_cases (g : o ⟶ o) : g = 𝟙 o ∨ g = swap :=
  (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (Multiplicative.toAdd g)

private def collapse : regular ⟶ regular := terminal.from regular ≫ terminalSection

private theorem collapse_idem : collapse ≫ collapse = collapse := by
  have h : terminalSection ≫ terminal.from regular = 𝟙 (⊤_ D) := terminal.hom_ext _ _
  unfold collapse
  rw [Category.assoc, ← Category.assoc terminalSection, h, Category.id_comp]

private def atVertex {X : D} (m : regular ⟶ X) : Vertices X :=
  (m.app j).app _ (regularVertex (𝟙 j))

private theorem collapse_vertex : atVertex collapse = regularVertex e := by
  change (Sigma.ι (fun _ : j ⟶ j ↦ point) e).app _ _ = _
  apply congrArg ((Sigma.ι (fun _ : j ⟶ j ↦ point) e).app (op ⦋0⦌))
  apply SSet.stdSimplex.obj₀Equiv.injective
  apply Fin.ext
  omega

private theorem atVertex_action {X : D} (m : regular ⟶ X) :
    action X (atVertex m) = atVertex (collapse ≫ m) := by
  rw [atVertex, ← commutes, regularVertex_moves]
  change _ = (m.app j).app _ (atVertex collapse)
  rw [collapse_vertex]

private theorem atVertex_postcomp {X Y : D} (m : regular ⟶ X) (p : X ⟶ Y) :
    atVertex (m ≫ p) = (p.app j).app _ (atVertex m) := rfl

private theorem vertex_injective_of_cofibration {X Y : D} {f : X ⟶ Y} (hf : Cofibration f) :
    Function.Injective ((f.app j).app (op ⦋0⦌)) := by
  have hp : projectiveCofibrations Index SSet.{0} f := by
    rw [← projectiveKanQuillenModelCategory_cofibrations]
    exact (cofibration_iff _).1 hf
  let : Mono (f.app j) := (SSet.modelCategoryQuillen.cofibration_iff _).1
    ((injectiveCofibrations_iff f).1 (projectiveCofibrations_le_injectiveCofibrations f hp) j)
  exact (mono_iff_injective _).1 inferInstance

/-- Relative coinduction over a pointed value in the projective simplicial
model on the walking idempotent can lose cofibrancy. There is a choice of
pointwise trivial factorization whose coinduction satisfies the involution
equation and has a nontrivial involution on vertices. -/
theorem relativeInvolution_can_lose_cofibrancy {X Y : BG ⥤ D} (η : X ⟶ Y)
    (hX : IsCofibrant (X.obj o)) (hY : IsFibrant (Y.obj o))
    (hη : WeakEquivalence (η.app o)) (y : ⊤_ D ⟶ Y.obj o) :
    ∃ (B : D) (a : X.obj o ⟶ B) (b : B ⟶ Y.obj o) (fac : a ≫ b = η.app o),
      let Q := relative Y o b
      (IsCofibrant B ∧ IsFibrant B) ∧ trivialCofibrations D a ∧ trivialFibrations D b ∧
      (∀ k, trivialFibrations D ((toTarget Y o b).app k)) ∧
      Q.map swap ≫ Q.map swap = 𝟙 _ ∧ Q.map swap ≠ 𝟙 _ ∧
      ¬ IsCofibrant (Q.obj o) ∧ ¬ Cofibration ((lift η o a fac).app o) := by
  let y₀ := terminal.from regular ≫ y
  let y₁ := y₀ ≫ Y.map swap
  let d := factorizationData (cofibrations D) (trivialFibrations D)
    (coprod.desc (coprod.desc (η.app o) y₀) y₁)
  let a := (coprod.inl ≫ coprod.inl) ≫ d.i
  let k₀ : regular ⟶ d.Z := (coprod.inr ≫ coprod.inl) ≫ d.i
  let k₁ : regular ⟶ d.Z := coprod.inr ≫ d.i
  let _ : IsCofibrant (X.obj o) := hX
  let _ : IsCofibrant regular := cofibrant_regular
  let _ : Cofibration d.i := (cofibration_iff _).2 d.hi
  have ha : Cofibration a := inferInstanceAs (Cofibration ((coprod.inl ≫ coprod.inl) ≫ d.i))
  have hk₀ : Cofibration k₀ := inferInstanceAs (Cofibration ((coprod.inr ≫ coprod.inl) ≫ d.i))
  let _ : IsCofibrant (X.obj o ⨿ regular) :=
    isCofibrant_of_cofibration (coprod.inl : X.obj o ⟶ X.obj o ⨿ regular)
  have hk₁ : Cofibration k₁ := inferInstanceAs (Cofibration (coprod.inr ≫ d.i))
  have fa : a ≫ d.p = η.app o := by simp [a, Category.assoc, d.fac]
  have f₀ : k₀ ≫ d.p = y₀ := by simp [k₀, Category.assoc, d.fac]
  have f₁ : k₁ ≫ d.p = y₁ := by simp [k₁, Category.assoc, d.fac]
  let _ := ((mem_trivialFibrations_iff _).1 d.hp).1
  let _ := ((mem_trivialFibrations_iff _).1 d.hp).2
  let _ := hη
  let _ := ha
  let _ := hY
  have hB := isCofibrant_of_cofibration a
  have ha' : WeakEquivalence a := weakEquivalence_of_postcomp_of_fac fa
  let Q := relative Y o d.p
  let p := toTarget Y o d.p
  let c₀ := coordinate Y o d.p (𝟙 o)
  let c₁ := coordinate Y o d.p swap
  have base_fixed : collapse ≫ y₀ = y₀ := by simp [y₀]
  have choose {s t : regular ⟶ d.Z} (hs : s ≫ d.p = y₀) (ht : t ≫ d.p = y₁) :
      ∃ u : regular ⟶ Q.obj o, u ≫ p.app o = y₀ ∧ u ≫ c₀ = s ∧ u ≫ c₁ = t := by
    classical
    let coord (g : o ⟶ o) := if g = 𝟙 o then s else t
    have hcoord (g : o ⟶ o) : coord g ≫ d.p = y₀ ≫ Y.map g := by
      rcases arrow_cases g with hg | hg
      · subst g
        simpa [coord] using hs
      · subst g
        simpa [coord, swap_ne] using ht
    refine ⟨pointwiseLift Y o d.p y₀ coord hcoord, pointwiseLift_toTarget _ _ _ _ _ _, ?_, ?_⟩
    · simpa [c₀, coord] using pointwiseLift_coordinate Y o d.p y₀ coord hcoord (𝟙 o)
    · simpa [c₁, coord, swap_ne] using pointwiseLift_coordinate Y o d.p y₀ coord hcoord swap
  obtain ⟨u, pu, cu₀, cu₁⟩ := choose f₀ f₁
  obtain ⟨v, pv, cv₀, cv₁⟩ := choose (by rw [Category.assoc, f₀, base_fixed]) f₁
  obtain ⟨w, pw, cw₀, cw₁⟩ := choose f₀ (by rw [Category.assoc, f₁, ← Category.assoc, base_fixed])
  have eqAfterCollapse {s t : regular ⟶ Q.obj o}
      (hp : s ≫ p.app o = t ≫ p.app o)
      (h₀ : collapse ≫ s ≫ c₀ = collapse ≫ t ≫ c₀)
      (h₁ : collapse ≫ s ≫ c₁ = collapse ≫ t ≫ c₁) :
      collapse ≫ s = collapse ≫ t := by
    apply StrictificationCoinducedCover.hom_ext Y o d.p
    · rw [Category.assoc, Category.assoc, hp]
    · intro g
      rcases arrow_cases g with hg | hg
      · subst g
        simpa only [Category.assoc] using h₀
      · subst g
        simpa only [Category.assoc] using h₁
  have collapse_twice (k : regular ⟶ d.Z) : collapse ≫ collapse ≫ k = collapse ≫ k :=
    (Category.assoc _ _ _).symm.trans (congrArg (fun f ↦ f ≫ k) collapse_idem)
  have huv : collapse ≫ u = collapse ≫ v := by
    apply eqAfterCollapse (pu.trans pv.symm)
    · rw [cu₀, cv₀]
      exact (collapse_twice k₀).symm
    · rw [cu₁, cv₁]
  have huv' : action (Q.obj o) (atVertex u) = action (Q.obj o) (atVertex v) := by
    rw [atVertex_action, atVertex_action, huv]
  have hvw : collapse ≫ v = collapse ≫ w := by
    apply eqAfterCollapse (pv.trans pw.symm)
    · rw [cv₀, cw₀]
      exact collapse_twice k₀
    · rw [cv₁, cw₁]
      exact (collapse_twice k₁).symm
  have hvw' : action (Q.obj o) (atVertex v) = action (Q.obj o) (atVertex w) := by
    rw [atVertex_action, atVertex_action, hvw]
  have distinct {k : regular ⟶ d.Z} (hk : Cofibration k) :
      atVertex k ≠ atVertex (collapse ≫ k) := by
    intro he
    rw [atVertex_postcomp, collapse_vertex] at he
    exact regularVertex_ne (vertex_injective_of_cofibration hk he)
  have hdiff {s t : regular ⟶ Q.obj o} {c : Q.obj o ⟶ d.Z} {k : regular ⟶ d.Z}
      (hk : Cofibration k) (hs : s ≫ c = k) (ht : t ≫ c = collapse ≫ k) :
      atVertex s ≠ atVertex t := by
    intro he
    apply distinct hk
    calc
      atVertex k = atVertex (s ≫ c) := congrArg atVertex hs.symm
      _ = atVertex (t ≫ c) := by rw [atVertex_postcomp, atVertex_postcomp, he]
      _ = atVertex (collapse ≫ k) := congrArg atVertex ht
  have hnc : ¬ IsCofibrant (Q.obj o) := by
    intro h
    rcases cofibrant_three_vertices h _ _ _ huv' hvw' with h' | h' | h'
    · exact hdiff hk₀ cu₀ cv₀ h'
    · exact hdiff hk₁ cu₁ cw₁ h'
    · exact hdiff hk₀ cw₀ cv₀ h'.symm
  refine ⟨d.Z, a, d.p, fa, ⟨hB, isFibrant_of_fibration d.p⟩,
    ⟨(cofibration_iff _).1 ha, (weakEquivalence_iff _).1 ha'⟩, d.hp,
    toTarget_trivialFibration Y o d.p d.hp, ?_, ?_, hnc, ?_⟩
  · rw [← Q.map_comp, swap_sq, Q.map_id]
  · intro h
    have hc : c₀ = c₁ := by
      have e := map_coordinate Y o d.p swap (𝟙 o)
      simpa only [Q, h, Category.id_comp, Category.comp_id, c₀, c₁] using e
    have hu' : k₀ = k₁ := by rw [← cu₀, ← cu₁, hc]
    have hv' : collapse ≫ k₀ = k₁ := by rw [← cv₀, ← cv₁, hc]
    exact distinct hk₀ (congrArg atVertex (hu'.trans hv'.symm))
  · intro h
    let := h
    exact hnc (isCofibrant_of_cofibration ((lift η o a fa).app o))

open HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.OrdinaryCofibrantStrictification
open HigherToposTheory.OrdinaryWeightedCofibrantCover

private abbrev terminalSeed : BG ⥤ D := (Functor.const BG).obj (⊤_ D)

private abbrev terminalCoherent :=
  (restriction D (coherentRealizationOrdinaryAugmentation BG)).obj
    (EnrichedFunctorCategory.of (DiscreteIndex.enrich terminalSeed))

private theorem terminalCoherent_cofibrant (x : coherentRealization.obj (nerve BG)) :
    IsCofibrant (terminalCoherent.toEnrichedFunctor.obj x) := cofibrant_terminal

private abbrev hModel := projectivePresheaf_isSimplicialModelCategory Index

private theorem enrichedCondition : IsEnrichedModelCategory SSet.{0} D :=
  isEnrichedModelCategory_iff_isSimplicialModelCategory.2 hModel

private def cotensor : EnrichedCotensors SSet.{0} D := enrichedCondition.cotensored.some
private def tensor : EnrichedTensors SSet.{0} D := enrichedCondition.tensored.some

private theorem tensorCompatible : tensor.IsModelCompatible :=
  (tensor.isLeftQuillenBifunctor_iff cotensor).1 (enrichedCondition.tensor tensor)

private def weighted := strictification tensor cotensor tensorCompatible
  terminalCoherent terminalCoherent_cofibrant

private def chosen := weakFibrantDiagramReplacement hModel weighted.strict

/-- The relative coinduction obstruction occurs over the actual chosen
fibrant target of the weighted strictification of the terminal diagram.
The two-element action still satisfies the strict involution equation and
moves vertices of the coinduced value. -/
theorem actualWeightedInvolution_relativeCoinduction_can_lose_cofibrancy :
    ∃ (B : D) (a : weighted.strict.obj o ⟶ B) (b : B ⟶ chosen.target.obj o)
      (fac : a ≫ b = chosen.η.app o),
      let Q := relative chosen.target o b
      (IsCofibrant B ∧ IsFibrant B) ∧ trivialCofibrations D a ∧ trivialFibrations D b ∧
      (∀ k, trivialFibrations D ((toTarget chosen.target o b).app k)) ∧
      Q.map swap ≫ Q.map swap = 𝟙 _ ∧ Q.map swap ≠ 𝟙 _ ∧
      ¬ IsCofibrant (Q.obj o) ∧ ¬ Cofibration ((lift chosen.η o a fac).app o) := by
  obtain ⟨q, hq⟩ := strictification_exists_weakCover terminalSeed (𝟙 terminalCoherent)
    tensor cotensor tensorCompatible terminalCoherent_cofibrant
    (fun x ↦ by rw [component_id]; infer_instance)
  change weighted.strict ⟶ terminalSeed at q
  have hq' : weakEquivalences D (terminal.from (weighted.strict.obj o)) := by
    rw [terminal.hom_ext (terminal.from (weighted.strict.obj o)) (q.app o)]
    exact (weakEquivalence_iff _).1 (hq o)
  have hy : trivialFibrations D (terminal.from (chosen.target.obj o)) := by
    let := chosen.fibrant o
    refine ⟨mem_fibrations _, (weakEquivalences D).of_precomp (chosen.η.app o) _
      ((weakEquivalence_iff _).1 (chosen.weakEquivalence o)) ?_⟩
    rwa [terminal.hom_ext (chosen.η.app o ≫ terminal.from (chosen.target.obj o))
      (terminal.from (weighted.strict.obj o))]
  let := hasLiftingProperty_of_wfs _ _ ((cofibration_iff _).1 cofibrant_terminal) hy
  let sq : CommSq (initial.to _) (initial.to (⊤_ D)) (terminal.from (chosen.target.obj o))
      (𝟙 (⊤_ D)) := ⟨initial.hom_ext _ _⟩
  exact relativeInvolution_can_lose_cofibrancy chosen.η (weighted.cofibrant o) (chosen.fibrant o)
    (chosen.weakEquivalence o) sq.lift

private theorem epi_of_projectiveTrivialFibration {B C : D} (p : B ⟶ C)
    (hp : trivialFibrations D p) : Epi p := by
  have hf : projectiveFibrations Index SSet.{0} p := by
    rw [← projectiveKanQuillenModelCategory_fibrations]
    exact hp.1
  have hw : diagramWeakEquivalences Index SSet.{0} p := by
    rw [← projectiveKanQuillenModelCategory_weakEquivalences]
    exact hp.2
  let : ∀ k : Index, Epi (p.app k) := fun k ↦ by
    let : ∀ d : SimplexCategoryᵒᵖ, Epi ((p.app k).app d) := fun d ↦ by
      apply (epi_iff_surjective _).2
      intro v
      let i := initial.to (stdSimplex.obj d.unop)
      have hi : cofibrations SSet.{0} i := (cofibration_iff _).1
        ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance)
      let _ := hasLiftingProperty_of_wfs i (p.app k) hi (show trivialFibrations SSet.{0} (p.app k)
        from ⟨hf k, hw k⟩)
      let sq : CommSq (initial.to _) i (p.app k) (SSet.yonedaEquiv.symm v) :=
        ⟨initial.hom_ext _ _⟩
      have he := congrArg SSet.yonedaEquiv sq.fac_right
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv.apply_symm_apply] at he
      exact ⟨SSet.yonedaEquiv sq.lift, he⟩
    exact NatTrans.epi_of_epi_app (p.app k)
  exact NatTrans.epi_of_epi_app p

/-- Over the same actual weighted target, product-index factorization repairs
the noncofibrant coinduced cover. The repair is bifibrant, retains a moving
strict involution, and supplies a compatible compression for its composite
comparison to the original chosen target. -/
theorem actualWeightedInvolution_has_projectiveBifibrantRepair :
    ∃ (B : D) (a : weighted.strict.obj o ⟶ B) (b : B ⟶ chosen.target.obj o)
      (h : a ≫ b = chosen.η.app o),
      let Q := relative chosen.target o b
      let p := toTarget chosen.target o b
      ¬ IsCofibrant (Q.obj o) ∧
      ∃ (K : BG ⥤ D) (i : weighted.strict ⟶ K) (r : K ⟶ Q),
        i ≫ r = lift chosen.η o a h ∧ i ≫ (r ≫ p) = chosen.η ∧
        (∀ k, (IsCofibrant (K.obj k) ∧ IsFibrant (K.obj k)) ∧
          trivialCofibrations D (i.app k) ∧ trivialFibrations D (r.app k) ∧
          trivialFibrations D ((r ≫ p).app k)) ∧
        K.map swap ≫ K.map swap = 𝟙 _ ∧ K.map swap ≠ 𝟙 _ ∧
        ∃ S : Compression (i ≫ (r ≫ p)) (a := i.app o) (b := (r ≫ p).app o) rfl,
          ∀ g : o ⟶ o, compressedMap S.sectionMap g = K.map g := by
  obtain ⟨B, a, b, h, _, _, _, hp, _, hmove, hnc, _⟩ :=
    actualWeightedInvolution_relativeCoinduction_can_lose_cofibrancy
  let Q := relative chosen.target o b
  let p := toTarget chosen.target o b
  let l := lift chosen.η o a h
  have hQ (k : BG) : IsFibrant (Q.obj k) := by
    let _ := chosen.fibrant k
    let _ := ((mem_trivialFibrations_iff _).1 (hp k)).1
    exact isFibrant_of_fibration (p.app k)
  have hl (k : BG) : WeakEquivalence (l.app k) := by
    apply (weakEquivalence_iff _).2
    apply (weakEquivalences D).of_postcomp _ _ (hp k).2
    rw [← NatTrans.comp_app, lift_toTarget]
    exact (weakEquivalence_iff _).1 (chosen.weakEquivalence k)
  obtain ⟨K, i, r, fac, hK⟩ :=
    exists_bifibrantCover_of_projectiveKanQuillen l weighted.cofibrant hQ hl
  have fac' : i ≫ (r ≫ p) = chosen.η := by
    rw [← Category.assoc, fac, lift_toTarget]
  refine ⟨B, a, b, h, hnc, K, i, r, fac, fac', fun k ↦ ?_, ?_, ?_,
    ⟨compressionOfFactorization i (r ≫ p), compressionOfFactorization_map i (r ≫ p)⟩⟩
  · obtain ⟨hk, hi, hr⟩ := hK k
    exact ⟨hk, hi, hr, (trivialFibrations D).comp_mem _ _ hr (hp k)⟩
  · rw [← K.map_comp, swap_sq, K.map_id]
  · let _ := epi_of_projectiveTrivialFibration (r.app o) (hK o).2.2
    intro e
    apply hmove
    apply (cancel_epi (r.app o)).1
    rw [← r.naturality, e, Category.id_comp, Category.comp_id]

end Coinduction

end

end HigherToposTheory.Examples.StrictificationLimitObstruction
