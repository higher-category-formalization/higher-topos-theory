module

import HigherToposTheory.Chapter1.WalkingArrowProductNoncofibrancy
import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import all HigherToposTheory.Chapter1.SimplicialHomotopyColimitRealization
import all HigherToposTheory.Chapter1.ProperDiagramModelCategories
import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerProjectiveSimplicial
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

open HigherToposTheory.SimplicialHomotopyColimitRealization

attribute [local instance] kanQuillen_isMonoidalModelCategory

private theorem modelCompatible_op (hD : IsSimplicialModelCategory.{0} D) :
    IsSimplicialModelCategory.{0} Dᵒᵖ := by
  obtain ⟨⟨T⟩, ⟨R⟩, h⟩ := isEnrichedModelCategory_iff_pullbackComparison.1
    (isEnrichedModelCategory_iff_isSimplicialModelCategory.2 hD)
  apply isEnrichedModelCategory_iff_isSimplicialModelCategory.1
  apply isEnrichedModelCategory_iff_pullbackComparison.2
  refine ⟨⟨oppositeEnrichedTensors R⟩, ⟨oppositeEnrichedCotensors T⟩, ?_⟩
  intro X Y U V i p P hi hp
  let Q := Functor.PullbackObjObj.ofHasPullback (eHomFunctor SSet.{0} Dᵒᵖ) i p
  let Q' := Functor.PullbackObjObj.ofHasPullback (eHomFunctor SSet.{0} D) p.unop i.unop
  let e₀ := P.isPullback.isoPullback
  have he₀ : P.π ≫ e₀.hom = Q.π := by
    apply pullback.hom_ext
    · simp [e₀, Q]
    · simp [e₀, Q]
  let e₁ : Arrow.mk P.π ≅ Arrow.mk Q.π :=
    Arrow.isoMk (Iso.refl _) e₀ (by simpa using he₀.symm)
  let e := e₁ ≪≫ mappingComparison_op_arrowIso i p
  obtain ⟨hf, hw⟩ := h p.unop i.unop Q' ((cofibration_unop_iff _).2 hp) ((fibration_unop_iff _).2 hi)
  exact ⟨(fibration_iff _).2 (((fibrations _).arrow_mk_iso_iff e).2 ((fibration_iff _).1 hf)),
    fun ht ↦ ((trivialFibrations _).arrow_mk_iso_iff e).2 (hw
      (ht.symm.imp (weakEquivalences_unop_iff _).2 (weakEquivalences_unop_iff _).2))⟩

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
  refine ⟨modelCompatible_op hD, B, ι, ⟨cofibrant_op ht', fibrant_op_iff.2 ht⟩,
    ⟨cofibrant_op htf, fibrant_op_iff.2 hB⟩,
    (mem_trivialCofibrations_iff _).2 ⟨(cofibration_op_iff _).2 htf, (weakEquivalences_op_iff _).2 htfw⟩,
    (mem_trivialFibrations_iff _).2 ⟨(fibration_op_iff _).2 htc, (weakEquivalences_op_iff _).2 htcw⟩,
    hm, (IsPullback.of_hasBinaryProduct' B B).flip.op, ?_, ?_, cofibrant_op hp,
    (weakEquivalences_op_iff _).2 hw,
    mt fibrant_op_iff.1 hc, mt (fibration_op_iff _).1 hi⟩
  · simpa only [op_comp] using congrArg Quiver.Hom.op (prod.lift_fst ι ι)
  · simpa only [op_comp] using congrArg Quiver.Hom.op (prod.lift_snd ι ι)

end

end HigherToposTheory.Examples.StrictificationLimitObstruction
