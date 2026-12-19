module

public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition
public import Mathlib.CategoryTheory.MorphismProperty.Retract
import Mathlib.Order.Prod.Lex.Basic

/-!
# Weak saturation in the sense of HTT

[HTT, Definition A.1.2.2, April 9, 2017, pp. 789–790](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=807).
The source permits a noninvertible map from the earlier colimit to a limit stage.
The comparison uses the lexicographic refinement recorded in
[Hub issue #1841](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/1841):
a stage is first replaced by the colimit of the strict prefix, then by the actual object.
The original objects are cofinal in the earlier stages of each limit of the refinement.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty

universe w v u

namespace HigherToposTheory

variable {C : Type u} [Category.{v} C]

/-- The restriction of a diagram to the stages strictly before `j`. -/
abbrev earlierStages {J : Type w} [PartialOrder J] (F : J ⥤ C) (j : J) : Set.Iio j ⥤ C :=
  (Set.principalSegIio j).monotone.functor ⋙ F

/-- Closure under the transfinite compositions in HTT Definition A.1.2.2 (2).
All the specified comparison maps and the final colimit are taken in the
category under the fixed starting object. -/
def IsStableUnderSourceTransfiniteComposition (W : MorphismProperty C) : Prop :=
  ∀ (J : Type w) [LinearOrder J] [WellFoundedLT J] {X : C} (F : J ⥤ Under X)
    (s : ∀ j, Cocone (earlierStages F j)) (hs : ∀ j, IsColimit (s j))
    (t : Cocone F) (_ht : IsColimit t),
    (∀ j, W ((hs j).desc ((Set.principalSegIio j).cocone F)).right) → W t.pt.hom

/-- A weakly saturated class as defined in HTT A.1.2.2. -/
def IsSourceWeaklySaturated (W : MorphismProperty C) : Prop :=
  W.IsStableUnderCobaseChange ∧ IsStableUnderSourceTransfiniteComposition.{w} W ∧
    W.IsStableUnderRetracts

private def emptyCocone {J : Type*} [Category* J] [IsEmpty J] (F : J ⥤ C) (Y : C) :
    Cocone F where
  pt := Y
  ι.app j := isEmptyElim j
  ι.naturality {j} := isEmptyElim j

private def isColimitEmpty {J : Type*} [Category* J] [IsEmpty J]
    {F : J ⥤ C} {c : Cocone F} (h : IsInitial c.pt) : IsColimit c where
  desc s := h.to s.pt
  fac _ j := isEmptyElim j
  uniq _ _ _ := h.hom_ext _ _

private theorem sourceComposition_iso {W : MorphismProperty C}
    (h : IsStableUnderSourceTransfiniteComposition.{w} W)
    {X Y : C} (e : X ≅ Y) : W e.hom := by
  classical
  let F : ULift.{w} (Fin 0) ⥤ Under X := (Functor.const _).obj (Under.mk (𝟙 X))
  exact h _ F (fun j ↦ isEmptyElim j) (fun j ↦ isEmptyElim j)
    (emptyCocone F (Under.mk e.hom))
    (isColimitEmpty (Under.mkIdInitial.ofIso (Under.isoMk e (Category.id_comp _))))
    (fun j ↦ isEmptyElim j)

private def diagramUnder {J : Type*} [Preorder J] [OrderBot J]
    (F : J ⥤ C) {X : C} (f : X ⟶ F.obj ⊥) : J ⥤ Under X where
  obj j := Under.mk (f ≫ F.map (homOfLE bot_le : ⊥ ⟶ j))
  map {i j} g := Under.homMk (F.map g) (by
    change (f ≫ F.map (homOfLE bot_le : ⊥ ⟶ i)) ≫ F.map g =
      f ≫ F.map (homOfLE bot_le : ⊥ ⟶ j)
    rw [Category.assoc, ← F.map_comp]
    rfl)
  map_id _ := Under.UnderMorphism.ext (F.map_id _)
  map_comp g g' := Under.UnderMorphism.ext (F.map_comp g g')

private def coconeUnder {J : Type*} [Preorder J] [OrderBot J]
    {F : J ⥤ C} {X : C} (f : X ⟶ F.obj ⊥) (c : Cocone F) :
    Cocone (diagramUnder F f) where
  pt := Under.mk (f ≫ c.ι.app ⊥)
  ι.app j := Under.homMk (c.ι.app j) (by
    change (f ≫ F.map (homOfLE bot_le : ⊥ ⟶ j)) ≫ c.ι.app j = f ≫ c.ι.app ⊥
    rw [Category.assoc, c.w])
  ι.naturality _ _ g := Under.UnderMorphism.ext (c.ι.naturality g)

private def underlyingIsColimit {J : Type*} [Category* J] [Nonempty J]
    {X : C} {F : J ⥤ Under X} {c : Cocone F}
    (hc : IsColimit ((Under.forget X).mapCocone c)) : IsColimit c where
  desc s := Under.homMk (hc.desc ((Under.forget X).mapCocone s)) (by
    let j := Classical.arbitrary J
    have h : (F.obj j).hom ≫ (c.ι.app j).right = c.pt.hom := Under.w (c.ι.app j)
    rw [← h, Category.assoc]
    exact congrArg ((F.obj j).hom ≫ ·) (hc.fac ((Under.forget X).mapCocone s) j)
      |>.trans (Under.w (s.ι.app j)))
  fac s j := Under.UnderMorphism.ext (hc.fac ((Under.forget X).mapCocone s) j)
  uniq s m hm := Under.UnderMorphism.ext
    (hc.uniq ((Under.forget X).mapCocone s) m.right
      (fun j ↦ congrArg Under.Hom.right (hm j)))

private theorem sourceComposition_to_continuous {W : MorphismProperty C}
    (h : IsStableUnderSourceTransfiniteComposition.{w} W) :
    W.IsStableUnderTransfiniteComposition.{w} := by
  classical
  refine ⟨fun J _ _ _ _ ↦ ⟨fun X Y f ⟨hf⟩ ↦ ?_⟩⟩
  let F := diagramUnder hf.F hf.isoBot.inv
  let t := coconeUnder hf.isoBot.inv (Cocone.mk Y hf.incl)
  have ht : IsColimit t := underlyingIsColimit hf.isColimit
  suffices ∃ (s : ∀ j, Cocone (earlierStages F j)) (hs : ∀ j, IsColimit (s j)),
      ∀ j, W ((hs j).desc ((Set.principalSegIio j).cocone F)).right by
    obtain ⟨s, hs, hsW⟩ := this
    simpa only [t, coconeUnder, Under.mk_hom, hf.fac] using h J F s hs t ht hsW
  have pointwise (j : J) : ∃ (s : Cocone (earlierStages F j)) (hs : IsColimit s),
      W (hs.desc ((Set.principalSegIio j).cocone F)).right := by
    by_cases hj : Order.IsSuccLimit j
    · let s := (Set.principalSegIio j).cocone F
      let _ : Nonempty (Set.Iio j) := by
        obtain ⟨i, hi⟩ := not_isMin_iff.mp hj.not_isMin
        exact ⟨⟨i, hi⟩⟩
      let hs : IsColimit s := underlyingIsColimit (hf.F.isColimitOfIsWellOrderContinuous j hj)
      refine ⟨s, hs, ?_⟩
      have he : hs.desc s = 𝟙 s.pt := hs.hom_ext (fun k ↦ by simp)
      exact he ▸ sourceComposition_iso h (Iso.refl _)
    · rcases Order.not_isSuccLimit_iff.mp hj with hm | hs
      · have e : j = ⊥ := isMin_iff_eq_bot.mp hm
        subst j
        let _ : IsEmpty (Set.Iio (⊥ : J)) := ⟨fun k ↦ not_lt_of_ge bot_le k.2⟩
        let s := emptyCocone (earlierStages F ⊥) (Under.mk (𝟙 X))
        let hc : IsColimit s := isColimitEmpty Under.mkIdInitial
        refine ⟨s, hc, ?_⟩
        have he : (hc.desc ((Set.principalSegIio (⊥ : J)).cocone F)).right =
            hf.isoBot.inv := by
          have e := Under.w (hc.desc ((Set.principalSegIio (⊥ : J)).cocone F))
          simpa [s, emptyCocone, F, diagramUnder] using e
        rw [he]
        exact sourceComposition_iso h hf.isoBot.symm
      · obtain ⟨i, hi, rfl⟩ := Order.not_isSuccPrelimit_iff_succ_eq.mp hs
        let b : Set.Iio (Order.succ i) := ⟨i, Order.lt_succ_of_not_isMax hi⟩
        let hb : IsTerminal b := IsTerminal.ofUniqueHom
          (fun k ↦ homOfLE (Order.le_of_lt_succ (a := k.val) (b := i) k.2)) (fun _ _ ↦ Subsingleton.elim _ _)
        let s := coconeOfDiagramTerminal hb (earlierStages F (Order.succ i))
        let hc := colimitOfDiagramTerminal hb (earlierStages F (Order.succ i))
        refine ⟨s, hc, ?_⟩
        have e := congrArg Under.Hom.right
          (hc.fac ((Set.principalSegIio (Order.succ i)).cocone F) b)
        have e' : (hc.desc ((Set.principalSegIio (Order.succ i)).cocone F)).right =
            hf.F.map (homOfLE (Order.le_succ i)) := by
          simpa [s, hc, b, hb, coconeOfDiagramTerminal, F, diagramUnder] using e
        exact e' ▸ hf.map_mem i hi
  choose s hs hW using pointwise
  exact ⟨s, hs, hW⟩


/-- HTT Proposition A.1.2.3 (1): a weakly saturated class contains every isomorphism,
by applying transfinite closure to the empty diagram under the source. -/
theorem IsSourceWeaklySaturated.of_isIso {W : MorphismProperty C}
    (h : IsSourceWeaklySaturated.{w} W) {X Y : C} (f : X ⟶ Y) [IsIso f] : W f :=
  sourceComposition_iso h.2.1 (asIso f)

/-- HTT Proposition A.1.2.3 (2): a weakly saturated class is closed under composition,
by transfinite closure for the chain of two arrows. -/
theorem IsSourceWeaklySaturated.comp_mem {W : MorphismProperty C}
    (h : IsSourceWeaklySaturated.{w} W) {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : W f) (hg : W g) : W (f ≫ g) := by
  let _ : W.IsStableUnderTransfiniteComposition.{w} := sourceComposition_to_continuous h.2.1
  exact W.comp_mem f g hf hg

private noncomputable instance underColimitOfLinearOrder
    {J : Type w} [LinearOrder J] [HasColimitsOfShape J C] {X : C} (F : J ⥤ Under X) :
    HasColimit F := by
  classical
  cases isEmpty_or_nonempty J with
  | inl h =>
      let _ : IsEmpty J := h
      exact ⟨⟨emptyCocone F (Under.mk (𝟙 X)), isColimitEmpty Under.mkIdInitial⟩⟩
  | inr h =>
      let _ : Nonempty J := h
      let _ := IsFiltered.isConnected J
      exact hasColimit_of_created F (Under.forget X)

section Refinement

variable {J : Type w} [LinearOrder J] {X : C} (F : J ⥤ Under X)
variable [HasColimitsOfSize.{w,w} C]

private abbrev restrictSet (s : Set J) : s ⥤ Under X :=
  (Subtype.mono_coe _).functor ⋙ F

private noncomputable instance restrictSetHasColimit (s : Set J) :
    HasColimit (restrictSet F s) := by
  let _ : HasColimitsOfShape s C := HasColimitsOfSize.has_colimits_of_shape s
  exact underColimitOfLinearOrder (restrictSet F s)

private noncomputable def restrictCocone (s : Set J) (c : Cocone F) :
    Cocone (restrictSet F s) :=
  c.whisker (Subtype.mono_coe _).functor

private noncomputable def prefixMap {s t : Set J} (h : s ⊆ t) :
    colimit (restrictSet F s) ⟶ colimit (restrictSet F t) :=
  colimit.desc (restrictSet F s)
    (Cocone.mk _
      { app k := colimit.ι (restrictSet F t) ⟨k.val, h k.2⟩
        naturality i j a := by
          exact (colimit.w (restrictSet F t)
            (homOfLE (leOfHom a) : (⟨i.val, h i.2⟩ : t) ⟶ ⟨j.val, h j.2⟩)).trans
              (Category.comp_id _).symm })

private theorem prefixMap_ι {s t : Set J} (h : s ⊆ t) (i : s) :
    colimit.ι (restrictSet F s) i ≫ prefixMap F h =
      colimit.ι (restrictSet F t) ⟨i.val, h i.2⟩ :=
  colimit.ι_desc _ _

private noncomputable def prefixColimits : Set J ⥤ Under X where
  obj s := colimit (restrictSet F s)
  map f := prefixMap F (leOfHom f)
  map_id s := colimit.hom_ext (fun i ↦ by
    rw [prefixMap_ι, Category.comp_id])
  map_comp {s t u} f g := colimit.hom_ext (fun i ↦ by
    rw [prefixMap_ι, ← Category.assoc, prefixMap_ι, prefixMap_ι])

private abbrev RefinedOrder (J : Type w) := J ×ₗ Fin 2
private def before (j : J) : RefinedOrder J := toLex (j, 0)
private def actual (j : J) : RefinedOrder J := toLex (j, 1)

private theorem before_lt_actual (j : J) : before j < actual j :=
  Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, by change (0 : Fin 2) < 1; decide⟩)

private theorem actual_le_actual_iff (i j : J) : actual i ≤ actual j ↔ i ≤ j := by
  rw [Prod.Lex.le_iff]
  change i < j ∨ (i = j ∧ (1 : Fin 2) ≤ 1) ↔ _
  simpa using (le_iff_lt_or_eq : i ≤ j ↔ i < j ∨ i = j).symm

private theorem actual_le_before_iff (i j : J) : actual i ≤ before j ↔ i < j := by
  rw [Prod.Lex.le_iff]
  change i < j ∨ (i = j ∧ (1 : Fin 2) ≤ 0) ↔ _
  simp

omit [LinearOrder J] in
private theorem refined_cases (r : RefinedOrder J) :
    r = before (ofLex r).1 ∨ r = actual (ofLex r).1 := by
  obtain ⟨j, k⟩ := r
  change toLex (j, k) = toLex (j, 0) ∨ toLex (j, k) = toLex (j, 1)
  fin_cases k <;> simp

private def past (r : RefinedOrder J) : Set J := {j | actual j ≤ r}

private theorem past_mono : Monotone (past : RefinedOrder J → Set J) :=
  fun _ _ h _ hj ↦ hj.trans h

private noncomputable abbrev refinement : RefinedOrder J ⥤ Under X :=
  (past_mono (J := J)).functor ⋙ prefixColimits F

private def oddStage (j : J) : past (actual j) :=
  ⟨j, show actual j ≤ actual j from le_rfl⟩

private def oddTerminal (j : J) : IsTerminal (oddStage j) :=
  IsTerminal.ofUniqueHom (fun i ↦ homOfLE (show i.val ≤ j from (actual_le_actual_iff i.val j).mp i.2))
    (fun _ _ ↦ Subsingleton.elim _ _)

private noncomputable def oddIso (j : J) : (refinement F).obj (actual j) ≅ F.obj j :=
  (colimit.isColimit _).coconePointUniqueUpToIso
    (colimitOfDiagramTerminal (oddTerminal j) (restrictSet F (past (actual j))))

private theorem oddIso_inv (j : J) :
    (oddIso F j).inv = colimit.ι (restrictSet F (past (actual j))) (oddStage j) := by
  change (colimitOfDiagramTerminal (oddTerminal j) (restrictSet F (past (actual j)))).desc
    (colimit.cocone (restrictSet F (past (actual j)))) = _
  rfl

private abbrev actualMonotone : Monotone (actual : J → RefinedOrder J) :=
  fun i j h ↦ (actual_le_actual_iff i j).2 h

private noncomputable def actualComparison :
    F ≅ (actualMonotone (J := J)).functor ⋙ refinement F :=
  NatIso.ofComponents (fun j ↦ (oddIso F j).symm) (by
    intro i j f
    let h := past_mono (actualMonotone (leOfHom f))
    change F.map f ≫ (oddIso F j).inv = (oddIso F i).inv ≫ prefixMap F h
    rw [oddIso_inv, oddIso_inv]
    exact (colimit.w (restrictSet F (past (actual j)))
      (homOfLE (leOfHom f) : (⟨i, actualMonotone (leOfHom f)⟩ : past (actual j)) ⟶
        oddStage j)).trans (prefixMap_ι F h (oddStage i)).symm)

private theorem refined_le_actual (r : RefinedOrder J) : r ≤ actual (ofLex r).1 := by
  rcases refined_cases r with h | h
  · exact h ▸ (before_lt_actual _).le
  · exact h ▸ le_rfl

private theorem actual_not_limit [SuccOrder (RefinedOrder J)] (j : J) :
    ¬Order.IsSuccLimit (actual j) := by
  intro h
  have hgt := h.succ_lt (before_lt_actual j)
  have hle := Order.lt_succ_of_not_isMax (not_isMax_iff.mpr ⟨_, before_lt_actual j⟩)
  have hfirst : (ofLex (Order.succ (before j))).1 = j := by
    have hl := (Prod.Lex.le_iff.mp hle.le)
    have hr := (Prod.Lex.le_iff.mp hgt.le)
    exact le_antisymm (hr.elim le_of_lt (fun h ↦ h.1.le))
      (hl.elim le_of_lt (fun h ↦ h.1.le))
  rcases refined_cases (Order.succ (before j)) with e | e
  · exact hle.ne (by rw [e, hfirst])
  · exact hgt.ne (by rw [e, hfirst])

private theorem actual_before_succ [SuccOrder (RefinedOrder J)] (j : J) :
    Order.succ (before j) = actual j := by
  have h₁ := Order.succ_le_of_lt (before_lt_actual j)
  have h₂ := Order.lt_succ_of_not_isMax (not_isMax_iff.mpr ⟨_, before_lt_actual j⟩)
  have he : (ofLex (Order.succ (before j))).1 = j := by
    have hl := (Prod.Lex.le_iff.mp h₂.le)
    have hr := (Prod.Lex.le_iff.mp h₁)
    exact le_antisymm (hr.elim le_of_lt (fun h ↦ h.1.le))
      (hl.elim le_of_lt (fun h ↦ h.1.le))
  rcases refined_cases (Order.succ (before j)) with e | e
  · exact (h₂.ne (by rw [e, he])).elim
  · rw [e, he]

private theorem lt_before_iff (r : RefinedOrder J) (j : J) :
    r < before j ↔ (ofLex r).1 < j := by
  rw [Prod.Lex.lt_iff]
  change (ofLex r).1 < j ∨ ((ofLex r).1 = j ∧ (ofLex r).2 < 0) ↔ _
  simp

private def beforeOrderIso (j : J) : Set.Iio j ≃o past (before j) where
  toFun i := ⟨i.val, (actual_le_before_iff i.val j).2 i.2⟩
  invFun i := ⟨i.val, (actual_le_before_iff i.val j).1 i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private def actualBelow (j : J) : Set.Iio j →o Set.Iio (before j) where
  toFun i := ⟨actual i.val, (lt_before_iff (actual i.val) j).2 i.2⟩
  monotone' _ _ h := actualMonotone h

private instance (j : J) : (actualBelow j).monotone.functor.Final :=
  ((actualBelow j).monotone.final_functor_iff).mpr (fun r ↦
    ⟨⟨(ofLex r.val).1, (lt_before_iff r.val j).mp r.2⟩, refined_le_actual r.val⟩)

private noncomputable def actualBelowComparison (j : J) :
    earlierStages F j ≅ (actualBelow j).monotone.functor ⋙ earlierStages (refinement F) (before j) :=
  NatIso.ofComponents (fun i ↦ (oddIso F i.val).symm) (by
    intro i k f
    exact (actualComparison F).hom.naturality (homOfLE (leOfHom f) : i.val ⟶ k.val))

private noncomputable def refinementEarlierColimit (j : J) :
    IsColimit ((Set.principalSegIio (before j)).cocone (refinement F)) := by
  let t := (Set.principalSegIio (before j)).cocone (refinement F)
  let k := (actualBelow j).monotone.functor
  let e := actualBelowComparison F j
  apply (Functor.Final.isColimitWhiskerEquiv k t).1
  apply (IsColimit.precomposeHomEquiv e (t.whisker k)).1
  let c := (colimit.cocone (restrictSet F (past (before j)))).whisker
    (beforeOrderIso j).equivalence.functor
  have hc : IsColimit c :=
    (colimit.isColimit (restrictSet F (past (before j)))).whiskerEquivalence
      (beforeOrderIso j).equivalence
  refine hc.ofIsoColimit (Cocone.ext (Iso.refl _) (fun i ↦ ?_))

  let h := past_mono (show actual i.val ≤ before j from (actual_le_before_iff i.val j).2 i.2)
  change colimit.ι (restrictSet F (past (before j))) ((beforeOrderIso j) i) ≫ 𝟙 _ =
    (oddIso F i.val).inv ≫ prefixMap F h
  rw [Category.comp_id, oddIso_inv]
  exact (prefixMap_ι F h (oddStage i.val)).symm

private instance [SuccOrder (RefinedOrder J)] : (refinement F).IsWellOrderContinuous where
  nonempty_isColimit q hq := by
    have hr : ∃ j, q = before j ∨ q = actual j := ⟨_, refined_cases q⟩
    rcases hr with ⟨j, rfl | rfl⟩
    · exact ⟨refinementEarlierColimit F j⟩
    · exact (actual_not_limit j hq).elim

private noncomputable def refinementCocone (t : Cocone F) : Cocone (refinement F) where
  pt := t.pt
  ι.app r := colimit.desc _ (restrictCocone F _ t)
  ι.naturality i j f := by
    apply colimit.hom_ext
    intro k
    let h := past_mono (leOfHom f)
    let L := restrictSet F (past i)
    let R := restrictSet F (past j)
    let l := restrictCocone F (past i) t
    let r := restrictCocone F (past j) t
    have he : r.ι.app ⟨k.val, h k.2⟩ = l.ι.app k := rfl
    exact (Category.assoc (colimit.ι L k) (prefixMap F h) (colimit.desc R r)).symm.trans
      ((congrArg (· ≫ colimit.desc R r) (prefixMap_ι F h k)).trans
        ((colimit.ι_desc r ⟨k.val, h k.2⟩).trans
          (he.trans ((colimit.ι_desc l k).symm.trans
            (congrArg (colimit.ι L k ≫ ·) (Category.comp_id (colimit.desc L l))).symm))))


private noncomputable def refinementColimit (t : Cocone F) (ht : IsColimit t) :
    IsColimit (refinementCocone F t) := by
  let k := (actualMonotone (J := J)).functor
  let _ : k.Final := (actualMonotone.final_functor_iff).2
    (fun r ↦ ⟨(ofLex r).1, refined_le_actual r⟩)
  apply (Functor.Final.isColimitWhiskerEquiv k _).1
  apply (IsColimit.precomposeHomEquiv (actualComparison F) _).1
  refine ht.ofIsoColimit (Cocone.ext (Iso.refl _) (fun j ↦ ?_))
  change t.ι.app j ≫ 𝟙 _ = (oddIso F j).inv ≫
    colimit.desc (restrictSet F (past (actual j))) (restrictCocone F (past (actual j)) t)
  rw [Category.comp_id, oddIso_inv]
  exact (colimit.ι_desc (restrictCocone F (past (actual j)) t) (oddStage j)).symm

private noncomputable abbrev beforePrefixCocone (j : J) : Cocone (earlierStages F j) :=
  (colimit.cocone (restrictSet F (past (before j)))).whisker
    (beforeOrderIso j).equivalence.functor

private noncomputable def beforePrefixIsColimit (j : J) :
    IsColimit (beforePrefixCocone F j) :=
  (colimit.isColimit (restrictSet F (past (before j)))).whiskerEquivalence
    (beforeOrderIso j).equivalence

private theorem beforeActualMap (j : J) (s : Cocone (earlierStages F j)) (hs : IsColimit s) :
    (refinement F).map (homOfLE (before_lt_actual j).le) =
      ((beforePrefixIsColimit F j).coconePointUniqueUpToIso hs).hom ≫
        hs.desc ((Set.principalSegIio j).cocone F) ≫ (oddIso F j).inv := by
  apply (beforePrefixIsColimit F j).hom_ext
  intro i
  let hi := (actual_le_before_iff i.val j).mpr i.2
  have hleg := (beforePrefixIsColimit F j).fac s i
  change (beforePrefixCocone F j).ι.app i ≫
    ((beforePrefixIsColimit F j).coconePointUniqueUpToIso hs).hom = _ at hleg
  have hmap := hs.fac ((Set.principalSegIio j).cocone F) i
  rw [← Category.assoc, ← Category.assoc, hleg, hmap, oddIso_inv]
  let h := past_mono (before_lt_actual j).le
  change colimit.ι (restrictSet F (past (before j))) ⟨i.val, hi⟩ ≫ prefixMap F h =
    F.map (homOfLE i.2.le : i.val ⟶ j) ≫
      colimit.ι (restrictSet F (past (actual j))) (oddStage j)
  rw [prefixMap_ι]
  exact (colimit.w (restrictSet F (past (actual j)))
    (homOfLE (show i.val ≤ j from i.2.le) :
      (⟨i.val, (actual_le_actual_iff i.val j).2 i.2.le⟩ : past (actual j)) ⟶
        oddStage j)).symm

private theorem past_succ_actual [SuccOrder (RefinedOrder J)] (j : J) :
    past (Order.succ (actual j)) = past (actual j) := by
  apply Set.Subset.antisymm _ (past_mono (Order.le_succ _))
  intro k hk
  have h : actual k ≤ Order.succ (actual j) := hk
  apply (actual_le_actual_iff k j).2
  by_contra! hkj
  have hlt : actual j < before k := Prod.Lex.lt_iff.mpr (Or.inl hkj)
  exact (not_lt_of_ge (Order.succ_le_of_lt hlt)) ((before_lt_actual k).trans_le h)

private theorem refinement_succ_mem [SuccOrder (RefinedOrder J)]
    {W : MorphismProperty C} [W.ContainsIdentities] [W.RespectsIso]
    (s : ∀ j, Cocone (earlierStages F j)) (hs : ∀ j, IsColimit (s j))
    (h : ∀ j, W ((hs j).desc ((Set.principalSegIio j).cocone F)).right)
    (r : RefinedOrder J) :
    W ((refinement F).map (homOfLE (Order.le_succ r))).right := by
  have hr : ∃ j, r = before j ∨ r = actual j := ⟨_, refined_cases r⟩
  rcases hr with ⟨j, rfl | rfl⟩
  · let e := (refinement F).mapIso (eqToIso (actual_before_succ j).symm)
    have hm : (refinement F).map (homOfLE (Order.le_succ (before j))) =
        (refinement F).map (homOfLE (before_lt_actual j).le) ≫ e.hom := by
      change (refinement F).map _ =
        (refinement F).map _ ≫ (refinement F).map (eqToHom (actual_before_succ j).symm)
      rw [← (refinement F).map_comp]
      rfl
    rw [hm, beforeActualMap F j (s j) (hs j)]
    let a := (Under.forget X).mapIso ((beforePrefixIsColimit F j).coconePointUniqueUpToIso (hs j))
    let b := (Under.forget X).mapIso ((oddIso F j).symm ≪≫ e)
    have hW : W (a.hom ≫ ((hs j).desc ((Set.principalSegIio j).cocone F)).right ≫ b.hom) :=
      RespectsIso.precomp W _ _ (RespectsIso.postcomp W _ _ (h j))
    change W ((Under.forget X).map
      ((((beforePrefixIsColimit F j).coconePointUniqueUpToIso (hs j)).hom ≫
        (hs j).desc ((Set.principalSegIio j).cocone F) ≫ (oddIso F j).inv) ≫ e.hom))
    change W (a.hom ≫
      (Under.forget X).map ((hs j).desc ((Set.principalSegIio j).cocone F)) ≫ b.hom) at hW
    simpa only [a, b, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
      Category.assoc] using hW
  · have he : (past (actual j)) = past (Order.succ (actual j)) := (past_succ_actual j).symm
    have hi : IsIso (homOfLE (past_mono (Order.le_succ (actual j))) :
        past (actual j) ⟶ past (Order.succ (actual j))) := by
      have e : homOfLE (past_mono (Order.le_succ (actual j))) = eqToHom he :=
        Subsingleton.elim _ _
      rw [e]
      infer_instance
    have hi' : IsIso ((Under.forget X).map
          ((prefixColimits F).map (homOfLE (past_mono (Order.le_succ (actual j)))))) := by
      infer_instance
    change W ((Under.forget X).map
      ((prefixColimits F).map (homOfLE (past_mono (Order.le_succ (actual j))))))
    exact of_isIso W _

end Refinement

private theorem continuousComposition_iso {W : MorphismProperty C}
    [W.IsStableUnderTransfiniteComposition.{w}] {X Y : C} (e : X ≅ Y) : W e.hom := by
  let _ := IsStableUnderTransfiniteComposition.shrink₀ W
  exact transfiniteCompositionsOfShape_le W (Fin 1) e.hom
    (((TransfiniteCompositionOfShape.id W X).ofArrowIso
      (Arrow.isoMk (Iso.refl X) e)).mem)

private def isInitial_of_emptyColimit {J : Type*} [Category* J] [IsEmpty J]
    {F : J ⥤ C} {c : Cocone F} (hc : IsColimit c) : IsInitial c.pt :=
  IsInitial.ofUniqueHom (fun Y ↦ hc.desc (emptyCocone F Y))
    (fun Y f ↦ hc.uniq (emptyCocone F Y) f (fun j ↦ isEmptyElim j))

private theorem continuous_to_sourceComposition {W : MorphismProperty C}
    [W.IsStableUnderTransfiniteComposition.{w}] [HasColimitsOfSize.{w,w} C] :
    IsStableUnderSourceTransfiniteComposition.{w} W := by
  classical
  intro J _ _ X F s hs t ht h
  have hiso : isomorphisms C ≤ W := fun _ _ f hf ↦ by
    let _ : IsIso f := hf
    exact continuousComposition_iso (asIso f)
  let _ := respectsIso_of_isStableUnderComposition hiso
  cases isEmpty_or_nonempty J with
  | inl hJ =>
      let _ : IsEmpty J := hJ
      let e := Under.mkIdInitial.uniqueUpToIso (isInitial_of_emptyColimit ht)
      have he : e.hom.right = t.pt.hom := by simpa using Under.w e.hom
      exact he ▸ continuousComposition_iso ((Under.forget X).mapIso e)
  | inr hJ =>
      let _ : Nonempty J := hJ
      let _ := WellFoundedLT.toOrderBot J
      let _ := SuccOrder.ofLinearWellFoundedLT (α := RefinedOrder J)
      let G := refinement F
      let c := refinementCocone F t
      have hc := refinementColimit F t ht
      let _ : IsConnected (RefinedOrder J) := IsFiltered.isConnected _
      let _ : PreservesColimitsOfShape (RefinedOrder J) (Under.forget X) := inferInstance
      have limitC (q : RefinedOrder J) (hq : Order.IsSuccLimit q) :
          IsColimit ((Set.principalSegIio q).cocone (G ⋙ Under.forget X)) := by
        letI : Nonempty (Set.Iio q) := by
          obtain ⟨r, hr⟩ := not_isMin_iff.mp hq.not_isMin
          exact ⟨⟨r, hr⟩⟩
        let _ : IsConnected (Set.Iio q) := IsFiltered.isConnected _
        exact isColimitOfPreserves (Under.forget X) (G.isColimitOfIsWellOrderContinuous q hq)
      let _ : (G ⋙ Under.forget X).IsWellOrderContinuous :=
        ⟨fun q hq ↦ ⟨limitC q hq⟩⟩
      let _ : IsEmpty (Set.Iio (⊥ : J)) := ⟨fun r ↦ not_lt_of_ge bot_le r.2⟩
      let e₀ : Under.mk (𝟙 X) ≅ (beforePrefixCocone F ⊥).pt :=
        Under.mkIdInitial.uniqueUpToIso (isInitial_of_emptyColimit (beforePrefixIsColimit F ⊥))
      let e : Under.mk (𝟙 X) ≅ G.obj ⊥ := e₀
      have he : e.hom.right ≫ (c.ι.app ⊥).right = t.pt.hom := by
        have h' := Under.w (e.hom ≫ c.ι.app ⊥)
        change 𝟙 X ≫ (e.hom.right ≫ (c.ι.app ⊥).right) = t.pt.hom at h'
        rw [Category.id_comp] at h'
        exact h'
      exact transfiniteCompositionsOfShape_le W (RefinedOrder J) t.pt.hom
        ⟨{ F := G ⋙ Under.forget X
           isoBot := ((Under.forget X).mapIso e).symm
           incl := ((Under.forget X).mapCocone c).ι
           isColimit := isColimitOfPreserves (Under.forget X) hc
           fac := he
           map_mem := fun r _ ↦ refinement_succ_mem F s hs h r }⟩

/-- The source's closure under transfinite composition agrees with closure under
well-order-continuous transfinite composition, in the same index universe. -/
theorem isStableUnderSourceTransfiniteComposition_iff (W : MorphismProperty C)
    [HasColimitsOfSize.{w,w} C] :
    IsStableUnderSourceTransfiniteComposition.{w} W ↔
      W.IsStableUnderTransfiniteComposition.{w} :=
  ⟨sourceComposition_to_continuous, fun h ↦ by
    let _ : W.IsStableUnderTransfiniteComposition.{w} := h
    exact continuous_to_sourceComposition⟩

end HigherToposTheory
