module

public import HigherToposTheory.Chapter6.AugmentationLeftKanExtension
public import HigherToposTheory.Chapter4.OrdinaryNerveCocones
import all HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter4.GeneralLeftKanFactorizationChoice
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import HigherToposTheory.Chapter5.SmallQuasicategoryReplacement
import all HigherToposTheory.Chapter5.SmallFunctorCoreColimits
import all HigherToposTheory.Chapter5.FilteredRestriction
import all HigherToposTheory.Chapter4.SimplexCategoryCardinality
import all HigherToposTheory.Chapter4.OrdinaryNerveCocones
import all HigherToposTheory.Chapter6.AugmentedSimplicialObjects
import Mathlib.CategoryTheory.Adjunction.Unique
import HigherToposTheory.Chapter4.RelativeColimitConeKan
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian

/-!
# Coequalizer diagrams in the augmented parallel-pair index

The simplicial coequalizer cone in the proof of
[HTT Lemma 6.1.4.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=577)
(April 9, 2017, printed p. 559).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (sectionSpace sectionSpaceRestriction)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.AugmentedParallelPair

noncomputable section

/-- The full subcategory on degrees zero and one of the original opposite index. -/
abbrev PositiveIndex :=
  (show ObjectProperty (AsSmall.{u} AugmentedParallelPair)ᵒᵖ from
    fun a => AsSmall.down.obj a.unop ≠ .minusOne).FullSubcategory

/-- The inclusion of the original parallel-pair diagram in the augmented index. -/
abbrev positiveInclusion : PositiveIndex.{u} ⥤ (AsSmall.{u} AugmentedParallelPair)ᵒᵖ :=
  ObjectProperty.ι _

/-- The augmentation of the parallel pair, with its original maps to degree minus one. -/
def coequalizerCocone : Cocone positiveInclusion.{u} where
  pt := op ⟨.minusOne⟩
  ι :=
    { app := fun a => (AsSmall.up.map
        ((augmentationHomEquiv 1 (AsSmall.down.obj a.obj.unop)).symm
          (WithInitial.starInitial.to _))).op
      naturality := by
        intro a b f
        apply Quiver.Hom.unop_inj
        apply congrArg AsSmall.up.map
        apply Subtype.ext
        exact WithInitial.starInitial.hom_ext _ _ }


private abbrev PairIndex := (AsSmall.{u} AugmentedParallelPair)ᵒᵖ

private def fromWithTerminal : WithTerminal PositiveIndex.{u} ⥤ PairIndex.{u} :=
  WithTerminal.lift positiveInclusion coequalizerCocone.ι.app (fun a b f => by
    change positiveInclusion.map f ≫ coequalizerCocone.ι.app b = coequalizerCocone.ι.app a
    simpa using coequalizerCocone.ι.naturality f)

private theorem positive_of_hom {a b : PairIndex.{u}} (f : a ⟶ b)
    (hb : AsSmall.down.obj b.unop ≠ .minusOne) :
    AsSmall.down.obj a.unop ≠ .minusOne := by
  intro ha
  obtain ⟨⟨a⟩⟩ := a
  obtain ⟨⟨b⟩⟩ := b
  cases a <;> cases b <;> try contradiction
  all_goals exact WithInitial.false_of_to_star f.unop.down.val

private def toWithTerminal : PairIndex.{u} ⥤ WithTerminal PositiveIndex.{u} where
  obj a := match a with
    | Opposite.op ⟨.minusOne⟩ => .star
    | Opposite.op ⟨.degreeZero⟩ => .of ⟨op ⟨.degreeZero⟩, by intro h; cases h⟩
    | Opposite.op ⟨.degreeOne⟩ => .of ⟨op ⟨.degreeOne⟩, by intro h; cases h⟩
  map {a b} f := by
    obtain ⟨⟨a⟩⟩ := a
    obtain ⟨⟨b⟩⟩ := b
    cases a <;> cases b
    all_goals first
      | exact (WithInitial.false_of_to_star f.unop.down.val).elim
      | exact PUnit.unit
      | exact (WithTerminal.incl (C := PositiveIndex.{u})).map ⟨f⟩
  map_id a := by
    obtain ⟨⟨a⟩⟩ := a
    cases a <;> rfl
  map_comp {a b c} f g := by
    obtain ⟨⟨a⟩⟩ := a
    obtain ⟨⟨b⟩⟩ := b
    obtain ⟨⟨c⟩⟩ := c
    cases a <;> cases b <;> cases c <;>
      first
      | rfl
      | exact (WithInitial.false_of_to_star f.unop.down.val).elim
      | exact (WithInitial.false_of_to_star g.unop.down.val).elim

private def pairIndexIso : Cat.of (WithTerminal PositiveIndex.{u}) ≅ Cat.of PairIndex.{u} where
  hom := fromWithTerminal.toCatHom
  inv := toWithTerminal.toCatHom
  hom_inv_id := by
    apply Cat.Hom.ext
    change fromWithTerminal ⋙ toWithTerminal = 𝟭 _
    refine Functor.hext ?_ ?_
    · intro a
      cases a with
      | star => rfl
      | of a =>
        obtain ⟨⟨⟨a⟩⟩, ha⟩ := a
        cases a
        · exact (ha rfl).elim
        all_goals rfl
    · intro a b f
      cases a with
      | star =>
        cases b with
        | star => exact heq_of_eq (Subsingleton.elim (α := _ ⟶ (WithTerminal.star : WithTerminal PositiveIndex.{u})) _ f)
        | of b => exact (WithTerminal.false_of_from_star f).elim
      | of a =>
        obtain ⟨⟨⟨a⟩⟩, ha⟩ := a
        cases a
        · exact (ha rfl).elim
        all_goals
          cases b with
          | star => exact heq_of_eq (Subsingleton.elim (α := _ ⟶ (WithTerminal.star : WithTerminal PositiveIndex.{u})) _ f)
          | of b =>
            obtain ⟨⟨⟨b⟩⟩, hb⟩ := b
            cases b
            · exact (hb rfl).elim
            all_goals rfl
  inv_hom_id := by
    apply Cat.Hom.ext
    change toWithTerminal ⋙ fromWithTerminal = 𝟭 _
    have hObj (a : PairIndex.{u}) : fromWithTerminal.obj (toWithTerminal.obj a) = a := by
      obtain ⟨⟨a⟩⟩ := a
      cases a <;> rfl
    refine Functor.hext hObj ?_
    rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ f
    cases a <;> cases b <;>
      first
      | rfl
      | exact (WithInitial.false_of_to_star f.unop.down.val).elim



/-- The simplicial cone whose vertices are the original degrees one, zero and minus one. -/
@[expose] def coequalizerConeIndex :
    simplicialJoin (nerve PositiveIndex.{u}) (Δ[0] : SSet.{u}) ⟶ index.{u} :=
  nerveCoconeDiagram coequalizerCocone


/-- The underlying simplex degree of an object in the positive index. -/
@[expose] def positiveDegree (a : PositiveIndex.{u}) : SimplexCategory := by
  obtain ⟨⟨⟨a⟩⟩, h⟩ := a
  cases a
  · exact (h rfl).elim
  · exact ⦋0⦌
  · exact ⦋1⦌

/-- The two-endpoint inclusion into the opposite simplex category. -/
@[expose] def positiveToSimplex : PositiveIndex.{u} ⥤ (AsSmall.{u} SimplexCategory)ᵒᵖ where
  obj a := op ⟨positiveDegree a⟩
  map {a b} f := by
    obtain ⟨⟨⟨a⟩⟩, ha⟩ := a
    obtain ⟨⟨⟨b⟩⟩, hb⟩ := b
    cases a
    · exact (ha rfl).elim
    all_goals
      cases b
      · exact (hb rfl).elim
      all_goals
        exact (AsSmall.up.map (WithInitial.down f.hom.unop.down.val)).op
  map_id a := by
    obtain ⟨⟨⟨a⟩⟩, ha⟩ := a
    cases a
    · exact (ha rfl).elim
    all_goals rfl
  map_comp {a b c} f g := by
    obtain ⟨⟨⟨a⟩⟩, ha⟩ := a
    obtain ⟨⟨⟨b⟩⟩, hb⟩ := b
    obtain ⟨⟨⟨c⟩⟩, hc⟩ := c
    cases a
    · exact (ha rfl).elim
    all_goals
      cases b
      · exact (hb rfl).elim
      all_goals
        cases c
        · exact (hc rfl).elim
        all_goals rfl

private theorem positiveToSimplex_square :
    positiveInclusion.{u} ⋙ oppositeInclusion = positiveToSimplex ⋙ raisedInclusion := by
  refine Functor.hext ?_ ?_
  · rintro ⟨⟨⟨a⟩⟩, ha⟩
    cases a
    · exact (ha rfl).elim
    all_goals rfl
  · rintro ⟨⟨⟨a⟩⟩, ha⟩ ⟨⟨⟨b⟩⟩, hb⟩ f
    cases a
    · exact (ha rfl).elim
    all_goals
      cases b
      · exact (hb rfl).elim
      all_goals rfl

/-- The inclusion of the two-endpoint nerve in the simplicial object index. -/
def positiveIndexMap :
    nerve PositiveIndex.{u} ⟶ (simplexCategoryNerve.{u}).op :=
  nerveMap positiveToSimplex ≫ (nerveOpIso (AsSmall.{u} SimplexCategory)).hom

/-- The positive index map is the ordinary inclusion followed by the nerve-opposite isomorphism. -/
theorem positiveIndexMap_eq : positiveIndexMap.{u} =
    nerveMap positiveToSimplex.{u} ≫ (nerveOpIso (AsSmall.{u} SimplexCategory)).hom := by
  unfold positiveIndexMap
  rfl

/-- Restricting the augmented nerve inclusion to the positive index gives the two-endpoint
inclusion followed by simplex augmentation. -/
theorem positiveIndexMap_square :
    nerveMap positiveInclusion.{u} ≫ indexInclusion =
      positiveIndexMap ≫ simplicialObjectAugmentationInclusion := by
  change nerveMap positiveInclusion ≫ nerveMap oppositeInclusion =
    (nerveMap positiveToSimplex ≫ (nerveOpIso (AsSmall.{u} SimplexCategory)).hom) ≫
      ((nerveOpIso (AsSmall.{u} SimplexCategory)).inv ≫ nerveMap raisedInclusion)
  rw [Category.assoc, Iso.hom_inv_id_assoc]
  change nerveFunctor.map positiveInclusion.toCatHom ≫ nerveFunctor.map oppositeInclusion.toCatHom =
    nerveFunctor.map positiveToSimplex.toCatHom ≫ nerveFunctor.map raisedInclusion.toCatHom
  rw [← nerveFunctor.map_comp, ← nerveFunctor.map_comp]
  exact congrArg _ (congrArg Functor.toCatHom positiveToSimplex_square)


private abbrev Point := ULift.{u} (Fin 1)

private theorem coconeJoinExtension_coequalizerCocone :
    coconeJoinExtension ((Functor.const Point.{u}).obj coequalizerCocone) =
      LeanFormalizations.Quasicategories.JoinWithTerminal.collapse PositiveIndex.{u} Point.{u} ⋙
        fromWithTerminal := by
  refine Functor.hext ?_ ?_
  · rintro (_ | _) <;> rfl
  · rintro (_ | _) (_ | _) f
    all_goals (first | rfl | exact f.elim)

private def pairJoinTerminalIso : Cat.of (Join PositiveIndex.{u} Point.{u}) ≅
    Cat.of (WithTerminal PositiveIndex.{u}) where
  hom := (LeanFormalizations.Quasicategories.JoinWithTerminal.collapse _ _).toCatHom
  inv := (LeanFormalizations.Quasicategories.JoinWithTerminal.insert _ (ULift.up (0 : Fin 1))).toCatHom
  hom_inv_id := congrArg Functor.toCatHom
    (LeanFormalizations.Quasicategories.JoinWithTerminal.collapse_insert _ _)
  inv_hom_id := congrArg Functor.toCatHom
    (LeanFormalizations.Quasicategories.JoinWithTerminal.insert_collapse _ _)

private def coequalizerConeIndexIso :
    simplicialRightCone (nerve PositiveIndex.{u}) ≅ index.{u} :=
  (simplicialJoinBifunctor.mapIso (Iso.prod (Iso.refl _) (stdSimplex.isoNerve.{u} 0))) ≪≫
    (HigherToposTheory.nerveJoinIso PositiveIndex.{u} Point.{u}).symm ≪≫
    nerveFunctor.mapIso (pairJoinTerminalIso ≪≫ pairIndexIso)

private theorem coequalizerConeIndexIso_hom :
    coequalizerConeIndexIso.{u}.hom = coequalizerConeIndex := by
  let e := simplicialJoinBifunctor.mapIso (Iso.prod (Iso.refl (nerve PositiveIndex.{u}))
    (stdSimplex.isoNerve.{u} 0))
  change coequalizerConeIndexIso.hom = nerveCoconeDiagram coequalizerCocone
  apply (cancel_epi e.inv).1
  change e.inv ≫ (e.hom ≫ (HigherToposTheory.nerveJoinIso PositiveIndex Point).inv ≫
    (nerveFunctor.mapIso (pairJoinTerminalIso ≪≫ pairIndexIso)).hom) =
      simplicialJoinBifunctor.map (𝟙 _ ×ₘ (stdSimplex.isoNerve.{u} 0).inv) ≫
        nerveCoconeDiagram coequalizerCocone
  rw [Iso.inv_hom_id_assoc, nerveCoconeDiagram_on_join, coconeJoinExtension_coequalizerCocone]
  rfl

/-- The given diagram is a coequalizer of its original two nonaugmented degrees. -/
def IsCoequalizerDiagram {X : SSet.{u}} (U : index.{u} ⟶ X) : Prop :=
  IsColimitDiagram (coequalizerConeIndex ≫ U)

/-- The coequalizer predicate expresses that the canonical cone of the augmented pair is a colimit. -/
theorem isCoequalizerDiagram_iff_isColimitDiagram {X : SSet.{u}} (U : index.{u} ⟶ X) :
    IsCoequalizerDiagram U ↔ IsColimitDiagram (coequalizerConeIndex ≫ U) :=
  Iff.rfl


open LeftKanExtension PointwiseKanExtension
open FullInclusionKanExtension (terminalSectionSpaceIso terminalSectionSpaceIso_restriction)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
/-- Select a whole Kan-extension adjoint whose value at the chosen input is
the target of the supplied pointwise extension. -/
private theorem exists_leftAdjoint_at_factorization
    {A B Q X : SSet.{u}} [Q.Quasicategory] [X.Quasicategory] {i : A ⟶ B}
    {p : Q ⟶ Δ[1]} {j : LeftExtensionCylinder i ⟶ Q}
    (hj : innerAnodyneExtensions j)
    (hjp : j ≫ p = LeftExtensionCylinder.projection i)
    (h : HasPointwiseExtensions (zeroVertices p) (terminal.from X) (terminal.from Q))
    (V : Q ⟶ X) (hV : IsLeftKanFromZeroFiber p V) :
    ∃ L : (ihom A).obj X ⟶ (ihom B).obj X,
      IsQuasicategoryLeftAdjoint L ((pre i).app X) ∧
      L.app (op ⦋0⦌) (functionSpaceVertexEquiv A X (LeftExtensionCylinder.sourceIn i ≫ j ≫ V)) =
        functionSpaceVertexEquiv B X (LeftExtensionCylinder.targetIn i ≫ j ≫ V) := by
  let P := zeroVertices p
  let f := terminal.from X
  let G := terminal.from Q
  let k := (fullSubcategory Q P).ι
  let L := fullSubcategory ((ihom Q).obj X) (zeroFiberLeftKanObjects p X)
  let W := pointwiseExtensions P f G
  let e := terminalSectionSpaceIso (D := X) G
  let e₀ := terminalSectionSpaceIso (D := X) (k ≫ G)
  let r := pointwiseRestriction P f G
  let Z := commaColimitDiagramsIso P f G h
  let q := (pre (sourceComparison j hjp)).app X
  let sel := r ≫ Z.hom ≫ e₀.hom ≫ q
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  have hp := (quasicategory_iff_categoricalFibrations_terminal_from X).1 inferInstance
  have hsel : trivialKanFibrations sel :=
    trivialKanFibrations.comp_mem _ _ (trivialKanFibrations_pointwiseRestriction P f G hp)
      (trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso _)
        (trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso _)
          (trivial_of_innerAnodyne_pre (innerAnodyne_sourceComparison j hjp hj))))
  have hObj (x : (sectionSpace f G) _⦋0⦌) :
      e.hom.app (op ⦋0⦌) x ∈ L.obj (op ⦋0⦌) ↔ x ∈ W.obj (op ⦋0⦌) := by
    rw [mem_fullSubcategory_obj_zero, mem_pointwiseExtensions_vertex]
    change IsLeftKanFromZeroFiber p ((functionSpaceVertexEquiv Q X).symm
      (e.hom.app (op ⦋0⦌) x)) ↔ _
    have he := strictSectionVertex_projection f G x
    change functionSpaceVertexEquiv Q X (strictSectionVertexEquiv f G x).val =
      e.hom.app (op ⦋0⦌) x at he
    rw [← he, Equiv.symm_apply_apply]
    exact isLeftKanFromZeroFiber_iff_pointwise p _
  let liftW : (W : SSet.{u}) ⟶ (L : SSet.{u}) :=
    Subcomplex.lift (W.ι ≫ e.hom) (by
      apply range_le_fullSubcategory_of_vertices
      intro x
      apply (mem_fullSubcategory_obj_zero _ _).1
      exact (hObj x.val).2 x.property)
  have hlift : liftW ≫ L.ι = W.ι ≫ e.hom := Subcomplex.lift_ι _ _
  have hr : r ≫ Z.hom = W.ι ≫ sectionSpaceRestriction k f G := pointwiseRestriction_ι P f G
  have hre : sectionSpaceRestriction k f G ≫ e₀.hom = e.hom ≫ (pre k).app X :=
    terminalSectionSpaceIso_restriction k G
  have hselEq : sel = W.ι ≫ e.hom ≫ (pre (LeftExtensionCylinder.sourceIn i ≫ j)).app X := by
    dsimp only [sel]
    rw [← Category.assoc r, hr, Category.assoc W.ι, ← Category.assoc (sectionSpaceRestriction k f G),
      hre]
    have hk : sourceComparison j hjp ≫ k = LeftExtensionCylinder.sourceIn i ≫ j :=
      sourceComparison_ι j hjp
    dsimp only [q]
    rw [Category.assoc, ← NatTrans.comp_app, ← pre_map, hk]
  have hrest : liftW ≫ diagramRestriction p X j = sel := by
    rw [diagramRestriction, cylinderFamily, ← Category.assoc liftW, ← Category.assoc liftW, hlift,
      hselEq, pre_map, NatTrans.comp_app]
    simp only [Category.assoc, pre_map, NatTrans.comp_app]
  let y : (W : SSet.{u}) _⦋0⦌ := ⟨e.inv.app (op ⦋0⦌) (functionSpaceVertexEquiv Q X V), (hObj _).1 (by
    rw [← NatTrans.comp_app_apply, Iso.inv_hom_id, NatTrans.id_app, ConcreteCategory.id_apply,
      mem_fullSubcategory_obj_zero]
    change IsLeftKanFromZeroFiber p ((functionSpaceVertexEquiv Q X).symm
      (functionSpaceVertexEquiv Q X V))
    rwa [Equiv.symm_apply_apply])⟩
  let x := sel.app (op ⦋0⦌) y
  let a : (Δ[0] : SSet.{u}) ⟶ (ihom A).obj X := SSet.const x
  let b : (Δ[0] : SSet.{u}) ⟶ (W : SSet.{u}) := SSet.const y
  have ha : Mono a := mono_of_mono_fac (show a ≫ stdSimplex.isTerminalObj₀.from _ =
      𝟙 (Δ[0] : SSet.{u}) from stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hr' : (monomorphisms SSet.{u}).rlp sel := by
    change SSet.modelCategoryQuillen.I.rlp sel at hsel
    rwa [SSet.rlp_monomorphisms]
  let sq : CommSq b a sel (𝟙 _) := ⟨by rw [Category.comp_id, SSet.const_comp]⟩
  obtain ⟨s⟩ := ((hr' a ha).sq_hasLift sq).exists_lift
  let t := s.l ≫ liftW
  have ht : t ≫ diagramRestriction p X j = 𝟙 _ := by rw [Category.assoc, hrest, s.fac_right]
  let K := (t ≫ cylinderFamily p X j) ≫ (pre (LeftExtensionCylinder.targetIn i)).app X
  refine ⟨K, leftKanExtension_isLeftAdjoint hj hjp _ ht, ?_⟩
  have hy : (W.ι ≫ e.hom).app (op ⦋0⦌) y = functionSpaceVertexEquiv Q X V := by
    change e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) (functionSpaceVertexEquiv Q X V)) = _
    rw [← NatTrans.comp_app_apply, Iso.inv_hom_id]
    rfl
  have hx : x = functionSpaceVertexEquiv A X (LeftExtensionCylinder.sourceIn i ≫ j ≫ V) := by
    rw [show x = sel.app (op ⦋0⦌) y from rfl, hselEq, ← Category.assoc W.ι,
      NatTrans.comp_app_apply, hy]
    exact functionSpaceVertexEquiv_pre _ _
  have hs : s.l.app (op ⦋0⦌) x = y := by
    simpa only [a, b, SSet.const_comp, SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv s.fac_left
  rw [← hx]
  simp only [K, t, cylinderFamily, Category.assoc, ← NatTrans.comp_app, ← pre_map]
  rw [← Category.assoc liftW, hlift]
  simp only [NatTrans.comp_app_apply, hs]
  change ((pre (LeftExtensionCylinder.targetIn i ≫ j)).app X).app (op ⦋0⦌)
    ((W.ι ≫ e.hom).app (op ⦋0⦌) y) = _
  rw [hy]
  exact functionSpaceVertexEquiv_pre _ _

private abbrev CountablySmall (K : SSet.{u}) : Prop :=
  LeanFormalizations.Quasicategories.IsKappaSmall K (Cardinal.aleph.{u} 1)

/-- Only countable indexing simplicial sets are needed by this argument. -/
@[expose] def AdmitsCountableColimits (X : SSet.{u}) : Prop :=
  ∀ {K : SSet.{u}}, LeanFormalizations.Quasicategories.IsKappaSmall K (Cardinal.aleph.{u} 1) →
    ∀ d : K ⟶ X,
    ∃ c : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c

private theorem countablySmall_comma {Q : SSet.{u}} (hQ : CountablySmall Q)
    (P : ObjectProperty Q.HomotopyCategory) (x : Q _⦋0⦌) :
    CountablySmall (commaLink P x) := by
  let : Fact (Cardinal.aleph.{u} 1).IsRegular := ⟨Cardinal.isRegular_aleph_one⟩
  apply isKappaSmall_of_degree Cardinal.aleph0_lt_aleph_one
  intro n
  let i := (fullSubcategory Q P).ι
  let σ := SSet.yonedaEquiv.symm x
  let p := simplicialOvercategoryProjection σ
  let e := simplicialOvercategoryHomEquiv σ (Δ[n] : SSet.{u})
  let j := simplicialJoinStdIso.{u} n 0
  have hS : HasCardinalLT ((fullSubcategory Q P : SSet.{u}) _⦋n⦌) (Cardinal.aleph 1) :=
    (hasCardinalLT_degree_of_isKappaSmall hQ n).of_injective Subtype.val Subtype.val_injective
  refine (hasCardinalLT_prod Cardinal.aleph0_lt_aleph_one.le
    (hasCardinalLT_degree_of_isKappaSmall hQ (n + 0 + 1)) hS).of_injective
    (fun z : (commaLink P x) _⦋n⦌ ↦
      (SSet.yonedaEquiv (j.inv ≫ (e (SSet.yonedaEquiv.symm z ≫ pullback.fst p i)).val),
        (pullback.snd p i).app (op ⦋n⦌) z)) ?_
  intro a b h
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · apply e.injective
    apply Subtype.ext
    exact (cancel_epi j.inv).1 (SSet.yonedaEquiv.injective (congrArg Prod.fst h))
  · apply SSet.yonedaEquiv.injective
    simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using congrArg Prod.snd h

private theorem hasPointwiseExtensions_of_countablySmall {Q X : SSet.{u}}
    [Q.Quasicategory] [X.Quasicategory] (hQ : CountablySmall Q)
    (hX : AdmitsCountableColimits X) (P : ObjectProperty Q.HomotopyCategory) :
    HasPointwiseExtensions P (terminal.from X) (terminal.from Q) := by
  let p := terminal.from X
  let G := terminal.from Q
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  intro F hF
  apply (exists_pointwiseRelativeLeftKanExtension_iff P F p G
    ((quasicategory_iff_categoricalFibrations_terminal_from X).1 inferInstance) hF).2
  intro x
  obtain ⟨c, hc, hcol⟩ := hX (countablySmall_comma hQ P x)
    (linkProjection (fullSubcategory Q P).ι (SSet.yonedaEquiv.symm x) ≫ F)
  let c' : simplicialJoin (commaLink P x) (Δ[0] : SSet.{u}) ⟶ X := c
  refine ⟨c', hc, terminal.hom_ext _ _, ?_⟩
  rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
    ← isRelativeColimitDiagram_iff_shared, isRelativeColimitDiagram_terminal_iff]
  exact hcol


private abbrev Restriction {A B : SSet.{u}} (i : A ⟶ B) (X : SSet.{u}) :
    ((ihom B).obj X).HomotopyCategory ⥤ ((ihom A).obj X).HomotopyCategory :=
  mapHomotopyCategory ((pre i).app X)

private def ordinaryAdjunctionOfLeftAdjoint {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {L : A ⟶ B} {R : B ⟶ A} (h : IsQuasicategoryLeftAdjoint L R) :
    mapHomotopyCategory L ⊣ mapHomotopyCategory R :=
  let hUnit := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L R).1 h
  ordinaryAdjunction hUnit.choose hUnit.choose_spec

private theorem restriction_comp {A B C : SSet.{u}} (i : A ⟶ B) (j : B ⟶ C) (X : SSet.{u}) :
    Restriction (i ≫ j) X = Restriction j X ⋙ Restriction i X := by
  unfold Restriction
  rw [show (pre (i ≫ j)).app X = (pre j).app X ≫ (pre i).app X by
    rw [pre_map, NatTrans.comp_app]]
  exact congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)


private theorem countablySmall_nerve (C : Type u) [SmallCategory C] [Countable C]
    [∀ a b : C, Countable (a ⟶ b)] : CountablySmall (nerve C) :=
  (hasCardinalLT_simplices_nerve_of_countable_homs Cardinal.aleph0_lt_aleph_one
    (hasCardinalLT_of_countable C Cardinal.aleph0_lt_aleph_one)).of_injective
      SSet.N.toS (fun x y h => (SSet.N.ext_iff x y).2 h)

private instance : Countable AugmentedParallelPair :=
  (show Function.Injective (fun a : AugmentedParallelPair =>
    match a with
    | .minusOne => 0
    | .degreeZero => 1
    | .degreeOne => (2 : ℕ)) from by
      intro a b h
      cases a <;> cases b <;> (first | rfl | cases h)).countable

private instance : Countable AugmentedSimplexCategory :=
  (show Function.Injective (fun a : AugmentedSimplexCategory =>
    match a with
    | .star => 0
    | .of a => a.len + 1) from by
      intro a b h
      cases a <;> cases b
      all_goals first
        | rfl
        | exfalso; change _ + 1 = 0 at h; omega
        | exfalso; change 0 = _ + 1 at h; omega
        | exact congrArg WithInitial.of (SimplexCategory.ext (Nat.succ.inj h))).countable

private instance (a b : AugmentedSimplexCategory) : Finite (a ⟶ b) := by
  cases a with
  | star => cases b <;> infer_instance
  | of a =>
    cases b with
    | star =>
      let : IsEmpty (WithInitial.of a ⟶ WithInitial.star) := ⟨WithInitial.false_of_to_star⟩
      infer_instance
    | of b =>
      exact Finite.of_injective WithInitial.down (fun _ _ h => h)

private theorem countablySmall_index : CountablySmall index.{u} := by
  change CountablySmall (nerve PairIndex.{u})
  let : Countable PairIndex.{u} :=
    (show Function.Injective (fun a : PairIndex.{u} => AsSmall.down.obj a.unop) from fun _ _ h =>
      Opposite.unop_injective (ULift.ext h)).countable
  let (a b : PairIndex.{u}) : Countable (a ⟶ b) :=
    (show Function.Injective (fun f : a ⟶ b => f.unop.down.val) from fun _ _ h =>
      Quiver.Hom.unop_inj (ULift.ext (Subtype.ext h))).countable
  exact countablySmall_nerve _

private theorem countablySmall_augmentedIndex : CountablySmall augmentedSimplicialObjectIndex.{u} := by
  change CountablySmall (nerve (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ)
  let : Countable (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ :=
    (show Function.Injective (fun a : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ => AsSmall.down.obj a.unop)
      from fun _ _ h => Opposite.unop_injective (ULift.ext h)).countable
  let (a b : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) : Countable (a ⟶ b) :=
    (show Function.Injective (fun f : a ⟶ b => f.unop.down)
      from fun _ _ h => Quiver.Hom.unop_inj (ULift.ext h)).countable
  exact countablySmall_nerve _

private theorem countablySmall_cylinder {A B : SSet.{u}} (i : A ⟶ B)
    (hA : CountablySmall A) (hB : CountablySmall B) :
    CountablySmall (LeftExtensionCylinder i) := by
  let : Fact (Cardinal.aleph.{u} 1).IsRegular := ⟨Cardinal.isRegular_aleph_one⟩
  have ht := isKappaSmall_tensor_stdSimplex Cardinal.aleph0_lt_aleph_one hA ⦋1⦌
  exact isKappaSmall_pushout (ι₁ : A ⟶ A ⊗ (Δ[1] : SSet.{u})) i
    Cardinal.isRegular_aleph_one hA ht hB

private theorem exists_countableKanShape {A B : SSet.{u}} (i : A ⟶ B)
    (hA : CountablySmall A) (hB : CountablySmall B) :
    ∃ (Q : SSet.{u}) (p : Q ⟶ Δ[1]) (j : LeftExtensionCylinder i ⟶ Q),
      Q.Quasicategory ∧ CountablySmall Q ∧ innerAnodyneExtensions j ∧
      j ≫ p = LeftExtensionCylinder.projection i := by
  let C := LeftExtensionCylinder i
  let Q := smallQuasicategoryReplacement C
  let j := smallQuasicategoryReplacementUnit C
  have hj := innerAnodyneExtensions_smallQuasicategoryReplacementUnit C
  let : (Δ[1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 1
  let sq : CommSq (LeftExtensionCylinder.projection i) j
      (terminal.from (Δ[1] : SSet.{u})) (terminal.from Q) :=
    ⟨terminal.hom_ext _ _⟩
  have hl := hj _ (mem_innerFibrations (terminal.from (Δ[1] : SSet.{u})))
  obtain ⟨s⟩ := (hl.sq_hasLift sq).exists_lift
  exact ⟨Q, s.l, j, inferInstance,
    isKappaSmall_smallQuasicategoryReplacement Cardinal.isRegular_aleph_one
      Cardinal.aleph0_lt_aleph_one (countablySmall_cylinder i hA hB), hj, s.fac_left⟩

private theorem exists_ordinaryAdjoint_of_leftKanExtension
    {A B X : SSet.{u}} [X.Quasicategory] {i : A ⟶ B}
    (hA : CountablySmall A) (hB : CountablySmall B) (hX : AdmitsCountableColimits X)
    {F : A ⟶ X} (e : LeftExtension i F) (he : e.IsLeftKan) :
    ∃ (L : ((ihom A).obj X).HomotopyCategory ⥤ ((ihom B).obj X).HomotopyCategory),
      Nonempty (L ⊣ Restriction i X) ∧
      L.obj (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv A X F)) =
        SSet.HomotopyCategory.mk (functionSpaceVertexEquiv B X e.target) := by
  obtain ⟨Q, p, j, hQ, hSmall, hj, hjp⟩ := exists_countableKanShape i hA hB
  let : Mono j := (monomorphisms.iff _).1 ((innerAnodyneExtensions_le.trans anodyneExtensions_le_monomorphisms) _ hj)
  obtain ⟨V, hV, hVK⟩ := he.exists_factorization_diagram p j
    ((SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions hj).categoricalEquivalences) hjp
  obtain ⟨L, hL, hvalue⟩ := exists_leftAdjoint_at_factorization hj hjp
    (hasPointwiseExtensions_of_countablySmall hSmall hX (zeroVertices p)) V hVK
  rw [hV, LeftExtension.sourceIn_toCylinder, LeftExtension.targetIn_toCylinder] at hvalue
  let : ((ihom A).obj X).Quasicategory := HigherToposTheory.quasicategory_ihom _ _
  let : ((ihom B).obj X).Quasicategory := HigherToposTheory.quasicategory_ihom _ _
  exact ⟨mapHomotopyCategory L, ⟨ordinaryAdjunctionOfLeftAdjoint hL⟩,
    congrArg SSet.HomotopyCategory.mk hvalue⟩

private theorem mem_essImage_composite_leftAdjoints
    {A B C D : SSet.{u}} {s : A ⟶ B} {t : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    (w : s ≫ i = t ≫ j) (X : SSet.{u})
    {Ls : ((ihom A).obj X).HomotopyCategory ⥤ ((ihom B).obj X).HomotopyCategory}
    {Lt : ((ihom A).obj X).HomotopyCategory ⥤ ((ihom C).obj X).HomotopyCategory}
    {Li : ((ihom B).obj X).HomotopyCategory ⥤ ((ihom D).obj X).HomotopyCategory}
    {Lj : ((ihom C).obj X).HomotopyCategory ⥤ ((ihom D).obj X).HomotopyCategory}
    (hs : Ls ⊣ Restriction s X) (ht : Lt ⊣ Restriction t X)
    (hi : Li ⊣ Restriction i X) (hj : Lj ⊣ Restriction j X)
    {U : ((ihom B).obj X).HomotopyCategory}
    (hU : Ls.essImage U) :
    Lj.essImage (Li.obj U) := by
  have hw : Restriction i X ⋙ Restriction s X = Restriction j X ⋙ Restriction t X := by
    rw [← restriction_comp s i, ← restriction_comp t j, w]
  let e := Adjunction.leftAdjointUniq ((hs.comp hi).ofNatIsoRight (eqToIso hw)) (ht.comp hj)
  obtain ⟨x, ⟨hx⟩⟩ := hU
  exact ⟨Lt.obj x, ⟨(e.app x).symm ≪≫ Li.mapIso hx⟩⟩


private def preIso {A B : SSet.{u}} (e : A ≅ B) (X : SSet.{u}) :
    (ihom B).obj X ≅ (ihom A).obj X where
  hom := (pre e.hom).app X
  inv := (pre e.inv).app X
  hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id]; rfl
  inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id]; rfl

private theorem essImage_conjugate {A A' B B' : Type u}
    [Category A] [Category A'] [Category B] [Category B']
    (e : A ≌ A') (e' : B ≌ B') (L : A' ⥤ B') (b : B) :
    (e.functor ⋙ L ⋙ e'.inverse).essImage b ↔ L.essImage (e'.functor.obj b) := by
  constructor
  · rintro ⟨a, ⟨ha⟩⟩
    exact ⟨e.functor.obj a, ⟨(e'.counitIso.app (L.obj (e.functor.obj a))).symm ≪≫
      e'.functor.mapIso ha⟩⟩
  · rintro ⟨a, ⟨ha⟩⟩
    exact ⟨e.inverse.obj a, ⟨e'.inverse.mapIso (L.mapIso (e.counitIso.app a) ≪≫ ha) ≪≫
      (e'.unitIso.app b).symm⟩⟩


private def conjugateAdjunction {A A' B B' : Type u}
    [Category A] [Category A'] [Category B] [Category B']
    (e : A ≌ A') (e' : B ≌ B') {L : A' ⥤ B'} {R : B' ⥤ A'} (h : L ⊣ R) :
    (e.functor ⋙ L ⋙ e'.inverse) ⊣ (e'.functor ⋙ R ⋙ e.inverse) :=
  (e.toAdjunction.comp (h.comp e'.symm.toAdjunction)).ofNatIsoRight
    (Functor.associator e'.functor R e.inverse)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1250000 in
private theorem exists_ordinaryColimitAdjoint {K B X : SSet.{u}}
    [K.Quasicategory] [X.Quasicategory]
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ≅ B)
    (hK : CountablySmall (simplicialJoin K (Δ[0] : SSet.{u})))
    (hX : AdmitsCountableColimits X) :
    ∃ L : ((ihom K).obj X).HomotopyCategory ⥤ ((ihom B).obj X).HomotopyCategory,
      Nonempty (L ⊣ Restriction (simplicialRightConeDiagram.app K ≫ q.hom) X) ∧
        ∀ V : B ⟶ X, L.essImage (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv B X V)) ↔
          IsColimitDiagram (q.hom ≫ V) := by
  let Q := simplicialJoin K (Δ[0] : SSet.{u})
  let hQ : (simplicialJoin K (Δ[0] : SSet.{u})).Quasicategory := by
    let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
    exact LeanFormalizations.Quasicategories.quasicategory_simplicialJoin K (Δ[0] : SSet.{u})
  let P := rightConeBaseObjects K
  let p := terminal.from X
  let G := terminal.from Q
  let k := (fullSubcategory Q P).ι
  let T := (⊤_ SSet.{u})
  let : T.Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 T) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  let : InnerFibration p := (quasicategory_iff_innerFibration X).1 inferInstance
  have hp := (quasicategory_iff_categoricalFibrations_terminal_from X).1 inferInstance
  let R := sectionSpaceRestriction k p G
  let : Q.Quasicategory := hQ
  obtain ⟨s, hs, _, hsImage⟩ := @exists_pointwiseKanExtensionSection_leftAdjoint Q X T hQ _ _ P p G hp
    (@hasPointwiseExtensions_of_countablySmall Q X hQ _ hK hX P)
  let : (sectionSpace p G).Quasicategory := quasicategory_sectionSpace_of_innerFibration p G
  let : (sectionSpace p (k ≫ G)).Quasicategory :=
    quasicategory_sectionSpace_of_innerFibration p _
  let e₀ := preIso (rightConeBaseIso K).symm X ≪≫ (terminalSectionSpaceIso (D := X) (k ≫ G)).symm
  let e₁ := preIso q X ≪≫ (terminalSectionSpaceIso (D := X) G).symm
  let E₀ := Cat.equivOfIso (hoFunctor.mapIso e₀)
  let E₁ := Cat.equivOfIso (hoFunctor.mapIso e₁)
  let L := E₀.functor ⋙ mapHomotopyCategory s ⋙ E₁.inverse
  have hr : E₁.functor ⋙ mapHomotopyCategory R ⋙ E₀.inverse =
      Restriction (simplicialRightConeDiagram.app K ≫ q.hom) X := by
    have he : e₁.hom ≫ R ≫ e₀.inv = (pre (simplicialRightConeDiagram.app K ≫ q.hom)).app X := by
      dsimp only [e₁, e₀, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, preIso]
      simp only [Category.assoc]
      have hk := terminalSectionSpaceIso_restriction (D := X) k G
      change R ≫ (terminalSectionSpaceIso (D := X) (k ≫ G)).hom =
        (terminalSectionSpaceIso (D := X) G).hom ≫ (pre k).app X at hk
      rw [reassoc_of% hk, Iso.inv_hom_id_assoc]
      simp only [Category.assoc, ← NatTrans.comp_app, ← pre_map]
      have hk' : (rightConeBaseIso K).hom ≫ k = simplicialRightConeDiagram.app K :=
        rightConeBaseIso_hom_ι K
      rw [← Category.assoc, hk']
    have hc {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
        mapHomotopyCategory (f ≫ g) = mapHomotopyCategory f ⋙ mapHomotopyCategory g :=
      congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f g)
    change mapHomotopyCategory e₁.hom ⋙ mapHomotopyCategory R ⋙ mapHomotopyCategory e₀.inv =
      mapHomotopyCategory ((pre (simplicialRightConeDiagram.app K ≫ q.hom)).app X)
    rw [← hc R e₀.inv, ← hc, he]
  let hS : mapHomotopyCategory s ⊣ mapHomotopyCategory R :=
    ordinaryAdjunctionOfLeftAdjoint (R := R) hs
  have hL : L ⊣ E₁.functor ⋙ mapHomotopyCategory R ⋙ E₀.inverse :=
    conjugateAdjunction E₀ E₁ hS
  rw [hr] at hL
  refine ⟨L, ⟨hL⟩, ?_⟩
  intro V
  rw [essImage_conjugate E₀ E₁]
  rw [hsImage]
  let v := functionSpaceVertexEquiv Q X (q.hom ≫ V)
  let x := (terminalSectionSpaceIso (D := X) G).inv.app (op ⦋0⦌) v
  have hE : E₁.functor.obj (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv B X V)) =
      SSet.HomotopyCategory.mk x := by
    change (mapHomotopyCategory e₁.hom).obj _ = _
    rw [mapHomotopyCategory_obj_mk]
    change SSet.HomotopyCategory.mk ((terminalSectionSpaceIso (D := X) G).inv.app (op ⦋0⦌)
      (((pre q.hom).app X).app (op ⦋0⦌) (functionSpaceVertexEquiv B X V))) = _
    rw [functionSpaceVertexEquiv_pre]
  rw [hE]
  have hx : (strictSectionVertexEquiv p G x).val = q.hom ≫ V := by
    apply (functionSpaceVertexEquiv Q X).injective
    have hv := strictSectionVertex_projection p G x
    change functionSpaceVertexEquiv Q X (strictSectionVertexEquiv p G x).val =
      (terminalSectionSpaceIso (D := X) G).hom.app (op ⦋0⦌) x at hv
    rw [hv]
    change ((terminalSectionSpaceIso (D := X) G).inv ≫
      (terminalSectionSpaceIso (D := X) G).hom).app (op ⦋0⦌) v = _
    rw [Iso.inv_hom_id]
    rfl
  change IsPointwiseRelativeLeftKanExtension P (k ≫ (strictSectionVertexEquiv p G x).val)
    p G (strictSectionVertexEquiv p G x).val ↔ _
  rw [hx]
  have hkInv : (rightConeBaseIso K).inv ≫ simplicialJoinInl K (Δ[0] : SSet.{u}) = k :=
    rightConeBaseIso_inv_diagram K
  rw [← hkInv, Category.assoc]
  exact (isPointwiseRelativeLeftKanExtension_rightCone_iff p _ G _ rfl
    (terminal.hom_ext _ _)).trans (isRelativeColimitDiagram_terminal_iff _)


private theorem exists_ordinaryKanAdjoint {A B X : SSet.{u}} [X.Quasicategory]
    (i : A ⟶ B) (hA : CountablySmall A) (hB : CountablySmall B) (hX : AdmitsCountableColimits X)
    (x : X _⦋0⦌) :
    ∃ L : ((ihom A).obj X).HomotopyCategory ⥤ ((ihom B).obj X).HomotopyCategory,
      Nonempty (L ⊣ Restriction i X) := by
  obtain ⟨Q, p, j, hQ, hSmall, hj, hjp⟩ := exists_countableKanShape i hA hB
  have h := hasPointwiseExtensions_of_countablySmall hSmall hX (zeroVertices p)
  obtain ⟨V, hV⟩ := h (SSet.const x) (terminal.hom_ext _ _)
  obtain ⟨L, hL, _⟩ := exists_leftAdjoint_at_factorization hj hjp h V
    ((isLeftKanFromZeroFiber_iff_pointwise p V).2 (hV.prefix_eq.symm ▸ hV))
  let : ((ihom A).obj X).Quasicategory := HigherToposTheory.quasicategory_ihom _ _
  let : ((ihom B).obj X).Quasicategory := HigherToposTheory.quasicategory_ihom _ _
  exact ⟨mapHomotopyCategory L, ⟨ordinaryAdjunctionOfLeftAdjoint hL⟩⟩

/-- A diagram on the augmented parallel pair admits a left Kan extension
along the original inclusion when the target has countable colimits. -/
theorem exists_leftKanExtension_indexInclusion {X : SSet.{u}} [X.Quasicategory]
    (hX : AdmitsCountableColimits X) (U : index.{u} ⟶ X) :
    ∃ e : LeftExtension indexInclusion U, e.IsLeftKan := by
  obtain ⟨Q, p, j, hQ, hSmall, hj, hjp⟩ :=
    exists_countableKanShape indexInclusion countablySmall_index countablySmall_augmentedIndex
  let k := sourceComparison j hjp
  let sq : CommSq U k (terminal.from X) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  have hkl := innerAnodyne_sourceComparison j hjp hj _ (mem_innerFibrations (terminal.from X))
  obtain ⟨a⟩ := (hkl.sq_hasLift sq).exists_lift
  have h := hasPointwiseExtensions_of_countablySmall hSmall hX (zeroVertices p)
  obtain ⟨V, hV⟩ := h a.l (terminal.hom_ext _ _)
  have hn : LeftExtensionCylinder.sourceIn indexInclusion ≫ (j ≫ V) = U := by
    rw [← Category.assoc, ← sourceComparison_ι j hjp, Category.assoc, hV.prefix_eq]
    exact a.fac_left
  let F : {F : LeftExtensionCylinder indexInclusion ⟶ X //
      LeftExtensionCylinder.sourceIn indexInclusion ≫ F = U} := ⟨j ≫ V, hn⟩
  let e := LeftExtension.cylinderEquiv.symm F
  refine ⟨e, ?_⟩
  exact ⟨⟨Q, hQ, p, j, (SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions hj).categoricalEquivalences,
    hjp, V, ((LeftExtension.cylinderEquiv_apply_val e).symm.trans
      (congrArg Subtype.val (LeftExtension.cylinderEquiv.apply_symm_apply F))).symm,
    (isLeftKanFromZeroFiber_iff_pointwise p V).2 (hV.prefix_eq.symm ▸ hV)⟩⟩

/-- **HTT Lemma 6.1.4.7.** The actual left Kan extension of a coequalizer
diagram along the augmented parallel-pair inclusion is a simplicial
resolution. Countable colimits suffice. -/
theorem isGeometricRealization_of_isLeftKan_coequalizer
    {X : SSet.{u}} [X.Quasicategory] (hX : AdmitsCountableColimits X)
    {U : index.{u} ⟶ X} (hU : IsCoequalizerDiagram U)
    (e : LeftExtension indexInclusion U) (he : e.IsLeftKan) :
    IsGeometricRealization (AugmentedSimplicialObjectIn.forget e.target) e.target := by
  let s := simplicialRightConeDiagram.app (nerve PositiveIndex.{u}) ≫ coequalizerConeIndexIso.hom
  let j := simplicialRightConeDiagram.app ((simplexCategoryNerve.{u}).op) ≫
    simplicialObjectAugmentationIso.hom
  have hs : s = nerveMap positiveInclusion := by
    rw [show s = simplicialJoinInl _ _ ≫ coequalizerConeIndexIso.hom from rfl,
      coequalizerConeIndexIso_hom]
    exact nerveCoconeDiagram_inl coequalizerCocone
  have hj : j = simplicialObjectAugmentationInclusion := simplicialObjectAugmentationIso_inl
  have w : s ≫ indexInclusion = positiveIndexMap ≫ j := by
    exact congrArg (· ≫ indexInclusion) hs |>.trans
      (positiveIndexMap_square.trans (congrArg (positiveIndexMap ≫ ·) hj.symm))
  have hConePos : CountablySmall (simplicialRightCone (nerve PositiveIndex.{u})) :=
    countablySmall_index.of_mono coequalizerConeIndexIso.hom
  let : IsIso simplicialObjectAugmentationIso.{u}.hom := simplicialObjectAugmentationIso.isIso_hom
  have hConeOrd : CountablySmall (simplicialRightCone ((simplexCategoryNerve.{u}).op)) :=
    @LeanFormalizations.Quasicategories.IsKappaSmall.of_mono _ _ _
      countablySmall_augmentedIndex simplicialObjectAugmentationIso.hom
        (show Mono simplicialObjectAugmentationIso.{u}.hom from inferInstance)
  have hPos : CountablySmall (nerve PositiveIndex.{u}) :=
    @LeanFormalizations.Quasicategories.IsKappaSmall.of_mono _ _ _ hConePos
      (simplicialJoinInl _ (Δ[0] : SSet.{u})) (LeanFormalizations.Quasicategories.mono_inl _ _)
  have hOrd : CountablySmall ((simplexCategoryNerve.{u}).op) :=
    @LeanFormalizations.Quasicategories.IsKappaSmall.of_mono _ _ _ hConeOrd
      (simplicialJoinInl _ (Δ[0] : SSet.{u})) (LeanFormalizations.Quasicategories.mono_inl _ _)
  let hPosQ : (nerve PositiveIndex.{u}).Quasicategory := inferInstance
  let hSN : (simplexCategoryNerve.{u}).Quasicategory := by
    change (nerve (AsSmall.{u} SimplexCategory)).Quasicategory
    infer_instance
  let hOrdQ := @quasicategory_op simplexCategoryNerve.{u} hSN
  obtain ⟨Ls, ⟨hLs⟩, hsImage⟩ := @exists_ordinaryColimitAdjoint _ _ X hPosQ _
    coequalizerConeIndexIso hConePos hX
  obtain ⟨Lj, ⟨hLj⟩, hjImage⟩ := @exists_ordinaryColimitAdjoint _ _ X hOrdQ _
    simplicialObjectAugmentationIso hConeOrd hX
  obtain ⟨Lt, ⟨hLt⟩⟩ := exists_ordinaryKanAdjoint positiveIndexMap hPos hOrd hX
    (U.app (op ⦋0⦌) (augmentationEndpoint 1))
  obtain ⟨Li, ⟨hLi⟩, hiValue⟩ := exists_ordinaryAdjoint_of_leftKanExtension
    countablySmall_index countablySmall_augmentedIndex hX e he
  have hUImage := (hsImage U).2 (coequalizerConeIndexIso_hom.symm ▸ hU)
  have hVImage := mem_essImage_composite_leftAdjoints w X hLs hLt hLi hLj hUImage
  rw [hiValue] at hVImage
  exact ⟨rfl, (hjImage e.target).1 hVImage⟩

end

end HigherToposTheory.AugmentedParallelPair
