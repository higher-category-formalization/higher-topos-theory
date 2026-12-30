module

public import HigherToposTheory.Chapter5.EnrichedProductReflection
public import HigherToposTheory.Chapter3.EnrichedModel.WalkingRightModules
public import HigherToposTheory.Chapter4.FirstFiberWeakEquivalence
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import all HigherToposTheory.Chapter5.EnrichedProductReflection
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all HigherToposTheory.Chapter4.FirstFiberWeakEquivalence
import all HigherToposTheory.Chapter2.CoherentDiagramColimits
import all HigherToposTheory.Chapter1.CellTreeSaturation
import HigherToposTheory.Chapter1.LowerCellSubtrees
import all HigherToposTheory.Chapter1.RelativeCellTree
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.SmallObject.Basic
import Mathlib.Data.Sym.Basic
import LeanFormalizations.InfinityCosmos.LeibnizCotensor

/-!
# Generating attachments in the nonempty product envelope

The generating attachment calculation in
[HTT Lemma 5.5.9.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=539) for the literal
extension to the nonempty surjective envelope. The indexing category has the
contravariant orientation of `EnrichedProductReflection`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.EnrichedCategory CategoryTheory.Limits MonoidalCategory Opposite
open scoped MonoidalCategory Simplicial

universe u v w

namespace HigherToposTheory.EnrichedProductReflection.Diagram

open SimplicialPresheafDiagram

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : SmallSimplicialCategory.{u}}

/-- The original extension to the nonempty surjective envelope, on diagrams and maps. -/
def extension : SimplicialPresheafDiagram C ⥤
    SimplicialPresheafDiagram (Family.envelopeNonempty C) :=
  EPlusFunctor ⋙ restrict (Family.inclusion C)

theorem extension_obj (F : SimplicialPresheafDiagram C) :
    extension.obj F = E F := rfl

/-- Evaluation of the literal extension is the tuple of the original values. -/
def extensionValueIso (F : SimplicialPresheafDiagram C) (X : Family.NonemptyFamily C) :
    (E F).presheaf.value X ≅ tuple (fun i ↦ F.presheaf.value (X.val.obj i)) :=
  restrictValueIso (Family.inclusion C) (EPlus F) X

theorem extension_component {F G : SimplicialPresheafDiagram C} (a : F ⟶ G)
    (X : Family.NonemptyFamily C) (n : SimplexCategoryᵒᵖ)
    (v : ∀ j : Fin X.val.size, (F.presheaf.value (X.val.obj j)).obj n) (i : Fin X.val.size) :
    (extensionValueIso G X).hom.app n
      ((component (extension.map a) X).app n ((extensionValueIso F X).inv.app n v)) i =
      (component a (X.val.obj i)).app n (v i) := by
  change (component ((restrict (Family.inclusion C)).map (familyMap a)) X).app n v i = _
  rw [restrict_component, familyMap_component]
  rfl

theorem E_act (F : SimplicialPresheafDiagram C) {X Y : Family.NonemptyFamily C}
    {n : SimplexCategoryᵒᵖ} (f : Family.SurjArrow X Y n)
    (v : ∀ j : Fin Y.val.size, (F.presheaf.value (Y.val.obj j)).obj n) (i : Fin X.val.size) :
    (extensionValueIso F X).hom.app n (act (E F) f ((extensionValueIso F Y).inv.app n v)) i =
      act F (f.val.hom i) (v (f.val.index i)) := by
  change act (E F) f v i = _
  exact (congrFun (restrict_act (Family.inclusion C) (EPlus F) f v) i).trans
    (EPlus_act F f.val v i)

/-- Extension preserves an actual retraction of diagrams. -/
def extensionRetract {F G : SimplicialPresheafDiagram C} (r : Retract F G) :
    Retract (E F) (E G) :=
  r.map extension


private def emptyDiagram (B : SmallSimplicialCategory.{u}) : SimplicialPresheafDiagram B :=
  ⟨SimplicialPresheaf.ofAction (fun _ ↦ (Functor.const _).obj PEmpty)
    (fun _ _ ↦ { app _ := ↾fun p ↦ p.2.elim, naturality _ _ _ := rfl })
    (fun x ↦ by
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      intro p
      exact p.elim)
    (fun _ _ _ ↦ by
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      rintro ⟨_, _, p⟩
      exact p.elim)⟩

private def isInitialOfEmpty {B : SmallSimplicialCategory.{u}} (F : SimplicialPresheafDiagram B)
    (h : ∀ x n, IsEmpty ((F.presheaf.value x).obj n)) : IsInitial F :=
  IsInitial.ofUniqueHom
    (fun G ↦ SimplicialPresheaf.Transformation.ofAction
      (fun x ↦ { app n := ↾fun p ↦ (h x n).false p |>.elim
                 naturality m _ _ := by
                   apply ConcreteCategory.hom_ext
                   intro p
                   exact (h x m).false p |>.elim })
      (fun x y ↦ by
        apply SSet.hom_ext
        intro n
        apply ConcreteCategory.hom_ext
        rintro ⟨_, v⟩
        exact (h y n).false v |>.elim))
    (fun G m ↦ by
      apply hom_ext
      intro x
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      intro p
      exact (h x n).false p |>.elim)

/-- Nonempty families guarantee that the extension of an initial diagram is initial. -/
@[no_expose] def extensionIsInitial {F : SimplicialPresheafDiagram C} (hf : IsInitial F) :
    IsInitial (E F) :=
  isInitialOfEmpty _ (fun X n ↦ ⟨fun v ↦ by
    let p : Fin X.val.size := ⟨0, X.property⟩
    let a := (extensionValueIso F X).hom.app n v p
    let z : PEmpty.{u + 1} := (component (hf.to (emptyDiagram C)) (X.val.obj p)).app n a
    exact z.elim⟩)

/-- The free diagram based at `c`, using the mounted free enriched right module.
Its value at `x` is `K × Hom(x,c)`. -/
def freeAt (c : C) : SSet.{u} ⥤ SimplicialPresheafDiagram C where
  obj K :=
    let W := EnrichedModel.WalkingRightModule.freeObj
      (inferInstance : EnrichedCategory SSet.{u} Cᵒᵖ) (op c) K
    ⟨SimplicialPresheaf.ofAction (fun x ↦ W.obj (op x))
      (fun x y ↦ (β_ _ _).hom ≫ W.act (op y) (op x))
      (fun x ↦ by
        apply SSet.hom_ext
        intro n
        apply ConcreteCategory.hom_ext
        rintro ⟨k, h⟩
        change (k, comp (identity x n) h) = (k, h)
        rw [identity_comp])
      (fun x y z ↦ by
        apply SSet.hom_ext
        intro n
        apply ConcreteCategory.hom_ext
        rintro ⟨f, g, k, h⟩
        change (k, comp (comp f g) h) = (k, comp f (comp g h))
        exact congrArg (Prod.mk k) ((homCategoryAtDegree C n).assoc f g h))⟩
  map {K L} b := SimplicialPresheaf.Transformation.ofAction
    (fun x ↦ b ▷ (x ⟶[SSet.{u}] c)) (fun x y ↦ by
      simp only [SimplicialPresheaf.ofAction_action]
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      rintro ⟨f, k, h⟩
      rfl)
  map_id K := by
    apply hom_ext
    intro x
    rw [component_id]
    simp only [SimplicialPresheaf.Transformation.mapValue_ofAction, component, id_whiskerRight]
    rfl
  map_comp b d := by
    apply hom_ext
    intro x
    rw [component_comp]
    simp [SimplicialPresheaf.Transformation.mapValue_ofAction, component, comp_whiskerRight]

theorem freeAt_component {K L : SSet.{u}} (c x : C) (b : K ⟶ L)
    (n : SimplexCategoryᵒᵖ) (k : K.obj n) (h : H x c n) :
    (component ((freeAt c).map b) x).app n (k, h) = (b.app n k, h) := by
  simp only [freeAt, component, SimplicialPresheaf.Transformation.mapValue_ofAction]
  rfl

theorem freeAt_act (c : C) (K : SSet.{u}) {x y : C} {n : SimplexCategoryᵒᵖ}
    (f : H x y n) (k : K.obj n) (h : H y c n) :
    act ((freeAt c).obj K) f (k, h) = (k, comp f h) := by
  change (((freeAt c).obj K).presheaf.action x y).app n ⟨f, k, h⟩ = _
  simp only [freeAt, SimplicialPresheaf.ofAction_action]
  rfl

variable {F G : SimplicialPresheafDiagram C}

private theorem component_act (a : F ⟶ G) {x y : C} {n : SimplexCategoryᵒᵖ}
    (f : H x y n) (v : (F.presheaf.value y).obj n) :
    (component a x).app n (act F f v) = act G f ((component a y).app n v) :=
  mapValue_act a f v

private def freeGenerator (c : C) (K : SSet.{u}) :
    K ⟶ ((freeAt c).obj K).presheaf.value c where
  app n := ↾fun k ↦ (k, identity c n)
  naturality m n d := by
    apply ConcreteCategory.hom_ext
    intro k
    exact congrArg (Prod.mk (K.map d k))
      ((eId SSet.{u} c).naturality_apply d PUnit.unit)

private def freeLift (c : C) {K : SSet.{u}} (h : K ⟶ F.presheaf.value c) :
    (freeAt c).obj K ⟶ F :=
  SimplicialPresheaf.Transformation.ofAction
    (fun x ↦ {
      app n := ↾fun p ↦ act F p.2 (h.app n p.1)
      naturality m n f := by
        apply ConcreteCategory.hom_ext
        rintro ⟨k, g⟩
        change act F ((x ⟶[SSet.{u}] c).map f g) (h.app n (K.map f k)) =
          (F.presheaf.value x).map f (act F g (h.app m k))
        rw [act_map, h.naturality_apply] }) (fun x y ↦ by
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      rintro ⟨f, k, g⟩
      change act F (act ((freeAt c).obj K) f (k, g)).2
          (h.app n (act ((freeAt c).obj K) f (k, g)).1) = _
      rw [freeAt_act]
      exact act_comp F f g (h.app n k))

private theorem freeLift_component (c : C) {K : SSet.{u}} (h : K ⟶ F.presheaf.value c)
    (x : C) (n : SimplexCategoryᵒᵖ) (k : K.obj n) (g : H x c n) :
    (component (freeLift c h) x).app n (k, g) = act F g (h.app n k) := by
  simp only [freeLift, component, SimplicialPresheaf.Transformation.mapValue_ofAction]
  rfl

/-- Evaluation at an object of the original enriched index. -/
@[no_expose] def evaluateAt (c : C) : SimplicialPresheafDiagram C ⥤ SSet.{u} :=
  valueFunctor c

/-- The adjunction of the literal free diagram and evaluation. -/
@[no_expose] def freeAtAdjunction (c : C) : freeAt c ⊣ evaluateAt c :=
  Adjunction.mkOfHomEquiv
    { homEquiv K F := {
        toFun := fun a ↦ freeGenerator c K ≫ component a c
        invFun := freeLift c
        left_inv := fun a ↦ by
          apply hom_ext
          intro x
          apply SSet.hom_ext
          intro n
          apply ConcreteCategory.hom_ext
          rintro ⟨k, g⟩
          rw [freeLift_component]
          change act F g ((component a c).app n (k, identity c n)) =
            (component a x).app n (k, g)
          rw [← component_act a g (k, identity c n), freeAt_act, comp_identity]
        right_inv := fun h ↦ by
          apply SSet.hom_ext
          intro n
          apply ConcreteCategory.hom_ext
          intro k
          change (component (freeLift c h) c).app n (k, identity c n) = h.app n k
          rw [freeLift_component, act_id]
          rfl }
      homEquiv_naturality_left_symm := fun b h ↦ by
        apply hom_ext
        intro x
        apply SSet.hom_ext
        intro n
        apply ConcreteCategory.hom_ext
        rintro ⟨k, g⟩
        change (component (freeLift c (b ≫ h)) x).app n (k, g) = _
        rw [component_comp]
        change _ = (component (freeLift c h) x).app n
          ((component ((freeAt c).map b) x).app n (k, g))
        rw [freeAt_component, freeLift_component, freeLift_component]
        rfl
      homEquiv_naturality_right := fun a g ↦ by
        change freeGenerator c _ ≫ component (a ≫ g) c =
          (freeGenerator c _ ≫ component a c) ≫ component g c
        rw [component_comp, Category.assoc] }


section Projective

open MorphismProperty

/-- The images of the mounted boundary inclusions under the free diagram functors. -/
def projectiveBoundaryGenerators (C : SmallSimplicialCategory.{u}) :
    MorphismProperty (SimplicialPresheafDiagram C) :=
  ofHoms (fun s : C × ℕ ↦ (freeAt s.1).map (SSet.boundary s.2).ι)

/-- Projective trivial fibrations, tested at every object of the enriched index. -/
def projectiveTrivialFibrations (C : SmallSimplicialCategory.{u}) :
    MorphismProperty (SimplicialPresheafDiagram C) :=
  fun _ _ f ↦ ∀ c : C, SSet.modelCategoryQuillen.I.rlp (component f c)

/-- The lifting definition of a projective cofibration. -/
abbrev projectiveCofibrations (C : SmallSimplicialCategory.{u}) :
    MorphismProperty (SimplicialPresheafDiagram C) :=
  (projectiveTrivialFibrations C).llp

theorem projectiveBoundaryGenerators_rlp :
    (projectiveBoundaryGenerators C).rlp = projectiveTrivialFibrations C := by
  ext F G p
  constructor
  · intro hp c K L b hb
    obtain ⟨n⟩ := hb
    exact ((freeAtAdjunction c).hasLiftingProperty_iff _ p).1
      (hp _ (ofHoms.mk (c, n)))
  · intro hp F G b hb
    obtain ⟨⟨c, n⟩⟩ := hb
    exact ((freeAtAdjunction c).hasLiftingProperty_iff _ p).2
      (hp c _ (ofHoms.mk n))

/-- The free diagram functor takes any simplicial cofibration to a projective
cofibration in the actual enriched diagram category. -/
theorem freeAt_map_projectiveCofibration {K L : SSet.{u}} (b : K ⟶ L) [Mono b] (c : C) :
    projectiveCofibrations C ((freeAt c).map b) := by
  intro F G p hp
  refine ((freeAtAdjunction c).hasLiftingProperty_iff _ p).2 ?_
  have hc := hp c
  rw [← SSet.rlp_monomorphisms] at hc
  exact hc b inferInstance

/-- The initial-arrow lifting property descends along diagram retracts. -/
theorem projectiveCofibration_initial_of_retract {I F G : SimplicialPresheafDiagram C}
    (hI : IsInitial I) (r : Retract F G) (h : projectiveCofibrations C (hI.to G)) :
    projectiveCofibrations C (hI.to F) := by
  let hr : RetractArrow (hI.to F) (hI.to G) :=
    { i := Arrow.homMk (𝟙 I) r.i (hI.hom_ext _ _)
      r := Arrow.homMk (𝟙 I) r.r (hI.hom_ext _ _)
      retract := Arrow.hom_ext _ _ (Category.id_comp _) r.retract }
  exact (projectiveCofibrations C).of_retract hr h

private theorem hasColimitsOfSize_diagrams :
    HasColimitsOfSize.{u, u} (SimplicialPresheafDiagram C) where
  has_colimits_of_shape _ :=
    { has_colimit := fun D ↦ ⟨⟨pointwiseCocone D, pointwiseCoconeIsColimit D⟩⟩ }

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

/-- The original enriched free boundary maps admit the small-object argument at `ℵ₀`. -/
theorem projectiveBoundaryGenerators_smallObject :
    IsCardinalForSmallObjectArgument (projectiveBoundaryGenerators C) Cardinal.aleph0.{u} := by
  let : HasColimitsOfSize.{u, u} (SimplicialPresheafDiagram C) := hasColimitsOfSize_diagrams
  let : IsSmall.{u} (projectiveBoundaryGenerators C) := isSmall_ofHoms _
  refine { preservesColimit := ?_ }
  rintro _ _ _ _ _ ⟨⟨c, n⟩⟩ _ T
  let : Functor.IsCardinalAccessible (evaluateAt c) Cardinal.aleph0.{u} :=
    ⟨fun _ ↦ preservesColimitsOfShape_valueFunctor c⟩
  let : IsCardinalPresentable ((freeAt c).obj (SSet.boundary n : SSet.{u})) Cardinal.aleph0.{u} :=
    (freeAtAdjunction c).isCardinalPresentable_leftAdjoint_obj _ _
  exact PreservesColimitsOfShape.preservesColimit

/-- An initial arrow with the projective lifting property is a retract of an
actual relative complex of free boundary cells. -/
theorem projectiveCofibration_initial_cellRetract {I F : SimplicialPresheafDiagram C}
    (hI : IsInitial I) (hF : projectiveCofibrations C (hI.to F)) :
    ∃ (A : SimplicialPresheafDiagram C), Nonempty (Retract F A) ∧
      Nonempty (HomotopicalAlgebra.RelativeCellComplex.{u}
        (fun (_ : Cardinal.aleph0.{u}.ord.ToType) ↦ (projectiveBoundaryGenerators C).homFamily)
        (hI.to A)) := by
  let W := projectiveBoundaryGenerators C
  let : IsCardinalForSmallObjectArgument W Cardinal.aleph0.{u} := projectiveBoundaryGenerators_smallObject
  let κ := Cardinal.aleph0.{u}
  let p := SmallObject.πObj W κ (hI.to F)
  let l := SmallObject.ιObj W κ (hI.to F)
  let : HasLiftingProperty (hI.to F) p :=
    hF _ (projectiveBoundaryGenerators_rlp (C := C) ▸ SmallObject.rlp_πObj W κ (hI.to F))
  let s : CommSq l (hI.to F) p (𝟙 F) :=
    ⟨(SmallObject.ιObj_πObj W κ (hI.to F)).trans (Category.comp_id _).symm⟩
  refine ⟨_, ⟨⟨s.lift, p, s.fac_right⟩⟩, ?_⟩
  rw [hI.hom_ext (hI.to _) l]
  exact ⟨SmallObject.relativeCellComplexιObj W κ (hI.to F)⟩

end Projective

section TypePushout

variable {A B D Q : Type u} {t : A ⟶ B} {l : A ⟶ D} {r : B ⟶ Q} {s : D ⟶ Q}

private def splitRight (t : A ⟶ B) (l : A ⟶ D) (b : B) :
    D ⊕ {z : B // z ∉ Set.range t} := by
  classical
  exact if h : b ∈ Set.range t then Sum.inl (l (Classical.choose h)) else Sum.inr ⟨b, h⟩

private theorem splitRight_top (ht : Function.Injective t) (a : A) :
    splitRight t l (t a) = Sum.inl (l a) := by
  have h : t a ∈ Set.range t := ⟨a, rfl⟩
  rw [splitRight, dite_eq_left h, ht (Classical.choose_spec h)]

/-- A pushout of an injection in types has the old summand and exactly the
complement of the attached domain in the new summand. -/
private def typePushoutSplit (hs : IsPushout t l r s) (ht : Function.Injective t) :
    D ⊕ {z : B // z ∉ Set.range t} ≃ Q := by
  let rr : B ⟶ D ⊕ {z : B // z ∉ Set.range t} := ↾(splitRight t l)
  let ss : D ⟶ D ⊕ {z : B // z ∉ Set.range t} := ↾Sum.inl
  have hw : t ≫ rr = l ≫ ss := by
    apply ConcreteCategory.hom_ext
    exact splitRight_top ht
  let d := PushoutCocone.IsColimit.desc' hs.isColimit rr ss hw
  have hr (b : B) : d.val (r b) = splitRight t l b :=
    ConcreteCategory.congr_hom d.property.1 b
  have hl (a : D) : d.val (s a) = Sum.inl a :=
    ConcreteCategory.congr_hom d.property.2 a
  have hn (b : B) (hb : b ∉ Set.range t) :
      d.val (r b) = Sum.inr ⟨b, hb⟩ := by
    rw [hr, splitRight, dite_eq_right hb]
  exact
    { toFun := Sum.elim s (fun b ↦ r b.val)
      invFun := d.val
      left_inv := fun z ↦ Sum.recOn z hl (fun b ↦ hn b.val b.property)
      right_inv := fun q ↦ by
        rcases Types.eq_or_eq_of_isPushout' hs.flip q with ⟨a, rfl⟩ | ⟨b, rfl, hb⟩
        · rw [hl]
          rfl
        · rw [hn b hb]
          rfl }

end TypePushout

section Coefficients

variable {K L : SSet.{u}} (b : K ⟶ L)

/-- Coefficient lists of fixed length modulo simultaneous permutation. -/
def attachmentCoefficients (r : ℕ) : SSet.{u} where
  obj n := Sym (L.obj n) r
  map d := ↾Sym.map (L.map d)
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro s
    change Sym.map (L.map (𝟙 n)) s = s
    rw [L.map_id]
    exact Sym.map_id s
  map_comp d e := by
    apply ConcreteCategory.hom_ext
    intro s
    change Sym.map (L.map (d ≫ e)) s = Sym.map (L.map e) (Sym.map (L.map d) s)
    rw [Functor.map_comp, Sym.map_map]
    rfl

/-- The unordered coefficient simplex of a finite list. -/
def unorderedCoefficients {r : ℕ} {n : SimplexCategoryᵒᵖ} (l : Fin r → L.obj n) :
    Sym (L.obj n) r :=
  ⟨(Finset.univ : Finset (Fin r)).val.map l, by simp⟩

@[simp]
theorem mem_unorderedCoefficients {r : ℕ} {n : SimplexCategoryᵒᵖ} (l : Fin r → L.obj n)
    {z : L.obj n} : z ∈ unorderedCoefficients l ↔ ∃ p, l p = z := by
  simp [unorderedCoefficients, ← Sym.mem_coe]

theorem unorderedCoefficients_perm {r : ℕ} {n : SimplexCategoryᵒᵖ} (l : Fin r → L.obj n)
    (e : Equiv.Perm (Fin r)) : unorderedCoefficients (l ∘ e) = unorderedCoefficients l := by
  have h := congrArg Finset.val (Finset.univ_map_equiv_to_embedding e)
  change Multiset.map e (Finset.univ : Finset (Fin r)).val = _ at h
  exact Subtype.ext (by simp only [unorderedCoefficients, ← Multiset.map_map, h])

/-- Applying a simplicial operator to each ordered coefficient induces the
corresponding map of unordered coefficients. -/
theorem unorderedCoefficients_map {r : ℕ} {m n : SimplexCategoryᵒᵖ} (d : m ⟶ n)
    (l : Fin r → L.obj m) :
    unorderedCoefficients (L.map d ∘ l) = Sym.map (L.map d) (unorderedCoefficients l) := by
  apply Subtype.ext
  exact (Multiset.map_map (L.map d) l (Finset.univ : Finset (Fin r)).val).symm

theorem exists_orderedCoefficients {r : ℕ} {n : SimplexCategoryᵒᵖ} (s : Sym (L.obj n) r)
    (hs : s.val.Nodup) :
    ∃ l : Fin r → L.obj n, Function.Injective l ∧ unorderedCoefficients l = s := by
  classical
  let e := (Finset.equivFinOfCardEq ((Multiset.toFinset_card_of_nodup hs).trans s.property)).symm
  let l (p : Fin r) := (e p).val
  refine ⟨l, Subtype.val_injective.comp e.injective, ?_⟩
  apply Subtype.ext
  apply ((Multiset.Nodup.map (Subtype.val_injective.comp e.injective)
    (Finset.univ : Finset (Fin r)).nodup).ext hs).2
  intro z
  change z ∈ unorderedCoefficients l ↔ z ∈ s
  rw [mem_unorderedCoefficients]
  exact ⟨fun ⟨p, hp⟩ ↦ hp ▸ Multiset.mem_toFinset.mp (e p).property, fun hz ↦
    ⟨e.symm ⟨z, Multiset.mem_toFinset.mpr hz⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩⟩

/-- Two injective listings of the same coefficients differ by a unique permutation. -/
theorem unorderedCoefficients_eq_iff {r : ℕ} {n : SimplexCategoryᵒᵖ} {l l' : Fin r → L.obj n}
    (hl : Function.Injective l) (hl' : Function.Injective l') :
    unorderedCoefficients l = unorderedCoefficients l' ↔
      ∃! e : Equiv.Perm (Fin r), l ∘ e = l' := by
  constructor
  · intro h
    have hex (q : Fin r) : ∃ p, l p = l' q := by
      rw [← mem_unorderedCoefficients, h, mem_unorderedCoefficients]
      exact ⟨q, rfl⟩
    choose g hg using hex
    have hinj : Function.Injective g := fun p q eq ↦ hl' ((hg p).symm.trans ((congrArg l eq).trans (hg q)))
    let e := Equiv.ofBijective g ⟨hinj, Finite.surjective_of_injective hinj⟩
    exact ⟨e, funext hg, fun e' h' ↦ Equiv.ext fun q ↦ hl ((congrFun h' q).trans (hg q).symm)⟩
  · rintro ⟨e, rfl, _⟩
    exact (unorderedCoefficients_perm l e).symm

/-- The distinct entries of an unordered coefficient list that lie outside the
old coefficient simplicial set. -/
def freshSupport {r : ℕ} {n : SimplexCategoryᵒᵖ} (s : Sym (L.obj n) r) : Finset (L.obj n) := by
  classical
  exact s.val.toFinset.filter (· ∉ Set.range (b.app n))

@[simp]
theorem mem_freshSupport {r : ℕ} {n : SimplexCategoryᵒᵖ} {s : Sym (L.obj n) r}
    {l : L.obj n} : l ∈ freshSupport b s ↔ l ∈ s ∧ l ∉ Set.range (b.app n) := by
  classical
  simp [freshSupport, Sym.mem_coe]

theorem freshSupport_card_le {r : ℕ} {n : SimplexCategoryᵒᵖ} (s : Sym (L.obj n) r) :
    (freshSupport b s).card ≤ r := by
  classical
  exact (Finset.card_filter_le _ _).trans ((Multiset.toFinset_card_le _).trans (le_of_eq s.property))

theorem freshSupport_map_subset {r : ℕ} {m n : SimplexCategoryᵒᵖ} (d : m ⟶ n)
    (s : Sym (L.obj m) r) [DecidableEq (L.obj n)] :
    freshSupport b (Sym.map (L.map d) s) ⊆ (freshSupport b s).image (L.map d) := by
  intro k hk
  obtain ⟨h₁, h₂⟩ := (mem_freshSupport b).mp hk
  obtain ⟨l, hl, rfl⟩ := Sym.mem_map.mp h₁
  refine Finset.mem_image_of_mem _ ((mem_freshSupport b).mpr ⟨hl, ?_⟩)
  rintro ⟨v, rfl⟩
  exact h₂ ⟨K.map d v, b.naturality_apply d v⟩

/-- The exact boundary in coefficient lists. It includes repeated entries and
entries from the old coefficient simplicial set. -/
def attachmentCoefficientBoundary (r : ℕ) : (attachmentCoefficients (L := L) r).Subcomplex where
  obj n := {s | (freshSupport b s).card < r}
  map {m n} d := by
    classical
    intro s hs
    change (freshSupport b (Sym.map (L.map d) s)).card < r
    exact ((Finset.card_le_card (freshSupport_map_subset b d s)).trans
      Finset.card_image_le).trans_lt hs

/-- A relative simplex of the coefficient boundary has distinct entries, all fresh. -/
theorem notMem_attachmentCoefficientBoundary_iff {r : ℕ} {n : SimplexCategoryᵒᵖ}
    (s : Sym (L.obj n) r) :
    s ∉ (attachmentCoefficientBoundary b r).obj n ↔
      s.val.Nodup ∧ ∀ l ∈ s, l ∉ Set.range (b.app n) := by
  classical
  change ¬ (freshSupport b s).card < r ↔ _
  rw [not_lt]
  constructor
  · intro hs
    have hsub : freshSupport b s ⊆ s.val.toFinset := Finset.filter_subset _ _
    have hcard : s.val.toFinset.card ≤ r := (Multiset.toFinset_card_le _).trans_eq s.property
    have he := Finset.eq_of_subset_of_card_le hsub (hcard.trans hs)
    refine ⟨Multiset.toFinset_card_eq_card_iff_nodup.mp
      (le_antisymm (Multiset.toFinset_card_le _) (s.property.le.trans (he ▸ hs))), ?_⟩
    intro k hk
    exact ((mem_freshSupport b).mp (by rw [he]; exact Multiset.mem_toFinset.mpr hk)).2
  · rintro ⟨hn, hf⟩
    have he : freshSupport b s = s.val.toFinset := by
      apply Finset.filter_eq_self.mpr
      intro k hk
      exact hf k (Multiset.mem_toFinset.mp hk)
    rw [he, Multiset.toFinset_card_of_nodup hn, s.property]

/-- A relative coefficient simplex is a degeneracy of a relative nondegenerate
simplex. Degenerate and boundary coefficients are thereby distinguished. -/
theorem attachmentCoefficient_exists_cell {r n : ℕ}
    (s : (attachmentCoefficients (L := L) r).obj (op ⦋n⦌))
    (hs : s ∉ (attachmentCoefficientBoundary b r).obj _) :
    ∃ (m : ℕ) (d : ⦋n⦌ ⟶ ⦋m⦌) (_ : Epi d)
      (cell : SSet.relativeCellComplexOfMono.Cell (attachmentCoefficientBoundary b r).ι m),
      s = (attachmentCoefficients (L := L) r).map d.op cell.simplex := by
  obtain ⟨m, d, hd, z, hz⟩ := (attachmentCoefficients (L := L) r).exists_nonDegenerate s
  refine ⟨m, d, hd, ⟨z.val, z.property, ?_⟩, hz⟩
  rintro ⟨⟨q, hq⟩, h⟩
  exact hs (hz ▸ (attachmentCoefficientBoundary b r).map d.op (h ▸ hq))

/-- An ordering at the nondegenerate simplex lifts its entire characteristic
map to ordered coefficient maps. -/
theorem attachmentCoefficient_cell_ordering {r d : ℕ}
    (cell : SSet.relativeCellComplexOfMono.Cell (attachmentCoefficientBoundary b r).ι d) :
    ∃ labels : Fin r → ((Δ[d] : SSet.{u}) ⟶ L), ∀ n (v : (Δ[d] : SSet.{u}).obj n),
      unorderedCoefficients (fun p ↦ (labels p).app n v) = cell.map.app n v := by
  have hf : cell.simplex ∉ (attachmentCoefficientBoundary b r).obj _ :=
    fun h ↦ cell.notMem ⟨⟨cell.simplex, h⟩, rfl⟩
  obtain ⟨l, _, hl⟩ := exists_orderedCoefficients _ ((notMem_attachmentCoefficientBoundary_iff b _).1 hf).1
  refine ⟨fun p ↦ SSet.yonedaEquiv.symm (l p), fun n v ↦ ?_⟩
  induction n using Opposite.rec with
  | op n =>
    rw [show (fun p ↦ (SSet.yonedaEquiv.symm (l p)).app (op n) v) =
      (L.map (SSet.stdSimplex.objEquiv v).op ∘ l) from rfl, unorderedCoefficients_map, hl]
    rfl

/-- For the relative coefficient skeleton the characteristic simplex meets the
preceding skeleton along its full standard boundary. -/
theorem attachmentCoefficient_cell_boundary {r d : ℕ}
    (cell : SSet.relativeCellComplexOfMono.Cell (attachmentCoefficientBoundary b r).ι d) :
    (SSet.skeletonOfMono (attachmentCoefficientBoundary b r).ι d).preimage cell.map = ∂Δ[d] :=
  cell.preimage_map

end Coefficients

section Attachment

variable {K L : SSet.{u}} {c : C} {G P : SimplicialPresheafDiagram C}
  {b : K ⟶ L} {a : (freeAt c).obj K ⟶ G}
  {j : (freeAt c).obj L ⟶ P} {i : G ⟶ P}

/-- An enriched generating pushout evaluated at an object and a simplicial degree. -/
theorem attachment_isPushout_at (sq : IsPushout ((freeAt c).map b) a j i)
    (x : C) (n : SimplexCategoryᵒᵖ) :
    IsPushout ((component ((freeAt c).map b) x).app n) ((component a x).app n)
      ((component j x).app n) ((component i x).app n) := by
  let : PreservesColimitsOfShape
      (ULiftHom (ULift.{u} WalkingSpan)) (valueFunctor x) :=
    preservesColimitsOfShape_valueFunctor x
  let := preservesColimitsOfShape_of_equiv
    (ULiftHomULiftCategory.equiv.{u, u} WalkingSpan).symm (valueFunctor x)
  exact Functor.map_isPushout ((CategoryTheory.evaluation _ (Type u)).obj n)
    (Functor.map_isPushout (valueFunctor x) sq)


variable (sq : IsPushout ((freeAt c).map b) a j i)
  (hb : ∀ n, Function.Injective (b.app n))

abbrev NewLabel (b : K ⟶ L) (n : SimplexCategoryᵒᵖ) :=
  {k : L.obj n // k ∉ Set.range (b.app n)}

/-- The evaluated generating attachment, with its two actual inclusions. -/
@[no_expose] def attachmentSplit (x : C) (n : SimplexCategoryᵒᵖ) :
    (G.presheaf.value x).obj n ⊕ (NewLabel b n × H x c n) ≃ (P.presheaf.value x).obj n := by
  let t := (component ((freeAt c).map b) x).app n
  have ht (z : L.obj n × H x c n) : z ∈ Set.range t ↔ z.1 ∈ Set.range (b.app n) := by
    constructor
    · rintro ⟨⟨k, h⟩, hz⟩
      rw [show t (k, h) = (b.app n k, h) from freeAt_component c x b n k h] at hz
      exact ⟨k, congrArg Prod.fst hz⟩
    · rintro ⟨k, hk⟩
      refine ⟨(k, z.2), ?_⟩
      rw [show t (k, z.2) = (b.app n k, z.2) from freeAt_component c x b n k z.2]
      exact Prod.ext hk rfl
  let e : NewLabel b n × H x c n ≃ {z // z ∉ Set.range t} :=
    { toFun := fun z ↦ ⟨(z.1.val, z.2), fun h ↦ z.1.property ((ht _).1 h)⟩
      invFun := fun z ↦ (⟨z.val.1, fun h ↦ z.property ((ht _).2 h)⟩, z.val.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine (Equiv.sumCongr (Equiv.refl _) e).trans
    (typePushoutSplit (attachment_isPushout_at sq x n) ?_)
  rintro ⟨k, h⟩ ⟨k', h'⟩ eq
  rw [freeAt_component, freeAt_component] at eq
  exact Prod.ext (hb n (congrArg Prod.fst eq)) (congrArg (fun z : L.obj n × H x c n ↦ z.2) eq)

@[simp]
theorem attachmentSplit_old (x : C) (n : SimplexCategoryᵒᵖ) (v : (G.presheaf.value x).obj n) :
    attachmentSplit sq hb x n (Sum.inl v) = (component i x).app n v := by
  unfold attachmentSplit typePushoutSplit
  rfl

@[simp]
theorem attachmentSplit_new (x : C) (n : SimplexCategoryᵒᵖ)
    (k : NewLabel b n) (h : H x c n) :
    attachmentSplit sq hb x n (Sum.inr (k, h)) = (component j x).app n (k.val, h) := by
  unfold attachmentSplit typePushoutSplit
  rfl

/-- A new coordinate remembers the simplex of the coefficient, independently of
its enriched mapping simplex. -/
def attachmentLabel {x : C} {n : SimplexCategoryᵒᵖ} (v : (P.presheaf.value x).obj n) :
    Option (L.obj n) :=
  ((attachmentSplit sq hb x n).symm v).elim (fun _ ↦ none) (fun z ↦ some z.1.val)

@[simp]
theorem attachmentLabel_old {x : C} {n : SimplexCategoryᵒᵖ} (v : (G.presheaf.value x).obj n) :
    attachmentLabel sq hb ((component i x).app n v) = none := by
  rw [← attachmentSplit_old sq hb x n v, attachmentLabel, Equiv.symm_apply_apply]
  rfl

@[simp]
theorem attachmentLabel_new {x : C} {n : SimplexCategoryᵒᵖ}
    (k : NewLabel b n) (h : H x c n) :
    attachmentLabel sq hb ((component j x).app n (k.val, h)) = some k.val := by
  rw [← attachmentSplit_new sq hb x n k h, attachmentLabel, Equiv.symm_apply_apply]
  rfl

private theorem attachmentLabel_coefficient {x : C} {n : SimplexCategoryᵒᵖ}
    (l : L.obj n) (h : H x c n) : attachmentLabel sq hb ((component j x).app n (l, h)) =
      @ite _ (l ∈ Set.range (b.app n)) (Classical.propDecidable _) none (some l) := by
  classical
  split_ifs with hl
  · obtain ⟨k, rfl⟩ := hl
    rw [← freeAt_component c x b n k h]
    have he := congrArg (fun z ↦ component z x) sq.w
    rw [component_comp, component_comp] at he
    rw [show (component j x).app n ((component ((freeAt c).map b) x).app n (k, h)) =
      (component i x).app n ((component a x).app n (k, h)) from congrArg (fun z ↦ z.app n (k, h)) he]
    exact attachmentLabel_old sq hb _
  · exact attachmentLabel_new sq hb ⟨l, hl⟩ h

theorem attachmentLabel_act {x y : C} {n : SimplexCategoryᵒᵖ}
    (f : H x y n) (v : (P.presheaf.value y).obj n) :
    attachmentLabel sq hb (act P f v) = attachmentLabel sq hb v := by
  obtain ⟨z, rfl⟩ := (attachmentSplit sq hb y n).surjective v
  rcases z with g | ⟨k, h⟩
  · rw [attachmentSplit_old, ← component_act i f g, attachmentLabel_old, attachmentLabel_old]
  · rw [attachmentSplit_new, ← component_act j f (k.val, h), freeAt_act,
      attachmentLabel_new, attachmentLabel_new]

/-- Simplicial restriction either retains the image of a new label or lands in
the old summand. An old coordinate remains old. -/
theorem attachmentLabel_map {x : C} {m n : SimplexCategoryᵒᵖ}
    (d : m ⟶ n) (v : (P.presheaf.value x).obj m) :
    ∀ k, attachmentLabel sq hb ((P.presheaf.value x).map d v) = some k →
      ∃ l, attachmentLabel sq hb v = some l ∧ L.map d l = k := by
  obtain ⟨z, rfl⟩ := (attachmentSplit sq hb x m).surjective v
  rcases z with g | ⟨l, h⟩
  · rw [attachmentSplit_old, ← (component i x).naturality_apply, attachmentLabel_old]
    simp
  · rw [attachmentSplit_new, ← (component j x).naturality_apply, attachmentLabel_new]
    let hd := (x ⟶[SSet.{u}] c).map d h
    change ∀ k, attachmentLabel sq hb ((component j x).app n (L.map d l.val, hd)) = some k → _
    by_cases hn : L.map d l.val ∈ Set.range (b.app n)
    · obtain ⟨l₀, hl₀⟩ := hn
      have hw := congrArg (fun z ↦ component z x) sq.w
      rw [component_comp, component_comp] at hw
      have hw' := congrArg (fun z : ((freeAt c).obj K).presheaf.value x ⟶
          P.presheaf.value x ↦ z.app n (l₀, hd)) hw
      change (component j x).app n ((component ((freeAt c).map b) x).app n (l₀, hd)) =
        (component i x).app n ((component a x).app n (l₀, hd)) at hw'
      rw [freeAt_component] at hw'
      rw [← hl₀, hw', attachmentLabel_old]
      simp
    · have he := attachmentLabel_new sq hb (x := x) ⟨L.map d l.val, hn⟩ hd
      rw [he]
      intro k hk
      exact ⟨l.val, rfl, Option.some.inj hk⟩

/-- Decode a coordinate with an old value or a tag in an ordered coefficient list. -/
def orderedAttachmentCoordinate {r : ℕ} {x : C} {n : SimplexCategoryᵒᵖ}
    (l : Fin r → L.obj n) : (G.presheaf.value x).obj n ⊕ (Fin r × H x c n) →
      (P.presheaf.value x).obj n :=
  Sum.elim ((component i x).app n) (fun z ↦ (component j x).app n (l z.1, z.2))

theorem orderedAttachmentCoordinate_perm {r : ℕ} {x : C} {n : SimplexCategoryᵒᵖ}
    (l : Fin r → L.obj n) (e : Equiv.Perm (Fin r))
    (v : (G.presheaf.value x).obj n ⊕ (Fin r × H x c n)) :
    orderedAttachmentCoordinate (i := i) (j := j) (l ∘ e) v =
      orderedAttachmentCoordinate (i := i) (j := j) l (v.map id (Prod.map e id)) := by
  cases v <;> rfl

theorem orderedAttachmentCoordinate_map {r : ℕ} {x : C} {m n : SimplexCategoryᵒᵖ}
    (d : m ⟶ n) (l : Fin r → L.obj m)
    (v : (G.presheaf.value x).obj m ⊕ (Fin r × H x c m)) :
    (P.presheaf.value x).map d (orderedAttachmentCoordinate (i := i) (j := j) l v) =
      orderedAttachmentCoordinate (i := i) (j := j) (L.map d ∘ l)
        (v.map ((G.presheaf.value x).map d) (Prod.map id ((x ⟶[SSet.{u}] c).map d))) := by
  rcases v with v | ⟨p, h⟩
  · exact ((component i x).naturality_apply d v).symm
  · let z : (((freeAt c).obj L).presheaf.value x).obj m := (l p, h)
    exact ((component j x).naturality_apply d z).symm

theorem orderedAttachmentCoordinate_act {r : ℕ} {x y : C} {n : SimplexCategoryᵒᵖ}
    (f : H x y n) (l : Fin r → L.obj n)
    (v : (G.presheaf.value y).obj n ⊕ (Fin r × H y c n)) :
    act P f (orderedAttachmentCoordinate (i := i) (j := j) l v) =
      orderedAttachmentCoordinate (i := i) (j := j) l
        (v.map (act G f) (Prod.map id (comp f))) := by
  rcases v with v | ⟨p, h⟩
  · exact (component_act i f v).symm
  · have he := (component_act j f (l p, h)).symm
    rw [freeAt_act] at he
    exact he

include sq hb in
/-- On a distinct fresh list, the tagged coordinate is unique whenever it exists. -/
theorem orderedAttachmentCoordinate_injective {r : ℕ} {x : C} {n : SimplexCategoryᵒᵖ}
    {l : Fin r → L.obj n} (hl : Function.Injective l) (hf : ∀ p, l p ∉ Set.range (b.app n)) :
    Function.Injective (orderedAttachmentCoordinate (i := i) (j := j) (x := x) l) := by
  let e : Fin r ↪ NewLabel b n := ⟨fun p ↦ ⟨l p, hf p⟩, fun p q h ↦ hl (congrArg Subtype.val h)⟩
  let f : (G.presheaf.value x).obj n ⊕ (Fin r × H x c n) →
      (G.presheaf.value x).obj n ⊕ (NewLabel b n × H x c n) := Sum.map id (Prod.map e id)
  have h (v : (G.presheaf.value x).obj n ⊕ (Fin r × H x c n)) :
      attachmentSplit sq hb x n (f v) = orderedAttachmentCoordinate (i := i) (j := j) l v := by
    rcases v with v | ⟨p, h⟩
    · exact attachmentSplit_old sq hb x n v
    · exact attachmentSplit_new sq hb x n (e p) h
  intro v w h'
  apply Function.Injective.sumMap Function.injective_id
    (Function.Injective.prodMap e.injective Function.injective_id)
  exact (attachmentSplit sq hb x n).injective ((h v).trans (h'.trans (h w).symm))

/-- Every coordinate whose fresh label belongs to the list has a tagged representative. -/
theorem orderedAttachmentCoordinate_exists {r : ℕ} {x : C} {n : SimplexCategoryᵒᵖ}
    {l : Fin r → L.obj n} (v : (P.presheaf.value x).obj n)
    (hv : ∀ z, attachmentLabel sq hb v = some z → ∃ p, l p = z) :
    ∃ w, orderedAttachmentCoordinate (i := i) (j := j) l w = v := by
  obtain ⟨g | ⟨z, f⟩, hg⟩ := (attachmentSplit sq hb x n).surjective v
  · exact ⟨Sum.inl g, (attachmentSplit_old sq hb x n g).symm.trans hg⟩
  · obtain ⟨p, hp⟩ := hv z.val (by rw [← hg, attachmentSplit_new, attachmentLabel_new])
    refine ⟨Sum.inr (p, f), ?_⟩
    change (component j x).app n (l p, f) = _
    rw [hp, ← attachmentSplit_new sq hb x n z f]
    exact hg

/-- The finite set of distinct new coefficient simplices of a tuple. -/
def newLabels (X : Family.NonemptyFamily C) (n : SimplexCategoryᵒᵖ)
    (v : ∀ p : Fin X.val.size, (P.presheaf.value (X.val.obj p)).obj n) : Finset (L.obj n) := by
  classical
  exact Finset.univ.biUnion (fun p ↦ (attachmentLabel sq hb (v p)).toFinset)

@[simp]
theorem mem_newLabels {X : Family.NonemptyFamily C} {n : SimplexCategoryᵒᵖ}
    {v : ∀ p : Fin X.val.size, (P.presheaf.value (X.val.obj p)).obj n} {k : L.obj n} :
    k ∈ newLabels sq hb X n v ↔ ∃ p, attachmentLabel sq hb (v p) = some k := by
  classical
  simp [newLabels]

/-- Appending at least one fresh position permits an empty old family. -/
def attachmentFamily (Y : Family C) (c : C) (r : ℕ) (hr : 0 < r) : Family.NonemptyFamily C :=
  ⟨⟨Y.size + r, Sum.elim Y.obj (fun _ ↦ c) ∘ finSumFinEquiv.symm⟩, Nat.zero_lt_of_lt (by omega : 0 < Y.size + r)⟩

private def attachmentEntry (Y : Family C) {r : ℕ} {n : SimplexCategoryᵒᵖ}
    (w : ∀ q : Fin Y.size, (G.presheaf.value (Y.obj q)).obj n) (l : Fin r → L.obj n) :
    ∀ q : Fin Y.size ⊕ Fin r, (P.presheaf.value (Sum.elim Y.obj (fun _ ↦ c) q)).obj n :=
  Sum.rec (fun q ↦ (component i (Y.obj q)).app n (w q))
    (fun q ↦ (component j c).app n (l q, identity c n))

/-- Old coordinates come from the actual old inclusion. Each appended coordinate
is the corresponding coefficient simplex at the identity mapping simplex. -/
@[no_expose] def attachmentEntries (Y : Family C) {r : ℕ} (hr : 0 < r) {n : SimplexCategoryᵒᵖ}
    (w : ∀ q : Fin Y.size, (G.presheaf.value (Y.obj q)).obj n) (l : Fin r → L.obj n) :
    ∀ q : Fin (Y.size + r), (P.presheaf.value ((attachmentFamily Y c r hr).val.obj q)).obj n :=
  fun q ↦ attachmentEntry (i := i) (j := j) Y w l (finSumFinEquiv.symm q)

/-- After any surjective envelope action, an attachment has precisely the fresh
labels of the unordered coefficient list. -/
theorem newLabels_attachmentEntries {X : Family.NonemptyFamily C} {Y : Family C}
    {r : ℕ} (hr : 0 < r) {n : SimplexCategoryᵒᵖ}
    (w : ∀ q : Fin Y.size, (G.presheaf.value (Y.obj q)).obj n) (l : Fin r → L.obj n)
    (f : Family.SurjArrow X (attachmentFamily Y c r hr) n) :
    newLabels sq hb X n (fun p ↦ act P (f.val.hom p)
      (attachmentEntries (i := i) (j := j) Y hr w l (f.val.index p))) =
      freshSupport b (unorderedCoefficients l) := by
  classical
  have h (q : Fin Y.size ⊕ Fin r) (z : L.obj n) :
      attachmentLabel sq hb (attachmentEntry (i := i) (j := j) Y w l q) = some z ↔
        ∃ a : Fin r, q = Sum.inr a ∧ l a = z ∧ z ∉ Set.range (b.app n) := by
    rcases q with q | q
    · simp [attachmentEntry, attachmentLabel_old]
    · simp only [attachmentEntry, Sum.inr.injEq, exists_eq_left']
      rw [attachmentLabel_coefficient sq hb (l q) (identity c n)]
      split_ifs with h
      · simp only [false_iff, not_and, not_not]
        rintro rfl
        exact h
      · simp only [Option.some.injEq]
        exact ⟨fun e ↦ ⟨e, e ▸ h⟩, And.left⟩
  ext z
  simp only [mem_newLabels, attachmentLabel_act, mem_freshSupport, mem_unorderedCoefficients]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨a, _, ha, hn⟩ := (h (finSumFinEquiv.symm _) _).mp hp
    exact ⟨⟨a, ha⟩, hn⟩
  · rintro ⟨⟨a, ha⟩, hn⟩
    obtain ⟨p, hp⟩ := f.property (finSumFinEquiv (Sum.inr a))
    exact ⟨p, (h (finSumFinEquiv.symm (f.val.index p)) _).mpr
      ⟨a, by rw [hp, Equiv.symm_apply_apply], ha, hn⟩⟩

/-- The mixed attachment lands in the preceding stage exactly on the coefficient boundary. -/
theorem attachmentEntries_mem_previous_iff {X : Family.NonemptyFamily C} {Y : Family C}
    (k : ℕ) {n : SimplexCategoryᵒᵖ}
    (w : ∀ q : Fin Y.size, (G.presheaf.value (Y.obj q)).obj n) (l : Fin (k + 1) → L.obj n)
    (f : Family.SurjArrow X (attachmentFamily Y c (k + 1) (Nat.succ_pos k)) n) :
    (newLabels sq hb X n (fun p ↦ act P (f.val.hom p)
      (attachmentEntries (i := i) (j := j) Y (Nat.succ_pos k) w l (f.val.index p)))).card ≤ k ↔
      unorderedCoefficients l ∈ (attachmentCoefficientBoundary b (k + 1)).obj n := by
  rw [newLabels_attachmentEntries sq hb]
  exact Nat.lt_succ_iff.symm

/-- An envelope action preserves the set of new labels, using the
surjectivity of the index map for the reverse inclusion. -/
theorem newLabels_act {X Y : Family.NonemptyFamily C} {n : SimplexCategoryᵒᵖ}
    (f : Family.SurjArrow X Y n) (v : ∀ p : Fin Y.val.size, (P.presheaf.value (Y.val.obj p)).obj n) :
    newLabels sq hb X n
      ((extensionValueIso P X).hom.app n (act (E P) f ((extensionValueIso P Y).inv.app n v))) =
    newLabels sq hb Y n v := by
  ext k
  simp only [mem_newLabels, E_act, attachmentLabel_act]
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨f.val.index p, hp⟩, fun ⟨p, hp⟩ ↦ by
    obtain ⟨q, rfl⟩ := f.property p
    exact ⟨q, hp⟩⟩

/-- The index of a simplex can only decrease under simplicial restriction. -/
theorem newLabels_card_map {X : Family.NonemptyFamily C} {m n : SimplexCategoryᵒᵖ}
    (d : m ⟶ n) (v : ∀ p : Fin X.val.size, (P.presheaf.value (X.val.obj p)).obj m) :
    (newLabels sq hb X n (fun p ↦ (P.presheaf.value (X.val.obj p)).map d (v p))).card ≤
      (newLabels sq hb X m v).card := by
  classical
  refine (Finset.card_le_card (t := (newLabels sq hb X m v).image (L.map d)) ?_).trans
    Finset.card_image_le
  intro k hk
  obtain ⟨p, hp⟩ := (mem_newLabels sq hb).mp hk
  obtain ⟨l, hl, rfl⟩ := attachmentLabel_map sq hb d (v p) k hp
  exact Finset.mem_image_of_mem _ ((mem_newLabels sq hb).mpr ⟨p, hl⟩)

private theorem newLabels_fresh {X : Family.NonemptyFamily C} {n : SimplexCategoryᵒᵖ}
    {v : ∀ p : Fin X.val.size, (P.presheaf.value (X.val.obj p)).obj n}
    {l : L.obj n} (hl : l ∈ newLabels sq hb X n v) : l ∉ Set.range (b.app n) := by
  obtain ⟨p, hp⟩ := (mem_newLabels sq hb).mp hl
  obtain ⟨g | ⟨z, f⟩, hg⟩ := (attachmentSplit sq hb (X.val.obj p) n).surjective (v p)
  · rw [← hg, attachmentSplit_old, attachmentLabel_old] at hp
    cases hp
  · rw [← hg, attachmentSplit_new, attachmentLabel_new] at hp
    exact Option.some.inj hp ▸ z.property

/-- The degreewise unordered coefficient simplex of a tuple on the exact `r`-label stratum. -/
def tupleCoefficients {X : Family.NonemptyFamily C} {n : SimplexCategoryᵒᵖ}
    {v : ∀ p : Fin X.val.size, (P.presheaf.value (X.val.obj p)).obj n}
    {r : ℕ} (hv : (newLabels sq hb X n v).card = r) : Sym (L.obj n) r :=
  ⟨(newLabels sq hb X n v).val, hv⟩

theorem tupleCoefficients_notMem_boundary {X : Family.NonemptyFamily C} {n : SimplexCategoryᵒᵖ}
    {v : ∀ p : Fin X.val.size, (P.presheaf.value (X.val.obj p)).obj n}
    {r : ℕ} (hv : (newLabels sq hb X n v).card = r) :
    tupleCoefficients sq hb hv ∉ (attachmentCoefficientBoundary b r).obj n :=
  (notMem_attachmentCoefficientBoundary_iff b _).2 ⟨(newLabels sq hb X n v).nodup,
    fun _ h ↦ newLabels_fresh sq hb h⟩

/-- Restriction on the exact stratum applies the simplicial operator to each
coefficient. Remaining on this stratum precludes a collision or loss of a label. -/
theorem tupleCoefficients_map {X : Family.NonemptyFamily C} {m n : SimplexCategoryᵒᵖ}
    (d : m ⟶ n) (v : ∀ p : Fin X.val.size, (P.presheaf.value (X.val.obj p)).obj m)
    {r : ℕ} (hm : (newLabels sq hb X m v).card = r)
    (hn : (newLabels sq hb X n (fun p ↦ (P.presheaf.value (X.val.obj p)).map d (v p))).card = r) :
    tupleCoefficients sq hb hn = Sym.map (L.map d) (tupleCoefficients sq hb hm) := by
  classical
  let A := newLabels sq hb X m v
  let B := newLabels sq hb X n (fun p ↦ (P.presheaf.value (X.val.obj p)).map d (v p))
  have hsub : B ⊆ A.image (L.map d) := by
    intro z hz
    obtain ⟨p, hp⟩ := (mem_newLabels sq hb).mp hz
    obtain ⟨l, hl, rfl⟩ := attachmentLabel_map sq hb d (v p) z hp
    exact Finset.mem_image_of_mem _ ((mem_newLabels sq hb).mpr ⟨p, hl⟩)
  have hcard : (A.image (L.map d)).card = A.card :=
    le_antisymm Finset.card_image_le (hm.symm ▸ hn ▸ Finset.card_le_card hsub)
  have hB := Finset.eq_of_subset_of_card_le hsub (hcard.trans (hm.trans hn.symm)).le
  apply Subtype.ext
  change B.val = A.val.map (L.map d)
  apply (B.nodup.ext (A.nodup.map_on (Finset.card_image_iff.mp hcard))).2
  intro z
  change z ∈ B ↔ z ∈ A.val.map (L.map d)
  rw [hB, Finset.mem_image, Multiset.mem_map]
  rfl



/-- Stage zero consists of exactly the tuples from the original diagram. -/
theorem newLabels_eq_empty_iff {X : Family.NonemptyFamily C} {n : SimplexCategoryᵒᵖ}
    (v : ∀ p : Fin X.val.size, (P.presheaf.value (X.val.obj p)).obj n) :
    newLabels sq hb X n v = ∅ ↔
      ∃ w : ∀ p : Fin X.val.size, (G.presheaf.value (X.val.obj p)).obj n,
        ∀ p, (component i (X.val.obj p)).app n (w p) = v p := by
  constructor
  · intro hv
    have old (p : Fin X.val.size) : ∃ w, (component i (X.val.obj p)).app n w = v p := by
      obtain ⟨g | ⟨k, h⟩, hg⟩ := (attachmentSplit sq hb (X.val.obj p) n).surjective (v p)
      · exact ⟨g, (attachmentSplit_old sq hb _ _ g).symm.trans hg⟩
      · exfalso
        have hm : k.val ∈ newLabels sq hb X n v :=
          (mem_newLabels sq hb).mpr ⟨p, by rw [← hg, attachmentSplit_new, attachmentLabel_new]⟩
        rw [hv] at hm
        exact Finset.notMem_empty _ hm
    choose w hw using old
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk
    obtain ⟨p, hp⟩ := (mem_newLabels sq hb).mp hk
    rw [← hw p, attachmentLabel_old] at hp
    cases hp

/-- The `k`-th stage of the new-label filtration at an envelope object. -/
def filtrationValue (k : ℕ) (X : Family.NonemptyFamily C) : SSet.{u} where
  obj n := {v : ∀ p : Fin X.val.size, (P.presheaf.value (X.val.obj p)).obj n //
    (newLabels sq hb X n v).card ≤ k}
  map d := ↾fun v ↦ ⟨_, (newLabels_card_map sq hb d v.val).trans v.property⟩
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro v
    apply Subtype.ext
    exact funext fun p ↦ Functor.map_id_apply (P.presheaf.value (X.val.obj p)) n (v.val p)
  map_comp d e := by
    apply ConcreteCategory.hom_ext
    intro v
    apply Subtype.ext
    exact funext fun p ↦ Functor.map_comp_apply (P.presheaf.value (X.val.obj p)) d e (v.val p)

theorem newLabels_reindex {X Y : Family.NonemptyFamily C} {n : SimplexCategoryᵒᵖ}
    (f : Family.SurjArrow X Y n) (v : ∀ p : Fin Y.val.size, (P.presheaf.value (Y.val.obj p)).obj n) :
    newLabels sq hb X n (fun p ↦ act P (f.val.hom p) (v (f.val.index p))) =
      newLabels sq hb Y n v := by
  have he : (fun p ↦ act P (f.val.hom p) (v (f.val.index p))) =
      (extensionValueIso P X).hom.app n (act (E P) f ((extensionValueIso P Y).inv.app n v)) :=
    funext fun p ↦ (E_act P f v p).symm
  rw [he, newLabels_act]

theorem tupleCoefficients_act {X Y : Family.NonemptyFamily C} {n : SimplexCategoryᵒᵖ}
    (f : Family.SurjArrow X Y n) (v : ∀ p : Fin Y.val.size, (P.presheaf.value (Y.val.obj p)).obj n)
    {r : ℕ} (hv : (newLabels sq hb Y n v).card = r) :
    tupleCoefficients sq hb ((congrArg Finset.card (newLabels_reindex sq hb f v)).trans hv) =
      tupleCoefficients sq hb hv :=
  Subtype.ext (congrArg Finset.val (newLabels_reindex sq hb f v))

private def filtrationAction (k : ℕ) (X Y : Family.NonemptyFamily C) :
    Family.surjMapping X Y ⊗ filtrationValue sq hb k Y ⟶ filtrationValue sq hb k X where
  app n := ↾fun ⟨f, v⟩ ↦
    ⟨fun p ↦ act P (f.val.hom p) (v.val (f.val.index p)), by
      rw [newLabels_reindex sq hb f v.val]
      exact v.property⟩
  naturality m n d := by
    apply ConcreteCategory.hom_ext
    rintro ⟨f, v⟩
    apply Subtype.ext
    funext p
    exact (act_map P d (f.val.hom p) (v.val (f.val.index p))).symm

/-- The stage of the filtration as an enriched diagram on the original envelope. -/
@[no_expose] def filtration (k : ℕ) : SimplicialPresheafDiagram (Family.envelopeNonempty C) :=
  ⟨SimplicialPresheaf.ofAction (filtrationValue sq hb k) (filtrationAction sq hb k)
    (fun X ↦ by
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      intro v
      apply Subtype.ext
      exact funext fun p ↦ act_id P (X.val.obj p) (v.val p))
    (fun X Y Z ↦ by
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      rintro ⟨f, g, v⟩
      apply Subtype.ext
      exact funext fun p ↦ act_comp P (f.val.hom p) (g.val.hom (f.val.index p))
        (v.val (g.val.index (f.val.index p))))⟩

/-- A coefficient subcomplex cuts down the exact `k+1`-label stratum, with
all of stage `k` included. -/
def coefficientStage (k : ℕ) (A : (attachmentCoefficients (L := L) (k + 1)).Subcomplex)
    (X : Family.NonemptyFamily C) : (filtrationValue sq hb (k + 1) X).Subcomplex where
  obj n := {v | (newLabels sq hb X n v.val).card ≤ k ∨
    ∃ hv : (newLabels sq hb X n v.val).card = k + 1, tupleCoefficients sq hb hv ∈ A.obj n}
  map {m n} d := by
    intro v hv
    change _ ≤ k ∨ ∃ _, _ at hv
    rcases hv with h | ⟨h, hA⟩
    · exact Or.inl ((newLabels_card_map sq hb d v.val).trans h)
    · by_cases h' : (newLabels sq hb X n (fun p ↦ (P.presheaf.value (X.val.obj p)).map d (v.val p))).card ≤ k
      · exact Or.inl h'
      · have hn := le_antisymm ((newLabels_card_map sq hb d v.val).trans h.le) (Nat.lt_of_not_ge h')
        refine Or.inr ⟨hn, ?_⟩
        exact (tupleCoefficients_map sq hb d v.val h hn).symm ▸ A.map d hA

private theorem coefficientStage_closed (k : ℕ) (A : (attachmentCoefficients (L := L) (k + 1)).Subcomplex)
    {X Y : Family.NonemptyFamily C} {n : SimplexCategoryᵒᵖ} (f : Family.SurjArrow X Y n)
    (v : (filtrationValue sq hb (k + 1) Y).obj n)
    (hv : v ∈ (coefficientStage sq hb k A Y).obj n) :
    (filtrationAction sq hb (k + 1) X Y).app n (f, v) ∈ (coefficientStage sq hb k A X).obj n := by
  change _ ≤ k ∨ ∃ _, _ at hv
  rcases hv with h | ⟨h, hA⟩
  · refine Or.inl ?_
    change (newLabels sq hb X n (fun p ↦ act P (f.val.hom p) (v.val (f.val.index p)))).card ≤ k
    rwa [newLabels_reindex sq hb f v.val]
  · have he := tupleCoefficients_act sq hb f v.val h
    exact Or.inr ⟨_, he.symm ▸ hA⟩

private def coefficientStageAction (k : ℕ)
    (A : (attachmentCoefficients (L := L) (k + 1)).Subcomplex) (X Y : Family.NonemptyFamily C) :
    Family.surjMapping X Y ⊗ (coefficientStage sq hb k A Y : SSet.{u}) ⟶
      (coefficientStage sq hb k A X : SSet.{u}) :=
  SSet.Subcomplex.lift
    ((Family.surjMapping X Y ◁ (coefficientStage sq hb k A Y).ι) ≫
      filtrationAction sq hb (k + 1) X Y) (by
    rintro n _ ⟨⟨f, v⟩, rfl⟩
    exact coefficientStage_closed sq hb k A f v.val v.property)

/-- The coefficient subcomplex determines an enriched subdiagram of the successor stage. -/
@[no_expose] def coefficientStageDiagram (k : ℕ)
    (A : (attachmentCoefficients (L := L) (k + 1)).Subcomplex) :
    SimplicialPresheafDiagram (Family.envelopeNonempty C) :=
  ⟨SimplicialPresheaf.ofAction (fun X ↦ coefficientStage sq hb k A X : _ → SSet.{u})
    (coefficientStageAction sq hb k A)
    (fun X ↦ by
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      intro v
      apply Subtype.ext
      apply Subtype.ext
      exact funext fun p ↦ act_id P (X.val.obj p) (v.val.val p))
    (fun X Y Z ↦ by
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      rintro ⟨f, g, v⟩
      apply Subtype.ext
      apply Subtype.ext
      exact funext fun p ↦ act_comp P (f.val.hom p) (g.val.hom (f.val.index p))
        (v.val.val (g.val.index (f.val.index p))))⟩

private theorem coefficientStageDiagram_act (k : ℕ)
    (A : (attachmentCoefficients (L := L) (k + 1)).Subcomplex)
    {X Y : Family.NonemptyFamily C} {n : SimplexCategoryᵒᵖ}
    (f : Family.SurjArrow X Y n) (v : (coefficientStage sq hb k A Y : SSet.{u}).obj n)
    (p : Fin X.val.size) :
    ((act (coefficientStageDiagram sq hb k A) f v).val.val) p =
      act P (f.val.hom p) (v.val.val (f.val.index p)) := by
  let z : (Family.surjMapping X Y ⊗ (coefficientStage sq hb k A Y : SSet.{u})).obj n := (f, v)
  have e : (coefficientStageDiagram sq hb k A).presheaf.action X Y = coefficientStageAction sq hb k A X Y := by
    simp only [coefficientStageDiagram, SimplicialPresheaf.ofAction_action]
  exact congrArg (fun a ↦ (a.app n z).val.val p) e

/-- Monotone coefficient subcomplexes give the actual inclusions of the refined stages. -/
@[no_expose] def coefficientStageInclusion (k : ℕ)
    {A B : (attachmentCoefficients (L := L) (k + 1)).Subcomplex} (h : A ≤ B) :
    coefficientStageDiagram sq hb k A ⟶ coefficientStageDiagram sq hb k B :=
  SimplicialPresheaf.Transformation.ofAction
    (fun X ↦ (coefficientStage sq hb k A X).homOfLE (by
      intro n v hv
      change _ ≤ k ∨ ∃ _, _ at hv
      rcases hv with hv | ⟨e, he⟩
      · exact Or.inl hv
      · exact Or.inr ⟨e, h n he⟩))
    (fun X Y ↦ by
      simp only [coefficientStageDiagram, SimplicialPresheaf.ofAction_action]
      rfl)

private theorem tupleCoefficients_eq_of_freshSupport {X : Family.NonemptyFamily C} {n : SimplexCategoryᵒᵖ}
    {v : ∀ p : Fin X.val.size, (P.presheaf.value (X.val.obj p)).obj n}
    {r : ℕ} {s : Sym (L.obj n) r} (h : newLabels sq hb X n v = freshSupport b s)
    (hv : (newLabels sq hb X n v).card = r) :
    tupleCoefficients sq hb hv = s := by
  have hnew : s ∉ (attachmentCoefficientBoundary b r).obj n := by
    change ¬(freshSupport b s).card < r
    rw [← h, hv]
    exact lt_irrefl _
  obtain ⟨hn, hf⟩ := (notMem_attachmentCoefficientBoundary_iff b _).1 hnew
  apply Subtype.ext
  change (newLabels sq hb X n v).val = s.val
  rw [h]
  apply ((freshSupport b s).nodup.ext hn).2
  intro z
  change z ∈ freshSupport b s ↔ z ∈ s
  rw [mem_freshSupport]
  exact ⟨And.left, fun hz ↦ ⟨hz, hf z hz⟩⟩

/-- The refined coefficient substage pulls back along an attachment to the
specified coefficient subcomplex, including when the old family is empty. -/
theorem coefficientStage_mem_iff_of_support {X : Family.NonemptyFamily C} {n : SimplexCategoryᵒᵖ}
    {k : ℕ} {A : (attachmentCoefficients (L := L) (k + 1)).Subcomplex}
    (hA : attachmentCoefficientBoundary b (k + 1) ≤ A)
    (v : (filtrationValue sq hb (k + 1) X).obj n) (s : Sym (L.obj n) (k + 1))
    (hs : newLabels sq hb X n v.val = freshSupport b s) :
    v ∈ (coefficientStage sq hb k A X).obj n ↔ s ∈ A.obj n := by
  constructor
  · rintro (hl | ⟨he, h⟩)
    · apply hA n
      change (freshSupport b s).card < k + 1
      rw [← hs]
      exact Nat.lt_succ_iff.mpr hl
    · exact tupleCoefficients_eq_of_freshSupport sq hb hs he ▸ h
  · intro h
    by_cases hv : (newLabels sq hb X n v.val).card ≤ k
    · exact Or.inl hv
    · have he := le_antisymm v.property (Nat.lt_of_not_ge hv)
      exact Or.inr ⟨he, (tupleCoefficients_eq_of_freshSupport sq hb hs he).symm ▸ h⟩

/-- The inclusion between two stages, acting by the identity on each tuple. -/
@[no_expose] def filtrationInclusion {k l : ℕ} (h : k ≤ l) :
    filtration sq hb k ⟶ filtration sq hb l :=
  SimplicialPresheaf.Transformation.ofAction
    (fun X ↦ {
      app _ := ↾fun v ↦ ⟨v.val, v.property.trans h⟩
      naturality _ _ _ := rfl }) (fun X Y ↦ by
    simp only [filtration, SimplicialPresheaf.ofAction_action]
    rfl)

/-- Every stage maps to the literal extension of the attached diagram. -/
@[no_expose] def filtrationToExtension (k : ℕ) : filtration sq hb k ⟶ E P :=
  SimplicialPresheaf.Transformation.ofAction
    (fun X ↦ ({
      app _ := ↾Subtype.val
      naturality _ _ _ := rfl } : filtrationValue sq hb k X ⟶ _) ≫
      (extensionValueIso P X).inv) (fun X Y ↦ by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨f, v⟩
    simp only [filtration, SimplicialPresheaf.ofAction_action]
    change _ = act (E P) f v.val
    apply funext
    intro p
    exact (E_act P f v.val p).symm)


private theorem filtrationInclusion_value {k l : ℕ} (h : k ≤ l) (X : Family.NonemptyFamily C)
    (n : SimplexCategoryᵒᵖ) (v : (filtrationValue sq hb k X).obj n) :
    (component (filtrationInclusion sq hb h) X).app n v =
      (⟨v.val, v.property.trans h⟩ : (filtrationValue sq hb l X).obj n) := by
  rw [filtrationInclusion, component, SimplicialPresheaf.Transformation.mapValue_ofAction]
  rfl

private theorem filtrationToExtension_value (k : ℕ) (X : Family.NonemptyFamily C)
    (n : SimplexCategoryᵒᵖ) (v : (filtrationValue sq hb k X).obj n) :
    (component (filtrationToExtension sq hb k) X).app n v = (extensionValueIso P X).inv.app n v.val := by
  rw [filtrationToExtension, component, SimplicialPresheaf.Transformation.mapValue_ofAction]
  rfl

private theorem filtrationToExtension_injective (k : ℕ) (X : Family.NonemptyFamily C)
    (n : SimplexCategoryᵒᵖ) : Function.Injective ((component (filtrationToExtension sq hb k) X).app n) := by
  intro v w h
  rw [filtrationToExtension_value, filtrationToExtension_value] at h
  exact Subtype.ext (((isIso_iff_bijective ((extensionValueIso P X).inv.app n)).mp inferInstance).1 h)

private def oldTuple (X : Family.NonemptyFamily C) (n : SimplexCategoryᵒᵖ)
    (v : ((E G).presheaf.value X).obj n) : (filtrationValue sq hb 0 X).obj n :=
  ⟨fun p ↦ (component i (X.val.obj p)).app n ((extensionValueIso G X).hom.app n v p), by
    rw [(newLabels_eq_empty_iff sq hb _).2 ⟨(extensionValueIso G X).hom.app n v, fun _ ↦ rfl⟩]
    simp⟩

private theorem oldTuple_over (X : Family.NonemptyFamily C) (n : SimplexCategoryᵒᵖ)
    (v : ((E G).presheaf.value X).obj n) :
    (component (filtrationToExtension sq hb 0) X).app n (oldTuple sq hb X n v) =
      (component (extension.map i) X).app n v := by
  obtain ⟨v, rfl⟩ := ((isIso_iff_bijective ((extensionValueIso G X).inv.app n)).mp inferInstance).2 v
  apply ((isIso_iff_bijective ((extensionValueIso P X).hom.app n)).mp inferInstance).1
  funext p
  rw [filtrationToExtension_value, Iso.inv_hom_id_app_apply, extension_component]
  dsimp only [oldTuple]
  rw [Iso.inv_hom_id_app_apply]

private def extensionToFiltrationZero : E G ⟶ filtration sq hb 0 :=
  SimplicialPresheaf.Transformation.ofAction (fun X ↦ {
    app n := ↾oldTuple sq hb X n
    naturality m n d := by
      apply ConcreteCategory.hom_ext
      intro w
      change oldTuple sq hb X n (((E G).presheaf.value X).map d w) =
        (filtrationValue sq hb 0 X).map d (oldTuple sq hb X m w)
      apply filtrationToExtension_injective sq hb 0 X n
      have he := (component (filtrationToExtension sq hb 0) X).naturality_apply d (oldTuple sq hb X m w)
      exact (oldTuple_over sq hb X n _).trans
        (((component (extension.map i) X).naturality_apply d w).trans
          ((congrArg (((E P).presheaf.value X).map d) (oldTuple_over sq hb X m w).symm).trans he.symm)) }) (fun X Y ↦ by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨h, w⟩
    change oldTuple sq hb X n (act (E G) h w) = act (filtration sq hb 0) h (oldTuple sq hb Y n w)
    apply filtrationToExtension_injective sq hb 0 X n
    rw [oldTuple_over, component_act (filtrationToExtension sq hb 0), oldTuple_over]
    exact component_act (extension.map i) h w)

private theorem isIso_of_component_isIso {B : SmallSimplicialCategory.{u}}
    {M N : SimplicialPresheafDiagram B} (g : M ⟶ N) (hg : ∀ x, IsIso (component g x)) : IsIso g := by
  let f : N ⟶ M := SimplicialPresheaf.Transformation.ofAction (fun x ↦ inv (component g x)) (by
    intro x y
    apply (cancel_mono (component g x)).1
    have hg' : M.presheaf.action x y ≫ component g x =
        (x ⟶[SSet.{u}] y) ◁ component g y ≫ N.presheaf.action x y :=
      SimplicialPresheaf.Transformation.action_naturality g x y
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.assoc,
      hg', ← Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, IsIso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp])
  refine ⟨⟨f, ?_, ?_⟩⟩ <;> apply hom_ext <;> intro x <;>
    simp only [component_comp, component_id, f, component, SimplicialPresheaf.Transformation.mapValue_ofAction,
      IsIso.hom_inv_id, IsIso.inv_hom_id]

private theorem isIso_extensionToFiltrationZero : IsIso (extensionToFiltrationZero sq hb) := by
  apply isIso_of_component_isIso
  intro X
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  apply (isIso_iff_bijective _).2
  have he : Function.Bijective ((extensionValueIso G X).hom.app n) :=
    (isIso_iff_bijective _).mp inferInstance
  rw [extensionToFiltrationZero, component, SimplicialPresheaf.Transformation.mapValue_ofAction]
  change Function.Bijective (oldTuple sq hb X n)
  constructor
  · intro u v h
    apply he.1
    funext p
    apply Sum.inl_injective
    apply (attachmentSplit sq hb (X.val.obj p) n).injective
    rw [attachmentSplit_old, attachmentSplit_old]
    exact congrArg (fun a : (filtrationValue sq hb 0 X).obj n ↦ a.val p) h
  · intro v
    obtain ⟨w, hw⟩ := (newLabels_eq_empty_iff sq hb v.val).1
      (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero v.property))
    obtain ⟨w', rfl⟩ := he.2 w
    exact ⟨w', Subtype.ext (funext hw)⟩

private theorem extensionToFiltrationZero_value (X : Family.NonemptyFamily C) (n : SimplexCategoryᵒᵖ)
    (v : ((E G).presheaf.value X).obj n) :
    (component (extensionToFiltrationZero sq hb) X).app n v = oldTuple sq hb X n v := by
  rw [extensionToFiltrationZero, component, SimplicialPresheaf.Transformation.mapValue_ofAction]
  rfl

/-- Stage zero is the literal extension of the old diagram. -/
@[no_expose] def filtrationZeroIso : E G ≅ filtration sq hb 0 :=
  letI := isIso_extensionToFiltrationZero sq hb
  asIso (extensionToFiltrationZero sq hb)

/-- The original envelope factorization of a simplex in a generating attachment.
Old coordinates each keep their own position. New coordinates share a position
exactly when they carry the same new coefficient simplex. -/
theorem attachment_factors {X : Family.NonemptyFamily C} {n : SimplexCategoryᵒᵖ}
    (v : ∀ p : Fin X.val.size, (P.presheaf.value (X.val.obj p)).obj n) :
    ∃ (Y : Family.NonemptyFamily C) (f : Family.SurjArrow X Y n)
      (w : ∀ q : Fin Y.val.size, (P.presheaf.value (Y.val.obj q)).obj n),
      (∀ p, (extensionValueIso P X).hom.app n
        (act (E P) f ((extensionValueIso P Y).inv.app n w)) p = v p) ∧
      ∀ p q, f.val.index p = f.val.index q ↔
        p = q ∨ ∃ l, attachmentLabel sq hb (v p) = some l ∧
          attachmentLabel sq hb (v q) = some l := by
  classical
  let read (p : Fin X.val.size) := (attachmentSplit sq hb (X.val.obj p) n).symm (v p)
  let key (p : Fin X.val.size) : Fin X.val.size ⊕ L.obj n :=
    (attachmentLabel sq hb (v p)).elim (Sum.inl p) Sum.inr
  let keys := Finset.univ.image key
  let cell (p : Fin X.val.size) : ↥keys := ⟨key p, Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩
  let object : Fin X.val.size ⊕ L.obj n → C := Sum.elim X.val.obj (fun _ ↦ c)
  let gen : ∀ z, (P.presheaf.value (object z)).obj n :=
    fun z ↦ Sum.recOn z v (fun l ↦ (component j c).app n (l, identity c n))
  have lift (p : Fin X.val.size) :
      ∃ h : H (X.val.obj p) (object (key p)) n, act P h (gen (key p)) = v p := by
    have hp := (attachmentSplit sq hb (X.val.obj p) n).apply_symm_apply (v p)
    change attachmentSplit sq hb (X.val.obj p) n (read p) = v p at hp
    rcases hr : read p with g | ⟨l, h⟩
    · have hk : key p = Sum.inl p := by
        change ((read p).elim (fun _ ↦ none) (fun z ↦ some z.1.val)).elim
          (Sum.inl p) Sum.inr = Sum.inl p
        rw [hr]
        rfl
      rw [hk]
      exact ⟨identity _ n, act_id P _ _⟩
    · have hk : key p = Sum.inr l.val := by
        change ((read p).elim (fun _ ↦ none) (fun z ↦ some z.1.val)).elim
          (Sum.inl p) Sum.inr = Sum.inr l.val
        rw [hr]
        rfl
      rw [hk]
      refine ⟨h, ?_⟩
      change act P h ((component j c).app n (l.val, identity c n)) = v p
      rw [← component_act j h (l.val, identity c n), freeAt_act, comp_identity]
      rw [hr, attachmentSplit_new] at hp
      exact hp
  have cell_surjective : Function.Surjective cell := by
    intro z
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp z.property
    exact ⟨p, Subtype.ext hp⟩
  let e := Fintype.equivFin ↥keys
  have pos : 0 < Fintype.card ↥keys := Fintype.card_pos_iff.mpr
    ⟨cell ⟨0, X.property⟩⟩
  let Y : Family.NonemptyFamily C := ⟨⟨_, fun q ↦ object (e.symm q).val⟩, pos⟩
  let index (p : Fin X.val.size) : Fin Y.val.size := e (cell p)
  let w : ∀ q : Fin Y.val.size, (P.presheaf.value (Y.val.obj q)).obj n :=
    fun q ↦ gen (e.symm q).val
  have factor (p : Fin X.val.size) :
      ∃ h : H (X.val.obj p) (Y.val.obj (index p)) n, act P h (w (index p)) = v p := by
    change ∃ h : H (X.val.obj p) (object (e.symm (e (cell p))).val) n,
      act P h (gen (e.symm (e (cell p))).val) = v p
    rw [Equiv.symm_apply_apply]
    exact lift p
  let f : Family.SurjArrow X Y n := ⟨⟨index, fun p ↦ (factor p).choose⟩,
    e.surjective.comp cell_surjective⟩
  refine ⟨Y, f, w, fun p ↦ (E_act P f w p).trans (factor p).choose_spec, ?_⟩
  intro p q
  change e (cell p) = e (cell q) ↔ _
  rw [e.apply_eq_iff_eq, Subtype.ext_iff]
  change key p = key q ↔ _
  by_cases hpq : p = q
  · subst q
    simp
  · cases hp : attachmentLabel sq hb (v p) <;> cases hq : attachmentLabel sq hb (v q) <;>
      simp [key, hpq, hp, hq, eq_comm]

/-- The preceding stage maps to every refined successor stage. -/
@[no_expose] def coefficientStageFromPrevious (k : ℕ)
    (A : (attachmentCoefficients (L := L) (k + 1)).Subcomplex) :
    filtration sq hb k ⟶ coefficientStageDiagram sq hb k A :=
  SimplicialPresheaf.Transformation.ofAction (fun X ↦ {
    app _ := ↾fun v ↦ ⟨⟨v.val, v.property.trans (Nat.le_succ k)⟩, Or.inl v.property⟩
    naturality _ _ _ := rfl }) (fun X Y ↦ by
    simp only [filtration, coefficientStageDiagram, SimplicialPresheaf.ofAction_action]
    rfl)

/-- Every coefficient stage maps to the actual successor stage. -/
@[no_expose] def coefficientStageToSuccessor (k : ℕ)
    (A : (attachmentCoefficients (L := L) (k + 1)).Subcomplex) :
    coefficientStageDiagram sq hb k A ⟶ filtration sq hb (k + 1) :=
  SimplicialPresheaf.Transformation.ofAction (fun X ↦ (coefficientStage sq hb k A X).ι) (fun X Y ↦ by
    simp only [filtration, coefficientStageDiagram, SimplicialPresheaf.ofAction_action]
    rfl)

theorem coefficientStage_comp (k : ℕ) (A : (attachmentCoefficients (L := L) (k + 1)).Subcomplex) :
    coefficientStageFromPrevious sq hb k A ≫ coefficientStageToSuccessor sq hb k A =
      filtrationInclusion sq hb (Nat.le_succ k) := by
  apply hom_ext
  intro X
  simp only [coefficientStageFromPrevious, coefficientStageToSuccessor, filtrationInclusion,
    component_comp, component, SimplicialPresheaf.Transformation.mapValue_ofAction]
  rfl

private theorem isIso_coefficientStageFromPrevious_boundary (k : ℕ) :
    IsIso (coefficientStageFromPrevious sq hb k (attachmentCoefficientBoundary b (k + 1))) := by
  apply isIso_of_component_isIso
  intro X
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  apply (isIso_iff_bijective _).2
  rw [coefficientStageFromPrevious, component, SimplicialPresheaf.Transformation.mapValue_ofAction]
  constructor
  · intro v w hv
    exact Subtype.ext (congrArg (fun x ↦ x.val.val) hv)
  · intro v
    have h : (newLabels sq hb X n v.val.val).card ≤ k := by
      rcases v.property with h | ⟨h, hA⟩
      · exact h
      · exfalso
        exact (tupleCoefficients_notMem_boundary sq hb h) hA
    exact ⟨⟨v.val.val, h⟩, rfl⟩

/-- The coefficient boundary gives precisely the preceding stage. -/
@[no_expose] def coefficientStageBoundaryIso (k : ℕ) :
    filtration sq hb k ≅ coefficientStageDiagram sq hb k (attachmentCoefficientBoundary b (k + 1)) :=
  letI := isIso_coefficientStageFromPrevious_boundary sq hb k
  asIso (coefficientStageFromPrevious sq hb k (attachmentCoefficientBoundary b (k + 1)))

private theorem isIso_coefficientStageToSuccessor_top (k : ℕ) :
    IsIso (coefficientStageToSuccessor sq hb k ⊤) := by
  apply isIso_of_component_isIso
  intro X
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  apply (isIso_iff_bijective _).2
  rw [coefficientStageToSuccessor, component, SimplicialPresheaf.Transformation.mapValue_ofAction]
  refine ⟨Subtype.val_injective, fun v ↦ ⟨⟨v, ?_⟩, rfl⟩⟩
  by_cases h : (newLabels sq hb X n v.val).card ≤ k
  · exact Or.inl h
  · exact Or.inr ⟨le_antisymm v.property (Nat.lt_of_not_ge h), Set.mem_univ _⟩

/-- The whole coefficient simplicial set gives precisely the successor stage. -/
@[no_expose] def coefficientStageTopIso (k : ℕ) :
    coefficientStageDiagram sq hb k ⊤ ≅ filtration sq hb (k + 1) :=
  letI := isIso_coefficientStageToSuccessor_top sq hb k
  asIso (coefficientStageToSuccessor sq hb k ⊤)

/-- With prescribed distinct fresh coefficients, every exact-stage tuple has an
attachment representative with one old position for each old coordinate. -/
theorem attachment_factors_with_coefficients {X : Family.NonemptyFamily C} {n : SimplexCategoryᵒᵖ}
    {r : ℕ} (hr : 0 < r) (l : Fin r → L.obj n) (hl : Function.Injective l)
    (hf : ∀ q, l q ∉ Set.range (b.app n))
    (v : ∀ p : Fin X.val.size, (P.presheaf.value (X.val.obj p)).obj n)
    (hc : ∀ z, z ∈ newLabels sq hb X n v ↔ ∃ q, l q = z) :
    ∃ (Y : Family C) (w : ∀ q : Fin Y.size, (G.presheaf.value (Y.obj q)).obj n)
      (f : Family.SurjArrow X (attachmentFamily Y c r hr) n),
      (∀ p, act P (f.val.hom p) (attachmentEntries (i := i) (j := j) Y hr w l (f.val.index p)) = v p) ∧
      (∀ p q, f.val.index p = f.val.index q ↔
        p = q ∨ ∃ z, attachmentLabel sq hb (v p) = some z ∧ attachmentLabel sq hb (v q) = some z) := by
  classical
  have hcode (p : Fin X.val.size) :
      ∃ w, orderedAttachmentCoordinate (i := i) (j := j) l w = v p :=
    orderedAttachmentCoordinate_exists sq hb (v p)
      (fun z hz ↦ (hc z).1 ((mem_newLabels sq hb).2 ⟨p, hz⟩))
  choose code hcode using hcode
  let old (p : Fin X.val.size) : Prop := ∃ g, code p = Sum.inl g
  let S := Finset.univ.filter old
  let e := Finset.equivFin S
  let Y : Family C := ⟨S.card, fun q ↦ X.val.obj (e.symm q).val⟩
  have hS (p : Fin X.val.size) : p ∈ S ↔ old p := by simp [S]
  let read (q : S) := ((hS q.val).1 q.property).choose
  have hread (q : S) : code q.val = Sum.inl (read q) := ((hS q.val).1 q.property).choose_spec
  let w (q : Fin Y.size) : (G.presheaf.value (Y.obj q)).obj n := read (e.symm q)
  let key (p : Fin X.val.size) : Fin Y.size ⊕ Fin r :=
    if hp : p ∈ S then Sum.inl (e ⟨p, hp⟩) else Sum.inr ((code p).elim (fun _ ↦ ⟨0, hr⟩) Prod.fst)
  have hOld (p) (g) (hg : code p = Sum.inl g) :
      key p = Sum.inl (e ⟨p, (hS p).2 ⟨g, hg⟩⟩) := by
    dsimp only [key]
    rw [dite_eq_left ((hS p).2 ⟨g, hg⟩)]
  have hNew (p) (q : Fin r) (f : H (X.val.obj p) c n) (hg : code p = Sum.inr (q, f)) :
      key p = Sum.inr q := by
    have hn : p ∉ S := fun h ↦ by
      obtain ⟨g, he⟩ := (hS p).1 h
      rw [hg] at he
      cases he
    dsimp only [key]
    rw [dite_eq_right hn, hg]
    rfl
  have hor (p : Fin X.val.size) (g) (hg : code p = Sum.inl g) :
      attachmentLabel sq hb (v p) = none := by
    rw [← hcode p, hg]
    exact attachmentLabel_old sq hb g
  have hfr (p : Fin X.val.size) (q : Fin r) (f : H (X.val.obj p) c n)
      (hg : code p = Sum.inr (q, f)) : attachmentLabel sq hb (v p) = some (l q) := by
    rw [← hcode p, hg]
    exact attachmentLabel_new sq hb ⟨l q, hf q⟩ f
  have surj : Function.Surjective key := by
    intro q
    rcases q with q | q
    · obtain ⟨p, rfl⟩ := e.surjective q
      exact ⟨p.val, hOld p.val (read p) (hread p)⟩
    · obtain ⟨p, hp⟩ := (mem_newLabels sq hb).1 ((hc (l q)).2 ⟨q, rfl⟩)
      rcases hg : code p with g | ⟨q', f⟩
      · exact False.elim (by rw [hor p g hg] at hp; cases hp)
      · have hq : q' = q := hl (Option.some.inj ((hfr p q' f hg).symm.trans hp))
        exact ⟨p, hq ▸ hNew p q' f hg⟩
  have lift (p : Fin X.val.size) :
      ∃ f : H (X.val.obj p) (Sum.elim Y.obj (fun _ ↦ c) (key p)) n,
        act P f (attachmentEntry (i := i) (j := j) Y w l (key p)) = v p := by
    rcases hg : code p with g | ⟨q, f⟩
    · let a : S := ⟨p, (hS p).2 ⟨g, hg⟩⟩
      rw [hOld p g hg]
      have row (z : S) :
          ∃ f : H (X.val.obj z.val) (Y.obj (e z)) n,
            act P f ((component i (Y.obj (e z))).app n (w (e z))) =
              (component i (X.val.obj z.val)).app n (read z) := by
        change ∃ f : H (X.val.obj z.val) (X.val.obj (e.symm (e z)).val) n,
          act P f ((component i (X.val.obj (e.symm (e z)).val)).app n (read (e.symm (e z)))) = _
        rw [Equiv.symm_apply_apply]
        exact ⟨identity _ n, act_id P _ _⟩
      have hread_a : read a = g := Sum.inl.inj ((hread a).symm.trans hg)
      obtain ⟨f, hf⟩ := row a
      refine ⟨f, hf.trans ?_⟩
      rw [hread_a, ← hcode p, hg]
      rfl
    · rw [hNew p q f hg]
      refine ⟨f, ?_⟩
      change act P f ((component j c).app n (l q, identity c n)) = _
      rw [← component_act j, freeAt_act, comp_identity, ← hcode p, hg]
      rfl
  let ind (p : Fin X.val.size) : Fin (Y.size + r) := finSumFinEquiv (key p)
  have hLift (p : Fin X.val.size) :
      ∃ f : H (X.val.obj p) ((attachmentFamily Y c r hr).val.obj (ind p)) n,
        act P f (attachmentEntries (i := i) (j := j) Y hr w l (ind p)) = v p := by
    change ∃ f : H (X.val.obj p) (Sum.elim Y.obj (fun _ ↦ c) (finSumFinEquiv.symm (finSumFinEquiv (key p)))) n,
      act P f (attachmentEntry (i := i) (j := j) Y w l (finSumFinEquiv.symm (finSumFinEquiv (key p)))) = v p
    rw [Equiv.symm_apply_apply]
    exact lift p
  let f : Family.SurjArrow X (attachmentFamily Y c r hr) n :=
    ⟨⟨ind, fun p ↦ (hLift p).choose⟩, finSumFinEquiv.surjective.comp surj⟩
  refine ⟨Y, w, f, fun p ↦ (hLift p).choose_spec, ?_⟩
  intro p q
  change finSumFinEquiv (key p) = finSumFinEquiv (key q) ↔ _
  rw [Equiv.apply_eq_iff_eq]
  by_cases hpq : p = q
  · subst q
    simp
  · rcases hp : code p with g | ⟨t, a⟩ <;> rcases hq : code q with g' | ⟨t', a'⟩
    · simp [hOld p g hp, hOld q g' hq, hor p g hp, hor q g' hq, hpq, Subtype.ext_iff]
    · simp [hOld p g hp, hNew q t' a' hq, hor p g hp, hfr q t' a' hq, hpq]
    · simp [hNew p t a hp, hOld q g' hq, hfr p t a hp, hor q g' hq, hpq]
    · simp [hNew p t a hp, hNew q t' a' hq, hfr p t a hp, hfr q t' a' hq, hpq, hl.eq_iff, eq_comm]

end Attachment

section Shift

variable (c : C) (r : ℕ) (hr : 0 < r)

private abbrev attachTag (Y : Family C) := (finSumFinEquiv : Fin Y.size ⊕ Fin r ≃ Fin (Y.size + r)).symm

private def appendIndex {X Y : Family.NonemptyFamily C} {n : SimplexCategoryᵒᵖ}
    (f : Family.SurjArrow X Y n) (p : Fin (X.val.size + r)) : Fin (Y.val.size + r) :=
  (attachTag r Y.val).symm (Sum.map f.val.index id (attachTag r X.val p))

private def appendHom {X Y : Family.NonemptyFamily C} {n : SimplexCategoryᵒᵖ}
    (f : Family.SurjArrow X Y n) (p : Fin X.val.size ⊕ Fin r) :
    H (Sum.elim X.val.obj (fun _ ↦ c) p)
      (Sum.elim Y.val.obj (fun _ ↦ c) (Sum.map f.val.index id p)) n :=
  Sum.rec f.val.hom (fun _ ↦ identity c n) p

private def appendArrow {X Y : Family.NonemptyFamily C} {n : SimplexCategoryᵒᵖ}
    (f : Family.SurjArrow X Y n) :
    Family.SurjArrow (attachmentFamily X.val c r hr) (attachmentFamily Y.val c r hr) n :=
  ⟨⟨appendIndex r f, fun p ↦
    Eq.recOn (motive := fun q _ ↦ H ((attachmentFamily X.val c r hr).val.obj p)
      (Sum.elim Y.val.obj (fun _ ↦ c) q) n)
      ((attachTag r Y.val).apply_symm_apply (Sum.map f.val.index id (attachTag r X.val p))).symm
      (appendHom c r f (attachTag r X.val p))⟩, by
      intro q
      obtain ⟨q, rfl⟩ := (attachTag r Y.val).symm.surjective q
      rcases q with q | q
      · obtain ⟨p, rfl⟩ := f.property q
        exact ⟨(attachTag r X.val).symm (Sum.inl p), by
          change (attachTag r Y.val).symm (Sum.map f.val.index id
            (attachTag r X.val ((attachTag r X.val).symm _))) = _
          rw [Equiv.apply_symm_apply]
          rfl⟩
      · exact ⟨(attachTag r X.val).symm (Sum.inr q), by
          change (attachTag r Y.val).symm (Sum.map f.val.index id
            (attachTag r X.val ((attachTag r X.val).symm _))) = _
          rw [Equiv.apply_symm_apply]
          rfl⟩⟩

private theorem appendArrow_hom {X Y : Family.NonemptyFamily C} {n : SimplexCategoryᵒᵖ}
    (f : Family.SurjArrow X Y n) (p : Fin (X.val.size + r)) :
    HEq ((appendArrow c r hr f).val.hom p) (appendHom c r f (attachTag r X.val p)) := by
  exact @eqRec_heq _ (fun q ↦ H (Sum.elim X.val.obj (fun _ ↦ c) (attachTag r X.val p))
    (Sum.elim Y.val.obj (fun _ ↦ c) q) n) _ _
    ((attachTag r Y.val).apply_symm_apply (Sum.map f.val.index id (attachTag r X.val p))).symm
    (appendHom c r f (attachTag r X.val p))

private theorem appendIndex_tag {X Y : Family.NonemptyFamily C} {n : SimplexCategoryᵒᵖ}
    (f : Family.SurjArrow X Y n) (p : Fin (X.val.size + r)) :
    attachTag r Y.val (appendIndex r f p) = Sum.map f.val.index id (attachTag r X.val p) :=
  Equiv.apply_symm_apply _ _

private theorem appendArrow_map {X Y : Family.NonemptyFamily C} {m n : SimplexCategoryᵒᵖ}
    (d : m ⟶ n) (f : Family.SurjArrow X Y m) :
    (Family.surjMapping _ _).map d (appendArrow c r hr f) =
      appendArrow c r hr ((Family.surjMapping X Y).map d f) := by
  apply Subtype.ext
  apply Family.Arrow.ext_coords
  · intro p
    rfl
  · intro p
    change HEq
      ((Family.arrowMap d (appendArrow c r hr f).val).hom p)
      ((appendArrow c r hr ((Family.surjMapping X Y).map d f)).val.hom p)
    have hmap {x y y' : C} (e : y = y') (g : H x y m) (g' : H x y' m) (he : HEq g g') :
        HEq ((x ⟶[SSet.{u}] y).map d g) ((x ⟶[SSet.{u}] y').map d g') := by
      subst y'
      cases eq_of_heq he
      rfl
    refine (hmap (congrArg (Sum.elim Y.val.obj (fun _ ↦ c)) (appendIndex_tag r f p))
      _ _ (appendArrow_hom c r hr f p)).trans ?_
    refine HEq.trans ?_ (appendArrow_hom c r hr _ p).symm
    have result (q : Fin X.val.size ⊕ Fin r) :
        HEq (((Sum.elim X.val.obj (fun _ ↦ c) q) ⟶[SSet.{u}]
          (Sum.elim Y.val.obj (fun _ ↦ c) (Sum.map f.val.index id q))).map d (appendHom c r f q))
          (appendHom c r ((Family.surjMapping X Y).map d f) q) := by
      rcases q with q | q
      · rfl
      · exact heq_of_eq (map_identity c d)
    exact result (attachTag r X.val p)

private theorem appendArrow_id (X : Family.NonemptyFamily C) (n : SimplexCategoryᵒᵖ) :
    appendArrow c r hr (⟨Family.arrowId X.val n, Function.surjective_id⟩ : Family.SurjArrow X X n) =
      ⟨Family.arrowId (attachmentFamily X.val c r hr).val n, Function.surjective_id⟩ := by
  apply Subtype.ext
  apply Family.Arrow.ext_coords
  · intro p
    change (attachTag r X.val).symm (Sum.map id id (attachTag r X.val p)) = p
    rw [Sum.map_id_id, id_eq, Equiv.symm_apply_apply]
  · intro p
    refine (appendArrow_hom c r hr _ p).trans ?_
    change HEq (appendHom c r (⟨Family.arrowId X.val n, Function.surjective_id⟩ : Family.SurjArrow X X n)
      (attachTag r X.val p)) (identity (Sum.elim X.val.obj (fun _ ↦ c) (attachTag r X.val p)) n)
    cases attachTag r X.val p <;> rfl

private theorem appendArrow_comp {X Y Z : Family.NonemptyFamily C} {n : SimplexCategoryᵒᵖ}
    (f : Family.SurjArrow X Y n) (g : Family.SurjArrow Y Z n) :
    (appendArrow c r hr (⟨Family.arrowComp f.val g.val, g.property.comp f.property⟩ :
        Family.SurjArrow X Z n)).val =
      Family.arrowComp (appendArrow c r hr f).val (appendArrow c r hr g).val := by
  apply Family.Arrow.ext_coords
  · intro p
    change appendIndex r (⟨Family.arrowComp f.val g.val, g.property.comp f.property⟩ :
      Family.SurjArrow X Z n) p = appendIndex r g (appendIndex r f p)
    simp only [appendIndex, Equiv.apply_symm_apply]
    cases attachTag r X.val p <;> rfl
  · intro p
    refine (appendArrow_hom c r hr _ p).trans ?_
    change HEq (appendHom c r (⟨Family.arrowComp f.val g.val, g.property.comp f.property⟩ :
      Family.SurjArrow X Z n) (attachTag r X.val p))
      (comp ((appendArrow c r hr f).val.hom p)
        ((appendArrow c r hr g).val.hom (appendIndex r f p)))
    have hcomp {x y y' z z' : C} (ey : y = y') (ez : z = z')
        (a : H x y n) (a' : H x y' n) (ha : HEq a a')
        (b : H y z n) (b' : H y' z' n) (hb : HEq b b') : HEq (comp a b) (comp a' b') := by
      subst y' z'
      cases eq_of_heq ha
      cases eq_of_heq hb
      rfl
    let q := Sum.map f.val.index id (attachTag r X.val p)
    have htransport (a b : Fin Y.val.size ⊕ Fin r) (e : a = b) :
        HEq (appendHom c r g a) (appendHom c r g b) := by subst b; rfl
    have hg' : HEq ((appendArrow c r hr g).val.hom (appendIndex r f p)) (appendHom c r g q) :=
      (appendArrow_hom c r hr g _).trans (htransport _ _ (appendIndex_tag r f p))
    refine HEq.trans ?_ (hcomp
      (congrArg (Sum.elim Y.val.obj (fun _ ↦ c)) (appendIndex_tag r f p))
      (congrArg (Sum.elim Z.val.obj (fun _ ↦ c)) (appendIndex_tag r g (appendIndex r f p) |>.trans
        (congrArg (Sum.map g.val.index id) (appendIndex_tag r f p))))
      _ _ (appendArrow_hom c r hr f p) _ _ hg').symm
    have result (a : Fin X.val.size ⊕ Fin r) :
        HEq (appendHom c r (⟨Family.arrowComp f.val g.val, g.property.comp f.property⟩ :
          Family.SurjArrow X Z n) a)
          (comp (appendHom c r f a) (appendHom c r g (Sum.map f.val.index id a))) := by
      rcases a with a | a
      · rfl
      · exact heq_of_eq (comp_identity (identity c n)).symm
    exact result (attachTag r X.val p)

/-- Append fixed fresh positions and extend each surjection by the identity on those positions. -/
@[no_expose] def attachmentShift : Family.envelopeNonempty C ⟶ Family.envelopeNonempty C where
  obj X := attachmentFamily X.val c r hr
  map X Y := {
    app n := ↾appendArrow c r hr
    naturality m n d := by
      apply ConcreteCategory.hom_ext
      intro f
      exact (appendArrow_map c r hr d f).symm }
  map_id X := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro u
    exact appendArrow_id c r hr X n
  map_comp X Y Z := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨f, g⟩
    apply Subtype.ext
    exact appendArrow_comp c r hr f g

/-- Left extension of diagrams along the positive shift preserves projective cofibrations. -/
theorem attachmentShift_preserves_projectiveCofibration
    {M N : SimplicialPresheafDiagram (Family.envelopeNonempty C)} (f : M ⟶ N)
    (hf : projectiveCofibrations (Family.envelopeNonempty C) f) :
    projectiveCofibrations (Family.envelopeNonempty C) ((extend (attachmentShift c r hr)).map f) := by
  intro A B p hp
  apply ((extendAdjunction (attachmentShift c r hr)).hasLiftingProperty_iff f p).2
  apply hf
  intro X
  rw [restrict_component]
  exact hp (attachmentFamily X.val c r hr)


end Shift

private theorem attachmentEntry_map {G P : SimplicialPresheafDiagram C}
    {K : SSet.{u}} {c : C}
    {j : (freeAt c).obj K ⟶ P} {i : G ⟶ P} (Y : Family C) {r : ℕ}
    {m n : SimplexCategoryᵒᵖ} (d : m ⟶ n)
    (w : ∀ q : Fin Y.size, (G.presheaf.value (Y.obj q)).obj m) (l : Fin r → K.obj m)
    (q : Fin Y.size ⊕ Fin r) :
    (P.presheaf.value (Sum.elim Y.obj (fun _ ↦ c) q)).map d
      (attachmentEntry (i := i) (j := j) Y w l q) =
      attachmentEntry (i := i) (j := j) Y
        (fun q ↦ (G.presheaf.value (Y.obj q)).map d (w q)) (fun p ↦ K.map d (l p)) q := by
  rcases q with q | q
  · exact ((component i (Y.obj q)).naturality_apply d (w q)).symm
  · let g : (((freeAt c).obj K).presheaf.value c).obj m := (l q, identity c m)
    have eq := ((component j c).naturality_apply d g).symm
    change (P.presheaf.value c).map d ((component j c).app m g) =
      (component j c).app n (K.map d (l q), (c ⟶[SSet.{u}] c).map d (identity c m)) at eq
    rw [map_identity] at eq
    exact eq

private theorem attachmentEntries_act_shift {G P : SimplicialPresheafDiagram C}
    {K : SSet.{u}} {c : C} {j : (freeAt c).obj K ⟶ P} {i : G ⟶ P}
    {X Y : Family.NonemptyFamily C} {r : ℕ} (hr : 0 < r) {n : SimplexCategoryᵒᵖ}
    (f : Family.SurjArrow X Y n)
    (w : ∀ q : Fin Y.val.size, (G.presheaf.value (Y.val.obj q)).obj n) (l : Fin r → K.obj n)
    (p : Fin (X.val.size + r)) :
    act P ((appendArrow c r hr f).val.hom p)
      (attachmentEntries (i := i) (j := j) Y.val hr w l ((appendArrow c r hr f).val.index p)) =
    attachmentEntries (i := i) (j := j) X.val hr
      (fun q ↦ act G (f.val.hom q) (w (f.val.index q))) l p := by
  let a := attachTag r X.val p
  let b := Sum.map f.val.index id a
  have htransport (q q' : Fin Y.val.size ⊕ Fin r) (e : q = q') :
      HEq (attachmentEntry (i := i) (j := j) Y.val w l q)
        (attachmentEntry (i := i) (j := j) Y.val w l q') := by
    subst q'
    rfl
  have hq := appendIndex_tag r f p
  have act_congr {x y y' : C} (e : y = y') {g : H x y n} {g' : H x y' n}
      {v : (P.presheaf.value y).obj n} {v' : (P.presheaf.value y').obj n}
      (he : HEq g g') (hv : HEq v v') : act P g v = act P g' v' := by
    subst y'
    cases eq_of_heq he
    cases eq_of_heq hv
    rfl
  refine (act_congr (congrArg (Sum.elim Y.val.obj (fun _ ↦ c)) hq)
    (appendArrow_hom c r hr f p) (htransport _ _ hq)).trans ?_
  have result (q : Fin X.val.size ⊕ Fin r) :
      act P (appendHom c r f q)
          (attachmentEntry (i := i) (j := j) Y.val w l (Sum.map f.val.index id q)) =
        attachmentEntry (i := i) (j := j) X.val
          (fun q ↦ act G (f.val.hom q) (w (f.val.index q))) l q := by
    rcases q with q | q
    · exact (component_act i (f.val.hom q) (w (f.val.index q))).symm
    · exact act_id P c _
  exact result a

section DiagramParameter

variable {B : SmallSimplicialCategory.{u}} (M : SimplicialPresheafDiagram B) (D : SSet.{u})

private def parameterAction (x y : B) :
    (x ⟶[SSet.{u}] y) ⊗ (M.presheaf.value y ⊗ D) ⟶ M.presheaf.value x ⊗ D :=
  (α_ _ _ _).inv ≫ (M.presheaf.action x y ▷ D)

private def parameterDiagram : SimplicialPresheafDiagram B :=
  ⟨SimplicialPresheaf.ofAction (fun x ↦ M.presheaf.value x ⊗ D) (parameterAction M D)
    (fun x ↦ by
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      rintro ⟨v, d⟩
      exact Prod.ext (act_id M x v) rfl)
    (fun x y z ↦ by
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      rintro ⟨f, g, v, d⟩
      exact Prod.ext (act_comp M f g v) rfl)⟩

/-- Tensor an enriched diagram pointwise by a simplicial parameter. -/
@[no_expose] def tensorSimplicialParameter : SSet.{u} ⥤ SimplicialPresheafDiagram B where
  obj := parameterDiagram M
  map h := SimplicialPresheaf.Transformation.ofAction (fun x ↦ M.presheaf.value x ◁ h) (fun x y ↦ by
    simp only [parameterDiagram, SimplicialPresheaf.ofAction_action, parameterAction]
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨f, v, d⟩
    rfl)
  map_id D := by
    apply hom_ext
    intro x
    simp only [component, component_id, SimplicialPresheaf.Transformation.mapValue_ofAction,
      MonoidalCategory.whiskerLeft_id]
    rfl
  map_comp h k := by
    apply hom_ext
    intro x
    simp only [component_comp, component, SimplicialPresheaf.Transformation.mapValue_ofAction,
      MonoidalCategory.whiskerLeft_comp]

variable {M D} {N : SimplicialPresheafDiagram B}

/-- Enriched parameterized transformations give maps from the actual tensor. -/
@[no_expose] def Param.fromTensor (t : Param D M N) : (tensorSimplicialParameter M).obj D ⟶ N :=
  SimplicialPresheaf.Transformation.ofAction t.app
    (fun x y ↦ by
      simp only [tensorSimplicialParameter, parameterDiagram, SimplicialPresheaf.ofAction_action,
        parameterAction, Category.assoc]
      exact t.naturality x y)

theorem Param.fromTensor_reparameterize {L : SSet.{u}} (f : D ⟶ L) (t : Param L M N) :
    Param.fromTensor (SimplicialPresheaf.ParameterizedTransformation.reparameterize f t) =
      (tensorSimplicialParameter M).map f ≫ t.fromTensor := by
  apply hom_ext
  intro x
  simp only [Param.fromTensor, tensorSimplicialParameter, component_comp, component,
    SimplicialPresheaf.Transformation.mapValue_ofAction,
    SimplicialPresheaf.ParameterizedTransformation.reparameterize]

/-- The simplicial parameter of a coend representative survives the balanced relation. -/
@[no_expose] def extendTensorParameterDegree {B D : SmallSimplicialCategory.{u}}
    (ψ : B ⟶ D) (M : SimplicialPresheafDiagram B) (K : SSet.{u}) (x : D)
    (n : SimplexCategoryᵒᵖ) :
    (((extend ψ).obj ((tensorSimplicialParameter M).obj K)).presheaf.value x).obj n → K.obj n := by
  change Coend ψ ((tensorSimplicialParameter M).obj K).presheaf x n → K.obj n
  refine Quot.lift (fun z ↦ z.2.2.2) ?_
  intro v w h
  cases h with
  | @step y z f g t =>
    have e : ((tensorSimplicialParameter M).obj K).presheaf.action y z = parameterAction M K y z := by
      simp only [tensorSimplicialParameter, parameterDiagram, SimplicialPresheaf.ofAction_action]
    let w : ((y ⟶[SSet.{u}] z) ⊗ (M.presheaf.value z ⊗ K)).obj n := (g, t)
    exact congrArg (fun m ↦ (m.app n w).2) e

end DiagramParameter

section DiagramCotensor

open MonoidalClosed

variable {B : SmallSimplicialCategory.{u}}

private abbrev parameterEval {K X : SSet.{u}} {n : SimplexCategoryᵒᵖ}
    (k : K.obj n) (v : ((ihom K).obj X).obj n) : X.obj n :=
  ((ihom.ev K).app X).app n (k, v)

private theorem parameterEval_map {K X : SSet.{u}} {m n : SimplexCategoryᵒᵖ}
    (d : m ⟶ n) (k : K.obj m) (v : ((ihom K).obj X).obj m) :
    parameterEval (K.map d k) (((ihom K).obj X).map d v) = X.map d (parameterEval k v) :=
  ((ihom.ev K).app X).naturality_apply d ⟨k, v⟩

private theorem parameterEval_ext {K X D : SSet.{u}} {a b : D ⟶ (ihom K).obj X}
    (h : ∀ n (d : D.obj n) (k : K.obj n), parameterEval k (a.app n d) = parameterEval k (b.app n d)) :
    a = b := by
  apply MonoidalClosed.uncurry_injective
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨k, d⟩
  rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq]
  exact h n d k

private def parameterCotensorAction (M : SimplicialPresheafDiagram B) (K : SSet.{u}) (x y : B) :
    (x ⟶[SSet.{u}] y) ⊗ (ihom K).obj (M.presheaf.value y) ⟶
      (ihom K).obj (M.presheaf.value x) :=
  MonoidalClosed.curry
    { app n := ↾fun ⟨k, f, v⟩ ↦ act M f (parameterEval k v)
      naturality m n d := by
        apply ConcreteCategory.hom_ext
        rintro ⟨k, f, v⟩
        change act M (((x ⟶[SSet.{u}] y)).map d f)
          (parameterEval (K.map d k) (((ihom K).obj (M.presheaf.value y)).map d v)) =
          (M.presheaf.value x).map d (act M f (parameterEval k v))
        rw [parameterEval_map, act_map] }

private theorem parameterCotensorAction_eval (M : SimplicialPresheafDiagram B) (K : SSet.{u})
    {x y : B} {n : SimplexCategoryᵒᵖ} (f : H x y n) (k : K.obj n)
    (v : ((ihom K).obj (M.presheaf.value y)).obj n) :
    parameterEval k ((parameterCotensorAction M K x y).app n (f, v)) = act M f (parameterEval k v) := by
  let z : (K ⊗ ((x ⟶[SSet.{u}] y) ⊗ (ihom K).obj (M.presheaf.value y))).obj n := (k, f, v)
  change (((K ◁ parameterCotensorAction M K x y) ≫ (ihom.ev K).app (M.presheaf.value x)).app n) z = _
  rw [← MonoidalClosed.uncurry_eq]
  unfold parameterCotensorAction
  rw [MonoidalClosed.uncurry_curry]
  rfl

private def cotensorDiagram (M : SimplicialPresheafDiagram B) (K : SSet.{u}) : SimplicialPresheafDiagram B :=
  ⟨SimplicialPresheaf.ofAction (fun x ↦ (ihom K).obj (M.presheaf.value x)) (parameterCotensorAction M K)
    (fun x ↦ by
      apply parameterEval_ext
      intro n v k
      change parameterEval k ((parameterCotensorAction M K x x).app n (identity x n, v)) =
        parameterEval k v
      rw [parameterCotensorAction_eval, act_id])
    (fun x y z ↦ by
      apply parameterEval_ext
      rintro n ⟨f, g, v⟩ k
      change parameterEval k ((parameterCotensorAction M K x z).app n (comp f g, v)) =
        parameterEval k ((parameterCotensorAction M K x y).app n
          (f, (parameterCotensorAction M K y z).app n (g, v)))
      rw [parameterCotensorAction_eval, parameterCotensorAction_eval, parameterCotensorAction_eval, act_comp])⟩

private theorem parameterEval_curry {K X D : SSet.{u}} (f : K ⊗ D ⟶ X)
    {n : SimplexCategoryᵒᵖ} (k : K.obj n) (v : D.obj n) :
    parameterEval k ((MonoidalClosed.curry f).app n v) = f.app n (k, v) := by
  let z : (K ⊗ D).obj n := (k, v)
  change (((K ◁ MonoidalClosed.curry f) ≫ (ihom.ev K).app X).app n) z = _
  rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
  rfl

private theorem parameterEval_post {K X Y : SSet.{u}} (f : X ⟶ Y)
    {n : SimplexCategoryᵒᵖ} (k : K.obj n) (v : ((ihom K).obj X).obj n) :
    parameterEval k (((ihom K).map f).app n v) = f.app n (parameterEval k v) := by
  let z : (K ⊗ (ihom K).obj X).obj n := (k, v)
  change (((K ◁ (ihom K).map f) ≫ (ihom.ev K).app Y).app n) z = _
  rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_ihom_map]
  rfl

private theorem parameterEval_pre {K L X : SSet.{u}} (f : K ⟶ L)
    {n : SimplexCategoryᵒᵖ} (k : K.obj n) (v : ((ihom L).obj X).obj n) :
    parameterEval k (((MonoidalClosed.pre f).app X).app n v) = parameterEval (f.app n k) v := by
  let z : (K ⊗ (ihom L).obj X).obj n := (k, v)
  change (((K ◁ (MonoidalClosed.pre f).app X) ≫ (ihom.ev K).app X).app n) z = _
  rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_pre]
  rfl

private theorem cotensorDiagram_act (M : SimplicialPresheafDiagram B) (K : SSet.{u})
    {x y : B} {n : SimplexCategoryᵒᵖ} (f : H x y n) (k : K.obj n)
    (v : ((ihom K).obj (M.presheaf.value y)).obj n) :
    parameterEval k (act (cotensorDiagram M K) f v) = act M f (parameterEval k v) := by
  have e : (cotensorDiagram M K).presheaf.action x y = parameterCotensorAction M K x y := by
    simp only [cotensorDiagram, SimplicialPresheaf.ofAction_action]
  let z : ((x ⟶[SSet.{u}] y) ⊗ (ihom K).obj (M.presheaf.value y)).obj n := (f, v)
  exact (congrArg (fun a ↦ parameterEval k (a.app n z)) e).trans (parameterCotensorAction_eval M K f k v)

private def cotensorPre (M : SimplicialPresheafDiagram B) {K L : SSet.{u}} (b : K ⟶ L) :
    cotensorDiagram M L ⟶ cotensorDiagram M K :=
  SimplicialPresheaf.Transformation.ofAction (fun x ↦ (MonoidalClosed.pre b).app (M.presheaf.value x))
    (fun x y ↦ by
      apply parameterEval_ext
      rintro n ⟨f, v⟩ k
      change parameterEval k (((MonoidalClosed.pre b).app (M.presheaf.value x)).app n
        (act (cotensorDiagram M L) f v)) = parameterEval k (act (cotensorDiagram M K) f
          (((MonoidalClosed.pre b).app (M.presheaf.value y)).app n v))
      rw [parameterEval_pre, cotensorDiagram_act, cotensorDiagram_act, parameterEval_pre])

private def cotensorPost {M N : SimplicialPresheafDiagram B} (p : M ⟶ N) (K : SSet.{u}) :
    cotensorDiagram M K ⟶ cotensorDiagram N K :=
  SimplicialPresheaf.Transformation.ofAction (fun x ↦ (ihom K).map (component p x))
    (fun x y ↦ by
      apply parameterEval_ext
      rintro n ⟨f, v⟩ k
      change parameterEval k (((ihom K).map (component p x)).app n (act (cotensorDiagram M K) f v)) =
        parameterEval k (act (cotensorDiagram N K) f (((ihom K).map (component p y)).app n v))
      rw [parameterEval_post, cotensorDiagram_act, cotensorDiagram_act, parameterEval_post, component_act])

private def cotensorTranspose {M N : SimplicialPresheafDiagram B} {K : SSet.{u}}
    (t : Param K M N) : M ⟶ cotensorDiagram N K :=
  SimplicialPresheaf.Transformation.ofAction (fun x ↦ MonoidalClosed.curry ((β_ _ _).hom ≫ t.app x))
    (fun x y ↦ by
      apply parameterEval_ext
      rintro n ⟨f, v⟩ k
      change parameterEval k ((MonoidalClosed.curry ((β_ K (M.presheaf.value x)).hom ≫ t.app x)).app n
        (act M f v)) =
        parameterEval k (act (cotensorDiagram N K) f
          ((MonoidalClosed.curry ((β_ K (M.presheaf.value y)).hom ≫ t.app y)).app n v))
      rw [parameterEval_curry, cotensorDiagram_act, parameterEval_curry]
      exact (Param.action_naturality t n f k v).symm)

private def cotensorUntranspose {M N : SimplicialPresheafDiagram B} {K : SSet.{u}}
    (t : M ⟶ cotensorDiagram N K) : Param K M N :=
  Param.ofDegreewise (fun x n k v ↦ parameterEval k ((component t x).app n v))
    (fun x {m n} d k v ↦ by
      rw [← parameterEval_map, (component t x).naturality_apply]
      rfl)
    (fun {x y} n f k v ↦ by
      rw [← cotensorDiagram_act, component_act])

end DiagramCotensor

section PointwiseParameterPullback

variable {B : SmallSimplicialCategory.{u}} {X Y Z U : SimplicialPresheafDiagram B}
  (f : X ⟶ Z) (g : Y ⟶ Z)

private abbrev parameterPullbackValue (x : B) := pullback (component f x) (component g x)

private def parameterPullbackAction (x y : B) :
    (x ⟶[SSet.{u}] y) ⊗ parameterPullbackValue f g y ⟶ parameterPullbackValue f g x :=
  pullback.lift (((x ⟶[SSet.{u}] y) ◁ pullback.fst _ _) ≫ X.presheaf.action x y)
    (((x ⟶[SSet.{u}] y) ◁ pullback.snd _ _) ≫ Y.presheaf.action x y) (by
    simp only [Category.assoc, component, SimplicialPresheaf.Transformation.action_naturality,
      ← MonoidalCategory.whiskerLeft_comp_assoc, pullback.condition])

private theorem parameterPullbackAction_fst (x y : B) :
    parameterPullbackAction f g x y ≫ pullback.fst _ _ =
      (x ⟶[SSet.{u}] y) ◁ pullback.fst _ _ ≫ X.presheaf.action x y :=
  pullback.lift_fst _ _ _

private theorem parameterPullbackAction_snd (x y : B) :
    parameterPullbackAction f g x y ≫ pullback.snd _ _ =
      (x ⟶[SSet.{u}] y) ◁ pullback.snd _ _ ≫ Y.presheaf.action x y :=
  pullback.lift_snd _ _ _

private theorem parameterPullbackAction_app_fst {x y : B} {n : SimplexCategoryᵒᵖ}
    (h : H x y n) (v : (parameterPullbackValue f g y).obj n) :
    (pullback.fst (component f x) (component g x)).app n ((parameterPullbackAction f g x y).app n (h, v)) =
      act X h ((pullback.fst (component f y) (component g y)).app n v) := by
  let z : ((x ⟶[SSet.{u}] y) ⊗ parameterPullbackValue f g y).obj n := (h, v)
  exact congrArg (fun a ↦ a.app n z) (parameterPullbackAction_fst f g x y)

private theorem parameterPullbackAction_app_snd {x y : B} {n : SimplexCategoryᵒᵖ}
    (h : H x y n) (v : (parameterPullbackValue f g y).obj n) :
    (pullback.snd (component f x) (component g x)).app n ((parameterPullbackAction f g x y).app n (h, v)) =
      act Y h ((pullback.snd (component f y) (component g y)).app n v) := by
  let z : ((x ⟶[SSet.{u}] y) ⊗ parameterPullbackValue f g y).obj n := (h, v)
  exact congrArg (fun a ↦ a.app n z) (parameterPullbackAction_snd f g x y)

private def parameterPullback : SimplicialPresheafDiagram B :=
  ⟨SimplicialPresheaf.ofAction (parameterPullbackValue f g) (parameterPullbackAction f g)
    (fun x ↦ by
      apply pullback.hom_ext <;> apply SSet.hom_ext <;> intro n <;>
        apply ConcreteCategory.hom_ext <;> intro v
      · change (pullback.fst (component f x) (component g x)).app n ((parameterPullbackAction f g x x).app n (identity x n, v)) = _
        rw [parameterPullbackAction_app_fst, act_id]
        rfl
      · change (pullback.snd (component f x) (component g x)).app n ((parameterPullbackAction f g x x).app n (identity x n, v)) = _
        rw [parameterPullbackAction_app_snd, act_id]
        rfl)
    (fun x y z ↦ by
      apply pullback.hom_ext <;> apply SSet.hom_ext <;> intro n <;>
        apply ConcreteCategory.hom_ext <;> rintro ⟨p, q, v⟩
      · change (pullback.fst (component f x) (component g x)).app n ((parameterPullbackAction f g x z).app n (comp p q, v)) =
          (pullback.fst (component f x) (component g x)).app n ((parameterPullbackAction f g x y).app n
            (p, (parameterPullbackAction f g y z).app n (q, v)))
        rw [parameterPullbackAction_app_fst, parameterPullbackAction_app_fst,
          parameterPullbackAction_app_fst, act_comp]
      · change (pullback.snd (component f x) (component g x)).app n ((parameterPullbackAction f g x z).app n (comp p q, v)) =
          (pullback.snd (component f x) (component g x)).app n ((parameterPullbackAction f g x y).app n
            (p, (parameterPullbackAction f g y z).app n (q, v)))
        rw [parameterPullbackAction_app_snd, parameterPullbackAction_app_snd,
          parameterPullbackAction_app_snd, act_comp])⟩

private def parameterPullbackLift (a : U ⟶ X) (b : U ⟶ Y) (h : a ≫ f = b ≫ g) :
    U ⟶ parameterPullback f g :=
  SimplicialPresheaf.Transformation.ofAction
    (fun x ↦ pullback.lift (component a x) (component b x) (by
      simpa only [component_comp] using congrArg (fun z ↦ component z x) h))
    (fun x y ↦ by
      simp only [parameterPullback, SimplicialPresheaf.ofAction_action]
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst, parameterPullbackAction_fst,
          ← MonoidalCategory.whiskerLeft_comp_assoc, component,
          SimplicialPresheaf.Transformation.action_naturality]
      · simp only [Category.assoc, pullback.lift_snd, parameterPullbackAction_snd,
          ← MonoidalCategory.whiskerLeft_comp_assoc, component,
          SimplicialPresheaf.Transformation.action_naturality])

private def parameterPullbackFst : parameterPullback f g ⟶ X :=
  SimplicialPresheaf.Transformation.ofAction (fun _ ↦ pullback.fst _ _) (fun x y ↦ by
    simp only [parameterPullback, SimplicialPresheaf.ofAction_action, parameterPullbackAction_fst])

private def parameterPullbackSnd : parameterPullback f g ⟶ Y :=
  SimplicialPresheaf.Transformation.ofAction (fun _ ↦ pullback.snd _ _) (fun x y ↦ by
    simp only [parameterPullback, SimplicialPresheaf.ofAction_action, parameterPullbackAction_snd])

end PointwiseParameterPullback

section ParameterCorner

open MonoidalClosed MorphismProperty

variable {B : SmallSimplicialCategory.{u}} {K L : SSet.{u}}
  {U V : SimplicialPresheafDiagram B} (b : K ⟶ L) (p : U ⟶ V)

private abbrev parameterCornerTarget := parameterPullback (cotensorPost p K) (cotensorPre V b)

private theorem cotensor_pre_post : cotensorPre U b ≫ cotensorPost p K =
    cotensorPost p L ≫ cotensorPre V b := by
  apply hom_ext
  intro x
  simp only [cotensorPre, cotensorPost, component_comp, component,
    SimplicialPresheaf.Transformation.mapValue_ofAction]
  exact ((MonoidalClosed.pre b).naturality (component p x)).symm

private def parameterCorner : cotensorDiagram U L ⟶ parameterCornerTarget b p :=
  parameterPullbackLift _ _ (cotensorPre U b) (cotensorPost p L) (cotensor_pre_post b p)

private theorem component_cotensorPre (W : SimplicialPresheafDiagram B) (x : B) :
    component (cotensorPre W b) x = (MonoidalClosed.pre b).app (W.presheaf.value x) :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _

private theorem component_cotensorPost (K : SSet.{u}) (x : B) :
    component (cotensorPost p K) x = (ihom K).map (component p x) :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _

private theorem parameterCorner_fst (x : B) :
    component (parameterCorner b p) x ≫ pullback.fst (component (cotensorPost p K) x)
      (component (cotensorPre V b) x) = component (cotensorPre U b) x := by
  rw [parameterCorner, parameterPullbackLift, component, SimplicialPresheaf.Transformation.mapValue_ofAction,
    pullback.lift_fst]

private theorem parameterCorner_snd (x : B) :
    component (parameterCorner b p) x ≫ pullback.snd (component (cotensorPost p K) x)
      (component (cotensorPre V b) x) = component (cotensorPost p L) x := by
  rw [parameterCorner, parameterPullbackLift, component, SimplicialPresheaf.Transformation.mapValue_ofAction,
    pullback.lift_snd]

private theorem parameterCorner_projectiveTrivialFibration [Mono b] (hp : projectiveTrivialFibrations B p) :
    projectiveTrivialFibrations B (parameterCorner b p) := by
  intro x
  let P : MonoidalClosed.internalHom.PullbackObjObj b (component p x) :=
    { pt := (parameterCornerTarget b p).presheaf.value x
      fst := pullback.fst (component (cotensorPost p K) x) (component (cotensorPre V b) x)
      snd := pullback.snd (component (cotensorPost p K) x) (component (cotensorPre V b) x)
      isPullback := by
        change IsPullback _ _ ((ihom K).map (component p x)) ((MonoidalClosed.pre b).app (V.presheaf.value x))
        rw [← component_cotensorPost p K x, ← component_cotensorPre b V x]
        exact IsPullback.of_hasPullback _ _
      π := component (parameterCorner b p) x
      π_fst := (parameterCorner_fst b p x).trans (component_cotensorPre b U x)
      π_snd := (parameterCorner_snd b p x).trans (component_cotensorPost p L x) }
  change SSet.modelCategoryQuillen.I.rlp P.π
  rw [← SSet.rlp_monomorphisms]
  have hpx := hp x
  rw [← SSet.rlp_monomorphisms] at hpx
  exact SSet.rlp_monomorphisms_leibnizCotensor hpx P

private def Param.ofTensor {D : SSet.{u}} {M N : SimplicialPresheafDiagram B}
    (f : (tensorSimplicialParameter M).obj D ⟶ N) : Param D M N where
  app := component f
  naturality x y := by
    have e := SimplicialPresheaf.Transformation.action_naturality f x y
    simp only [tensorSimplicialParameter, parameterDiagram, SimplicialPresheaf.ofAction_action,
      parameterAction, Category.assoc] at e
    exact e

private theorem component_parameterMap {B : SmallSimplicialCategory.{u}}
    (M : SimplicialPresheafDiagram B) {D E : SSet.{u}} (f : D ⟶ E) (x : B) :
    component ((tensorSimplicialParameter M).map f) x = M.presheaf.value x ◁ f :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _

private theorem component_fromTensor {B : SmallSimplicialCategory.{u}} {D : SSet.{u}}
    {M N : SimplicialPresheafDiagram B} (t : Param D M N) (x : B) :
    component (Param.fromTensor t) x = t.app x :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _

private theorem cotensorTranspose_eval {D : SSet.{u}} {M N : SimplicialPresheafDiagram B}
    (t : Param D M N) (x : B) (n : SimplexCategoryᵒᵖ) (w : (M.presheaf.value x).obj n) (d : D.obj n) :
    parameterEval d ((component (cotensorTranspose t) x).app n w) = Param.evaluate t x n d w := by
  rw [cotensorTranspose, component, SimplicialPresheaf.Transformation.mapValue_ofAction]
  exact parameterEval_curry ((β_ _ _).hom ≫ t.app x) d w

/-- Pointwise tensoring a projectively cofibrant diagram carries any simplicial
monomorphism to a projective cofibration. -/
theorem tensorSimplicialParameter_projectiveCofibration {M I : SimplicialPresheafDiagram B}
    (hI : IsInitial I) (hM : projectiveCofibrations B (hI.to M)) [Mono b] :
    projectiveCofibrations B ((tensorSimplicialParameter M).map b) := by
  intro U V p hp
  constructor
  intro f g s
  let a := cotensorTranspose (Param.ofTensor f)
  let d := cotensorTranspose (Param.ofTensor g)
  have had : a ≫ cotensorPost p K = d ≫ cotensorPre V b := by
    apply hom_ext
    intro x
    apply parameterEval_ext
    intro n w k
    rw [component_comp, component_comp, NatTrans.comp_app, NatTrans.comp_app, comp_apply, comp_apply,
      component_cotensorPre, component_cotensorPost]
    refine (parameterEval_post (component p x) k _).trans ?_
    refine Eq.trans ?_ (parameterEval_pre b k ((component d x).app n w)).symm
    dsimp only [a, d]
    rw [cotensorTranspose_eval, cotensorTranspose_eval]
    have e := congrArg (fun z ↦ component z x) s.w
    rw [component_comp, component_comp, component_parameterMap] at e
    exact congrArg (fun z ↦ z.app n (w, k)) e
  let t := parameterPullbackLift _ _ a d had
  let Q := parameterCorner b p
  let : HasLiftingProperty (hI.to M) Q := hM _ (parameterCorner_projectiveTrivialFibration b p hp)
  let sq : CommSq (hI.to (cotensorDiagram U L)) (hI.to M) Q t := ⟨hI.hom_ext _ _⟩
  let l := Param.fromTensor (cotensorUntranspose sq.lift)
  have hl (x : B) :
      component sq.lift x ≫ component Q x = component t x := by
    rw [← component_comp, sq.fac_right]
  refine ⟨⟨⟨l, ?_, ?_⟩⟩⟩
  · apply hom_ext
    intro x
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨w, k⟩
    have e := congrArg (· ≫ pullback.fst (component (cotensorPost p K) x) (component (cotensorPre V b) x)) (hl x)
    rw [Category.assoc, parameterCorner_fst] at e
    have eRight : component t x ≫ pullback.fst _ _ = component a x := by
      simp only [t, parameterPullbackLift, component, SimplicialPresheaf.Transformation.mapValue_ofAction,
        pullback.lift_fst]
    rw [eRight, component_cotensorPre] at e
    have e' := congrArg (fun (h : _ ⟶ (ihom K).obj (U.presheaf.value x)) ↦ parameterEval k (h.app n w)) e
    rw [NatTrans.comp_app, comp_apply] at e'
    rw [component_comp, NatTrans.comp_app, comp_apply, component_parameterMap]
    dsimp only [l]
    rw [component_fromTensor]
    exact (parameterEval_pre b k ((component sq.lift x).app n w)).symm.trans
      (e'.trans (cotensorTranspose_eval (Param.ofTensor f) x n w k))
  · apply hom_ext
    intro x
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨w, k⟩
    have e := congrArg (· ≫ pullback.snd (component (cotensorPost p K) x) (component (cotensorPre V b) x)) (hl x)
    rw [Category.assoc, parameterCorner_snd] at e
    have eRight : component t x ≫ pullback.snd _ _ = component d x := by
      simp only [t, parameterPullbackLift, component, SimplicialPresheaf.Transformation.mapValue_ofAction,
        pullback.lift_snd]
    rw [eRight, component_cotensorPost] at e
    have e' := congrArg (fun (h : _ ⟶ (ihom L).obj (V.presheaf.value x)) ↦ parameterEval k (h.app n w)) e
    rw [NatTrans.comp_app, comp_apply] at e'
    rw [component_comp, NatTrans.comp_app, comp_apply]
    dsimp only [l]
    rw [component_fromTensor]
    exact (parameterEval_post (component p x) k ((component sq.lift x).app n w)).symm.trans
      (e'.trans (cotensorTranspose_eval (Param.ofTensor g) x n w k))

end ParameterCorner

section RefinedAttachmentMaps

variable {K L : SSet.{u}} {c : C} {G P : SimplicialPresheafDiagram C}
  {b : K ⟶ L} {a : (freeAt c).obj K ⟶ G} {j : (freeAt c).obj L ⟶ P} {i : G ⟶ P}
  (sq : IsPushout ((freeAt c).map b) a j i) (hb : ∀ n, Function.Injective (b.app n))
  (k : ℕ) (A : (attachmentCoefficients (L := L) (k + 1)).Subcomplex)

local notation "arity" => k + 1
local notation "hr" => Nat.succ_pos k

private theorem newLabels_entries (Y : Family C) {n : SimplexCategoryᵒᵖ}
    (w : ∀ q : Fin Y.size, (G.presheaf.value (Y.obj q)).obj n) (l : Fin arity → L.obj n) :
    newLabels sq hb (attachmentFamily Y c arity hr) n (attachmentEntries (i := i) (j := j) Y hr w l) =
      freshSupport b (unorderedCoefficients l) := by
  let Y' := attachmentFamily Y c arity hr
  let f : Family.SurjArrow Y' Y' n := ⟨Family.arrowId Y'.val n, Function.surjective_id⟩
  have he := newLabels_attachmentEntries sq hb hr w l f
  change newLabels sq hb Y' n (fun q ↦ act P (identity (Y'.val.obj q) n)
    (attachmentEntries (i := i) (j := j) Y hr w l q)) = _ at he
  simpa only [act_id] using he

private def attachmentStageEntries (Y : Family C) {n : SimplexCategoryᵒᵖ}
    (w : ∀ q : Fin Y.size, (G.presheaf.value (Y.obj q)).obj n) (l : Fin arity → L.obj n)
    (hl : unorderedCoefficients l ∈ A.obj n) :
    (coefficientStage sq hb k A (attachmentFamily Y c arity hr) : SSet.{u}).obj n := by
  let v := attachmentEntries (i := i) (j := j) Y hr w l
  have hv : (newLabels sq hb (attachmentFamily Y c arity hr) n v).card ≤ arity :=
    (congrArg Finset.card (newLabels_entries sq hb k Y w l)).le.trans (freshSupport_card_le b _)
  refine ⟨⟨v, hv⟩, ?_⟩
  by_cases hex : (newLabels sq hb (attachmentFamily Y c arity hr) n v).card = arity
  · refine Or.inr ⟨hex, ?_⟩
    have hnew : unorderedCoefficients l ∉ (attachmentCoefficientBoundary b arity).obj n := by
      change ¬(freshSupport b (unorderedCoefficients l)).card < arity
      rw [← newLabels_entries sq hb k Y w l]
      exact Nat.not_lt.mpr hex.ge
    obtain ⟨hn, hf⟩ := (notMem_attachmentCoefficientBoundary_iff b _).1 hnew
    have he : tupleCoefficients sq hb hex = unorderedCoefficients l := by
      apply Subtype.ext
      change (newLabels sq hb (attachmentFamily Y c arity hr) n v).val = (unorderedCoefficients l).val
      rw [newLabels_entries sq hb k Y w l]
      apply ((freshSupport b (unorderedCoefficients l)).nodup.ext hn).2
      intro s
      change s ∈ freshSupport b (unorderedCoefficients l) ↔ s ∈ unorderedCoefficients l
      rw [mem_freshSupport]
      exact ⟨And.left, fun h ↦ ⟨h, hf _ h⟩⟩
    exact he.symm ▸ hl
  · exact Or.inl (Nat.lt_succ_iff.mp (lt_of_le_of_ne hv hex))

/-- Evaluate the ordered coefficient maps on the same parameter simplex. -/
abbrev attachmentLabelsAt {D : SSet.{u}} (labels : Fin arity → (D ⟶ L))
    (n : SimplexCategoryᵒᵖ) (d : D.obj n) (p : Fin arity) : L.obj n :=
  (labels p).app n d

variable {D : SSet.{u}}

private theorem attachmentStageEntries_map
    (labels : Fin arity → (D ⟶ L))
    (h : ∀ n (d : D.obj n), unorderedCoefficients (L := L) (n := n) (attachmentLabelsAt k labels n d) ∈ A.obj n)
    (Y : Family C) {m n : SimplexCategoryᵒᵖ} (d : m ⟶ n)
    (w : ∀ q : Fin Y.size, (G.presheaf.value (Y.obj q)).obj m) (v : D.obj m) :
    (coefficientStage sq hb k A (attachmentFamily Y c arity hr) : SSet.{u}).map d
        (attachmentStageEntries sq hb k A Y w (attachmentLabelsAt k labels m v) (h m v)) =
      attachmentStageEntries sq hb k A Y (fun q ↦ (G.presheaf.value (Y.obj q)).map d (w q))
        (attachmentLabelsAt k labels n (D.map d v)) (h n (D.map d v)) := by
  apply Subtype.ext
  apply Subtype.ext
  funext q
  have he : attachmentLabelsAt k labels n (D.map d v) = (fun p ↦ L.map d (attachmentLabelsAt k labels m v p)) :=
    funext fun p ↦ (labels p).naturality_apply d v
  change (P.presheaf.value ((attachmentFamily Y c arity hr).val.obj q)).map d
    (attachmentEntry (i := i) (j := j) Y w (attachmentLabelsAt k labels m v) (finSumFinEquiv.symm q)) =
    attachmentEntry (i := i) (j := j) Y _ (attachmentLabelsAt k labels n (D.map d v)) (finSumFinEquiv.symm q)
  rw [he]
  exact attachmentEntry_map Y d w (attachmentLabelsAt k labels m v) (finSumFinEquiv.symm q)

/-- A coefficient simplex with no old positions uses an actual free diagram on
the family of fresh positions. -/
@[no_expose] def allFreshAttachment (labels : Fin arity → (D ⟶ L))
    (h : ∀ n (d : D.obj n), unorderedCoefficients (L := L) (n := n) (attachmentLabelsAt k labels n d) ∈ A.obj n) :
    (freeAt (attachmentFamily (⟨0, Fin.elim0⟩ : Family C) c arity hr)).obj D ⟶
      coefficientStageDiagram sq hb k A :=
  ((freeAtAdjunction _).homEquiv _ _).symm
    { app n := ↾fun v ↦ attachmentStageEntries sq hb k A ⟨0, Fin.elim0⟩
        (fun q ↦ Fin.elim0 q) (attachmentLabelsAt k labels n v) (h n v)
      naturality m n d := by
        apply ConcreteCategory.hom_ext
        intro v
        let Y : Family C := ⟨0, Fin.elim0⟩
        have he : (fun q : Fin Y.size ↦ (G.presheaf.value (Y.obj q)).map d (Fin.elim0 q)) =
            (fun q ↦ Fin.elim0 q) := funext fun q ↦ Fin.elim0 q
        have eq := (attachmentStageEntries_map sq hb k A labels h Y d (fun q ↦ Fin.elim0 q) v).symm
        rw [he] at eq
        exact eq }

/-- The parameterized attaching map on the nonempty old families, prior to left
Kan extension along the shift. -/
@[no_expose] def shiftedAttachmentParam (labels : Fin arity → (D ⟶ L))
    (h : ∀ n (d : D.obj n), unorderedCoefficients (L := L) (n := n) (attachmentLabelsAt k labels n d) ∈ A.obj n) :
    Param D (E G) ((restrict (attachmentShift c arity hr)).obj (coefficientStageDiagram sq hb k A)) :=
  Param.ofDegreewise
    (fun Y n d w ↦ attachmentStageEntries sq hb k A Y.val ((extensionValueIso G Y).hom.app n w)
      (attachmentLabelsAt k labels n d) (h n d))
    (fun Y {m n} d v w ↦ by
      have e := (extensionValueIso G Y).hom.naturality_apply d w
      change _ = attachmentStageEntries sq hb k A Y.val
        ((extensionValueIso G Y).hom.app n (((E G).presheaf.value Y).map d w)) _ _
      rw [e]
      exact attachmentStageEntries_map sq hb k A labels h Y.val d ((extensionValueIso G Y).hom.app m w) v)
    (fun {X Y} n f v w ↦ by
      have e : (extensionValueIso G X).hom.app n (act (E G) f w) =
          fun p ↦ act G (f.val.hom p) ((extensionValueIso G Y).hom.app n w (f.val.index p)) := by
        obtain ⟨v, rfl⟩ := ((isIso_iff_bijective ((extensionValueIso G Y).inv.app n)).mp inferInstance).2 w
        rw [Iso.inv_hom_id_app_apply]
        exact funext (E_act G f v)
      rw [e]
      have act_eq := restrict_act (attachmentShift c arity hr) (coefficientStageDiagram sq hb k A) f
        (attachmentStageEntries sq hb k A Y.val ((extensionValueIso G Y).hom.app n w)
          (attachmentLabelsAt k labels n v) (h n v))
      refine act_eq.trans ?_
      apply Subtype.ext
      apply Subtype.ext
      funext p
      exact (coefficientStageDiagram_act sq hb k A (appendArrow c arity hr f) _ p).trans
        (attachmentEntries_act_shift hr f _ _ p))

/-- The attaching map for nonempty old families, obtained by the enriched
extension–restriction adjunction. The free diagram in `allFreshAttachment`
supplies the empty old family. -/
@[no_expose] def shiftedAttachment (labels : Fin arity → (D ⟶ L))
    (h : ∀ n (d : D.obj n), unorderedCoefficients (L := L) (n := n) (attachmentLabelsAt k labels n d) ∈ A.obj n) :
    (extend (attachmentShift c arity hr)).obj ((tensorSimplicialParameter (E G)).obj D) ⟶
      coefficientStageDiagram sq hb k A :=
  ((extendAdjunction (attachmentShift c arity hr)).homEquiv _ _).symm
    (Param.fromTensor (shiftedAttachmentParam sq hb k A labels h))

private theorem shiftedAttachment_representative
    (labels : Fin arity → (D ⟶ L))
    (h : ∀ n (d : D.obj n), unorderedCoefficients (L := L) (n := n) (attachmentLabelsAt k labels n d) ∈ A.obj n)
    {X Y : Family.NonemptyFamily C} {n : SimplexCategoryᵒᵖ}
    (f : Family.SurjArrow X (attachmentFamily Y.val c arity hr) n)
    (w : ((E G).presheaf.value Y).obj n) (d : D.obj n) (p : Fin X.val.size) :
    ((component (shiftedAttachment sq hb k A labels h) X).app n
      (Quot.mk (Balance (attachmentShift c arity hr) ((tensorSimplicialParameter (E G)).obj D).presheaf X n)
        ⟨Y, f, (w, d)⟩)).val.val p =
    act P (f.val.hom p) (attachmentEntries (i := i) (j := j) Y.val hr
      ((extensionValueIso G Y).hom.app n w) (attachmentLabelsAt k labels n d) (f.val.index p)) := by
  rw [shiftedAttachment, extendAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  change ((component (extensionLift (attachmentShift c arity hr)
    (Param.fromTensor (shiftedAttachmentParam sq hb k A labels h))) X).app n
    (Quot.mk (Balance (attachmentShift c arity hr) ((tensorSimplicialParameter (E G)).obj D).presheaf X n)
      ⟨Y, f, (w, d)⟩)).val.val p = _
  rw [extensionLift_component]
  change (act (coefficientStageDiagram sq hb k A) f
    ((component (Param.fromTensor (shiftedAttachmentParam sq hb k A labels h)) Y).app n (w, d))).val.val p = _
  rw [Param.fromTensor, component, SimplicialPresheaf.Transformation.mapValue_ofAction]
  exact coefficientStageDiagram_act sq hb k A f _ p

private theorem allFreshAttachment_representative
    (labels : Fin arity → (D ⟶ L))
    (h : ∀ n (d : D.obj n), unorderedCoefficients (L := L) (n := n) (attachmentLabelsAt k labels n d) ∈ A.obj n)
    {X : Family.NonemptyFamily C} {n : SimplexCategoryᵒᵖ}
    (f : Family.SurjArrow X (attachmentFamily (⟨0, Fin.elim0⟩ : Family C) c arity hr) n)
    (d : D.obj n) (p : Fin X.val.size) :
    ((component (allFreshAttachment sq hb k A labels h) X).app n (d, f)).val.val p =
    act P (f.val.hom p) (attachmentEntries (i := i) (j := j) ⟨0, Fin.elim0⟩ hr
      (fun q ↦ Fin.elim0 q) (attachmentLabelsAt k labels n d) (f.val.index p)) := by
  let Y : Family C := ⟨0, Fin.elim0⟩
  let s : D ⟶ (coefficientStageDiagram sq hb k A).presheaf.value (attachmentFamily Y c arity hr) :=
    { app n := ↾fun v ↦ attachmentStageEntries sq hb k A Y (fun q ↦ Fin.elim0 q)
        (attachmentLabelsAt k labels n v) (h n v)
      naturality m n e := by
        apply ConcreteCategory.hom_ext
        intro v
        have he : (fun q : Fin Y.size ↦ (G.presheaf.value (Y.obj q)).map e (Fin.elim0 q)) =
            (fun q ↦ Fin.elim0 q) := funext fun q ↦ Fin.elim0 q
        have eq := (attachmentStageEntries_map sq hb k A labels h Y e (fun q ↦ Fin.elim0 q) v).symm
        rw [he] at eq
        exact eq }
  let z : (((freeAt (C := Family.envelopeNonempty C) (attachmentFamily Y c arity hr)).obj D).presheaf.value X).obj n := (d, f)
  rw [allFreshAttachment, freeAtAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  change ((component (freeLift (C := Family.envelopeNonempty C) (F := coefficientStageDiagram sq hb k A) (attachmentFamily Y c arity hr) s) X).app n z).val.val p = _
  rw [freeLift_component]
  exact coefficientStageDiagram_act sq hb k A f _ p

end RefinedAttachmentMaps

/-- A Kan extension along a shift by a positive number of coordinates inside
the nonempty envelope has empty value at every singleton. Every representative
would require a surjection from one position to at least two positions. -/
theorem shiftExtension_singleton_isEmpty
    (ψ : Family.envelopeNonempty C ⟶ Family.envelopeNonempty C)
    (hψ : ∀ Y, 1 < (ψ.obj Y).val.size)
    (M : SimplicialPresheafDiagram (Family.envelopeNonempty C)) (c : C)
    (n : SimplexCategoryᵒᵖ) :
    IsEmpty (((extend ψ).obj M).presheaf.value ((Family.singletonNonempty C).obj c) |>.obj n) := by
  refine ⟨fun v ↦ ?_⟩
  change Coend ψ M.presheaf ((Family.singletonNonempty C).obj c) n at v
  refine Quot.inductionOn v ?_
  rintro ⟨Y, f, _⟩
  have hi := Fintype.card_le_of_surjective f.val.index f.property
  have hsize : (ψ.obj Y).val.size ≤ 1 := by
    simpa only [Fintype.card_fin, Family.singletonNonempty, Family.single] using hi
  exact (not_lt_of_ge hsize) (hψ Y)



section Filtered

variable {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J]
    {D : J ⥤ SimplicialPresheafDiagram C} {s : Cocone D}

abbrev degreeValue (x : C) (n : SimplexCategoryᵒᵖ) :=
  evaluateAt x ⋙ (CategoryTheory.evaluation _ (Type u)).obj n

private abbrev tupleEquiv (F : SimplicialPresheafDiagram C) (X : Family.NonemptyFamily C)
    (n : SimplexCategoryᵒᵖ) :
    ((E F).presheaf.value X).obj n ≃ (∀ p : Fin X.val.size, (F.presheaf.value (X.val.obj p)).obj n) :=
  (((CategoryTheory.evaluation _ (Type u)).obj n).mapIso (extensionValueIso F X)).toEquiv

private theorem tupleEquiv_map {F G : SimplicialPresheafDiagram C} (a : F ⟶ G)
    (X : Family.NonemptyFamily C) (n : SimplexCategoryᵒᵖ)
    (v : ((E F).presheaf.value X).obj n) (p : Fin X.val.size) :
    tupleEquiv G X n ((component (extension.map a) X).app n v) p =
      (component a (X.val.obj p)).app n (tupleEquiv F X n v p) := by
  obtain ⟨v, rfl⟩ := (tupleEquiv F X n).symm.surjective v
  rw [Equiv.apply_symm_apply]
  exact extension_component a X n v p

/-- Filtered colimits commute with the actual tuple map, at every object and
simplicial degree of the nonempty envelope. -/
@[no_expose] def extensionFilteredColimitAt (hs : IsColimit s) (X : Family.NonemptyFamily C)
    (n : SimplexCategoryᵒᵖ) :
    IsColimit ((degreeValue X n).mapCocone (extension.mapCocone s)) := by
  classical
  let t := (degreeValue X n).mapCocone (extension.mapCocone s)
  have coord (p : Fin X.val.size) : IsColimit ((degreeValue (X.val.obj p) n).mapCocone s) := by
    let : PreservesColimitsOfShape J (evaluateAt (X.val.obj p)) :=
      preservesColimitsOfShape_valueFunctor _
    exact isColimitOfPreserves ((CategoryTheory.evaluation _ (Type u)).obj n)
      (isColimitOfPreserves (evaluateAt (X.val.obj p)) hs)
  refine Types.FilteredColimit.isColimitOf' _ t ?_ ?_
  · intro v
    have hv (p : Fin X.val.size) := Types.jointly_surjective_of_isColimit (coord p)
      (tupleEquiv s.pt X n v p)
    choose jp a ha using hv
    let c := IsFiltered.cocone (Discrete.functor jp)
    let w (p : Fin X.val.size) :=
      (component (D.map (c.ι.app ⟨p⟩)) (X.val.obj p)).app n (a p)
    refine ⟨c.pt, (tupleEquiv (D.obj c.pt) X n).symm w, ?_⟩
    apply (tupleEquiv s.pt X n).injective
    funext p
    change tupleEquiv s.pt X n v p =
      tupleEquiv s.pt X n ((component (extension.map (s.ι.app c.pt)) X).app n
        ((tupleEquiv (D.obj c.pt) X n).symm w)) p
    symm
    calc
      _ = (component (s.ι.app c.pt) (X.val.obj p)).app n
            (tupleEquiv (D.obj c.pt) X n ((tupleEquiv (D.obj c.pt) X n).symm w) p) :=
        tupleEquiv_map (s.ι.app c.pt) X n _ p
      _ = (component (s.ι.app c.pt) (X.val.obj p)).app n (w p) := by rw [Equiv.apply_symm_apply]
      _ = _ := by
        have eq := congrArg (fun z ↦ component z (X.val.obj p)) (s.w (c.ι.app ⟨p⟩))
        rw [component_comp] at eq
        exact (congrArg (fun z ↦ z.app n (a p)) eq).trans (ha p)
  · intro j v w eq
    have he (p : Fin X.val.size) :
        (component (s.ι.app j) (X.val.obj p)).app n (tupleEquiv (D.obj j) X n v p) =
        (component (s.ι.app j) (X.val.obj p)).app n (tupleEquiv (D.obj j) X n w p) := by
      change (component (extension.map (s.ι.app j)) X).app n v =
        (component (extension.map (s.ι.app j)) X).app n w at eq
      exact (tupleEquiv_map (s.ι.app j) X n v p).symm.trans
        ((congrArg (fun v ↦ tupleEquiv s.pt X n v p) eq).trans
          (tupleEquiv_map (s.ι.app j) X n w p))
    have hre (p : Fin X.val.size) := (Types.FilteredColimit.isColimit_eq_iff'
      (coord p) (tupleEquiv (D.obj j) X n v p) (tupleEquiv (D.obj j) X n w p)).mp (he p)
    choose jp f hf using hre
    obtain ⟨k, g, h, hh⟩ := IsFiltered.wideSpan f
    refine ⟨k, g, ?_⟩
    apply (tupleEquiv (D.obj k) X n).injective
    funext p
    change tupleEquiv (D.obj k) X n ((component (extension.map (D.map g)) X).app n v) p =
      tupleEquiv (D.obj k) X n ((component (extension.map (D.map g)) X).app n w) p
    rw [tupleEquiv_map (D.map g) X n v p, tupleEquiv_map (D.map g) X n w p,
      ← hh p, D.map_comp, component_comp]
    exact congrArg ((component (D.map (h p)) (X.val.obj p)).app n) (hf p)


/-- Pointwise colimits of enriched presheaves detect the enriched colimit:
naturality of the induced map is checked on the jointly surjective cocone legs. -/
private def isColimitOfValues {B : SmallSimplicialCategory.{u}} {J' : Type v} [Category.{w} J']
    [HasColimitsOfShape J' (Type u)] {T : J' ⥤ SimplicialPresheafDiagram B} (t : Cocone T)
    (ht : ∀ x, IsColimit ((evaluateAt x).mapCocone t)) : IsColimit t := by
  let desc (q : Cocone T) (x : B) :=
    (ht x).desc ((evaluateAt x).mapCocone q)
  have facet (q : Cocone T) (x : B) (k : J') :
      component (t.ι.app k) x ≫ desc q x = component (q.ι.app k) x :=
    (ht x).fac _ k
  let lift (q : Cocone T) : t.pt ⟶ q.pt :=
    SimplicialPresheaf.Transformation.ofAction (desc q) (fun x y ↦ by
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      rintro ⟨f, v⟩
      obtain ⟨k, v, rfl⟩ := Types.jointly_surjective_of_isColimit
        (isColimitOfPreserves ((CategoryTheory.evaluation _ (Type u)).obj n) (ht y)) v
      have facAt (w : B) (a : ((T.obj k).presheaf.value w).obj n) :
          (desc q w).app n ((component (t.ι.app k) w).app n a) =
            (component (q.ι.app k) w).app n a :=
        congrArg (fun z ↦ z.app n a) (facet q w k)
      change (desc q x).app n (act t.pt f ((component (t.ι.app k) y).app n v)) =
        act q.pt f ((desc q y).app n ((component (t.ι.app k) y).app n v))
      calc
        _ = (desc q x).app n ((component (t.ι.app k) x).app n (act (T.obj k) f v)) :=
          congrArg ((desc q x).app n) (component_act (t.ι.app k) f v).symm
        _ = (component (q.ι.app k) x).app n (act (T.obj k) f v) := facAt x _
        _ = _ := (component_act (q.ι.app k) f v).trans (congrArg (act q.pt f) (facAt y v).symm))
  have lift_component (q : Cocone T) (x : B) : component (lift q) x = desc q x :=
    SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _
  exact
    { desc := lift
      fac := fun q j ↦ by
        apply hom_ext
        intro x
        rw [component_comp, lift_component, facet]
      uniq := fun q m hm ↦ by
        apply hom_ext
        intro x
        rw [lift_component]
        refine (ht x).uniq ((evaluateAt x).mapCocone q) (component m x) (fun j ↦ ?_)
        change component (t.ι.app j) x ≫ component m x = component (q.ι.app j) x
        rw [← component_comp, hm j] }

/-- The literal extension preserves filtered colimits of small enriched diagrams. -/
@[no_expose] def extensionFilteredColimit (hs : IsColimit s) :
    IsColimit (extension.mapCocone s) :=
  isColimitOfValues _ (fun X ↦ evaluationJointlyReflectsColimits _
    (fun n ↦ extensionFilteredColimitAt hs X n))

end Filtered

section FiltrationColimit

variable {K L : SSet.{u}} {c : C} {G P : SimplicialPresheafDiagram C}
  {b : K ⟶ L} {a : (freeAt c).obj K ⟶ G}
  {j : (freeAt c).obj L ⟶ P} {i : G ⟶ P}
  (sq : IsPushout ((freeAt c).map b) a j i)
  (hb : ∀ n, Function.Injective (b.app n))

/-- The natural-number chain of the actual attachment stages. -/
@[no_expose] def filtrationDiagram : ℕ ⥤ SimplicialPresheafDiagram (Family.envelopeNonempty C) where
  obj := filtration sq hb
  map f := filtrationInclusion sq hb (leOfHom f)
  map_id k := by
    apply hom_ext
    intro X
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro v
    rw [filtrationInclusion_value, component_id]
    rfl
  map_comp f g := by
    apply hom_ext
    intro X
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro v
    rw [component_comp, NatTrans.comp_app, comp_apply,
      filtrationInclusion_value, filtrationInclusion_value, filtrationInclusion_value]

/-- The filtration cocone has the literal extension as its vertex and the original inclusions. -/
@[no_expose] def filtrationCocone : Cocone (filtrationDiagram sq hb) where
  pt := E P
  ι := {
    app := filtrationToExtension sq hb
    naturality k l h := by
      change filtrationInclusion sq hb (leOfHom h) ≫ filtrationToExtension sq hb l =
        filtrationToExtension sq hb k ≫ 𝟙 _
      rw [Category.comp_id]
      apply hom_ext
      intro X
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      intro v
      rw [component_comp, NatTrans.comp_app, comp_apply]
      rw [filtrationInclusion_value, filtrationToExtension_value, filtrationToExtension_value] }

/-- Every tuple occurs in the stage counted by its distinct fresh labels. -/
@[no_expose] def filtrationIsColimit : IsColimit (filtrationCocone sq hb) := by
  apply isColimitOfValues
  intro X
  apply evaluationJointlyReflectsColimits
  intro n
  refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · intro v
    obtain ⟨w, rfl⟩ := ((isIso_iff_bijective ((extensionValueIso P X).inv.app n)).mp inferInstance).2 v
    refine ⟨(newLabels sq hb X n w).card, ⟨w, le_rfl⟩, ?_⟩
    change _ = (component (filtrationToExtension sq hb _) X).app n _
    rw [filtrationToExtension_value]
  · intro k v w h
    exact ⟨k, 𝟙 _, congrArg _ (filtrationToExtension_injective sq hb k X n h)⟩

/-- The attachment arrow is the countable composite from stage zero to the extension. -/
@[no_expose] def filtrationTransfiniteComposition :
    TransfiniteCompositionOfShape ℕ (extension.map i) where
  F := filtrationDiagram sq hb
  isoBot := (filtrationZeroIso sq hb).symm
  incl := (filtrationCocone sq hb).ι
  isColimit := filtrationIsColimit sq hb
  fac := by
    apply hom_ext
    intro X
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro v
    rw [component_comp, NatTrans.comp_app, comp_apply]
    change (component (filtrationToExtension sq hb 0) X).app n
      ((component (extensionToFiltrationZero sq hb) X).app n v) = _
    exact (congrArg ((component (filtrationToExtension sq hb 0) X).app n)
      (extensionToFiltrationZero_value sq hb X n v)).trans (oldTuple_over sq hb X n v)

/-- Projective cofibrancy propagates through the original attachment once the
actual successor inclusions have the projective lifting property. -/
theorem extension_attachment_of_projectiveSuccessors
    (step : ∀ k, projectiveCofibrations (Family.envelopeNonempty C)
      (filtrationInclusion sq hb (Nat.le_succ k))) :
    projectiveCofibrations (Family.envelopeNonempty C) (extension.map i) := by
  apply MorphismProperty.IsStableUnderTransfiniteCompositionOfShape.le (J := ℕ)
  exact ⟨⟨filtrationTransfiniteComposition sq hb, fun k _ ↦ step k⟩⟩

abbrev coefficientSkeleton (k d : ℕ) : (attachmentCoefficients (L := L) (k + 1)).Subcomplex :=
  SSet.skeletonOfMono (attachmentCoefficientBoundary b (k + 1)).ι d

private theorem coefficientSkeleton_zero (k : ℕ) :
    coefficientSkeleton (b := b) k 0 = attachmentCoefficientBoundary b (k + 1) := by
  simp [coefficientSkeleton]

private theorem coefficientStageInclusion_value (k : ℕ)
    {A B : (attachmentCoefficients (L := L) (k + 1)).Subcomplex} (h : A ≤ B)
    (X : Family.NonemptyFamily C) (n : SimplexCategoryᵒᵖ)
    (v : (coefficientStage sq hb k A X : SSet.{u}).obj n) :
    ((component (coefficientStageInclusion sq hb k h) X).app n v).val = v.val := by
  rw [coefficientStageInclusion, component, SimplicialPresheaf.Transformation.mapValue_ofAction]
  rfl

private theorem coefficientStageToSuccessor_value (k : ℕ)
    (A : (attachmentCoefficients (L := L) (k + 1)).Subcomplex)
    (X : Family.NonemptyFamily C) (n : SimplexCategoryᵒᵖ)
    (v : (coefficientStage sq hb k A X : SSet.{u}).obj n) :
    (component (coefficientStageToSuccessor sq hb k A) X).app n v = v.val := by
  rw [coefficientStageToSuccessor, component, SimplicialPresheaf.Transformation.mapValue_ofAction]
  rfl

/-- Refine one successor by the relative skeleta of its coefficient boundary. -/
@[no_expose] def coefficientFiltration (k : ℕ) : ℕ ⥤ SimplicialPresheafDiagram (Family.envelopeNonempty C) where
  obj d := coefficientStageDiagram sq hb k (coefficientSkeleton (b := b) k d)
  map f := coefficientStageInclusion sq hb k
    ((SSet.skeletonOfMono (attachmentCoefficientBoundary b (k + 1)).ι).monotone (leOfHom f))
  map_id d := by
    apply hom_ext
    intro X
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro v
    apply Subtype.ext
    rw [coefficientStageInclusion_value, component_id]
    rfl
  map_comp f g := by
    apply hom_ext
    intro X
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro v
    apply Subtype.ext
    rw [component_comp, NatTrans.comp_app, comp_apply, coefficientStageInclusion_value,
      coefficientStageInclusion_value, coefficientStageInclusion_value]

private def coefficientFiltrationCocone (k : ℕ) : Cocone (coefficientFiltration sq hb k) where
  pt := filtration sq hb (k + 1)
  ι := {
    app d := coefficientStageToSuccessor sq hb k (coefficientSkeleton (b := b) k d)
    naturality s t f := by
      change coefficientStageInclusion sq hb k
        ((SSet.skeletonOfMono (attachmentCoefficientBoundary b (k + 1)).ι).monotone (leOfHom f)) ≫ coefficientStageToSuccessor sq hb k
        (coefficientSkeleton (b := b) k t) =
        coefficientStageToSuccessor sq hb k (coefficientSkeleton (b := b) k s) ≫ 𝟙 _
      rw [Category.comp_id]
      apply hom_ext
      intro X
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      intro v
      rw [component_comp, NatTrans.comp_app, comp_apply, coefficientStageToSuccessor_value,
        coefficientStageInclusion_value, coefficientStageToSuccessor_value] }

private def coefficientFiltrationIsColimit (k : ℕ) : IsColimit (coefficientFiltrationCocone sq hb k) := by
  apply isColimitOfValues
  intro X
  apply evaluationJointlyReflectsColimits
  intro n
  refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · intro v
    have hex : ∃ d : ℕ, v ∈ (coefficientStage sq hb k (coefficientSkeleton (b := b) k d) X).obj n := by
      change (filtrationValue sq hb (k + 1) X).obj n at v
      by_cases h : (newLabels sq hb X n v.val).card ≤ k
      · exact ⟨0, Or.inl h⟩
      · have he := le_antisymm v.property (Nat.lt_of_not_ge h)
        have htop : tupleCoefficients sq hb he ∈
            (⨆ d : ℕ, coefficientSkeleton (b := b) k d).obj n := by
          rw [SSet.iSup_skeletonOfMono]
          exact Set.mem_univ _
        rw [Subfunctor.iSup_obj, Set.mem_iUnion] at htop
        obtain ⟨d, hd⟩ := htop
        exact ⟨d, Or.inr ⟨he, hd⟩⟩
    obtain ⟨d, hd⟩ := hex
    refine ⟨d, ⟨v, hd⟩, ?_⟩
    exact (coefficientStageToSuccessor_value sq hb k _ X n ⟨v, hd⟩).symm
  · intro d v w h
    have he : v.val = w.val :=
      (coefficientStageToSuccessor_value sq hb k _ X n v).symm.trans
        (h.trans (coefficientStageToSuccessor_value sq hb k _ X n w))
    exact ⟨d, 𝟙 _, congrArg _ (Subtype.ext he)⟩

private def coefficientFiltrationIsoBot (k : ℕ) :
    (coefficientFiltration sq hb k).obj ⊥ ≅ filtration sq hb k :=
  eqToIso (congrArg (coefficientStageDiagram sq hb k) (coefficientSkeleton_zero (b := b) k)) ≪≫
    (coefficientStageBoundaryIso sq hb k).symm

/-- The inclusion of two successive label stages is the composite of the
relative coefficient skeleta, with the original inclusion as structure map. -/
@[no_expose] def coefficientFiltrationTransfiniteComposition (k : ℕ) :
    TransfiniteCompositionOfShape ℕ (filtrationInclusion sq hb (Nat.le_succ k)) where
  F := coefficientFiltration sq hb k
  isoBot := coefficientFiltrationIsoBot sq hb k
  incl := (coefficientFiltrationCocone sq hb k).ι
  isColimit := coefficientFiltrationIsColimit sq hb k
  fac := by
    have h (A B : (attachmentCoefficients (L := L) (k + 1)).Subcomplex) (he : A = B) :
        (eqToIso (congrArg (coefficientStageDiagram sq hb k) he)).inv ≫
          coefficientStageToSuccessor sq hb k A = coefficientStageToSuccessor sq hb k B := by
      subst B
      simp
    change ((coefficientStageBoundaryIso sq hb k).hom ≫
      (eqToIso (congrArg (coefficientStageDiagram sq hb k) (coefficientSkeleton_zero (b := b) k))).inv) ≫
        coefficientStageToSuccessor sq hb k (coefficientSkeleton (b := b) k 0) = _
    rw [Category.assoc, h _ _ (coefficientSkeleton_zero (b := b) k)]
    exact coefficientStage_comp sq hb k _

/-- The relative coefficient steps suffice for projective cofibrancy of the
original successor inclusion. -/
theorem filtrationSuccessor_of_coefficientSteps (k : ℕ)
    (hs : ∀ d, projectiveCofibrations (Family.envelopeNonempty C)
      (coefficientStageInclusion sq hb k
        ((SSet.skeletonOfMono (attachmentCoefficientBoundary b (k + 1)).ι).monotone (Nat.le_succ d)))) :
    projectiveCofibrations (Family.envelopeNonempty C) (filtrationInclusion sq hb (Nat.le_succ k)) := by
  apply MorphismProperty.IsStableUnderTransfiniteCompositionOfShape.le (J := ℕ)
  exact ⟨⟨coefficientFiltrationTransfiniteComposition sq hb k, fun d _ ↦ hs d⟩⟩

end FiltrationColimit

section CoefficientCells

variable {K L : SSet.{u}} {c : C} {G P : SimplicialPresheafDiagram C}
  {b : K ⟶ L} {a : (freeAt c).obj K ⟶ G} {j : (freeAt c).obj L ⟶ P} {i : G ⟶ P}
  (sq : IsPushout ((freeAt c).map b) a j i) (hb : ∀ n, Function.Injective (b.app n))
  (k d : ℕ)

/-- The two cell domains for each relative coefficient simplex record whether
the old family is empty or nonempty. -/
abbrev CoefficientAttachmentIndex (b : K ⟶ L) (k d : ℕ) :=
  Bool × SSet.relativeCellComplexOfMono.Cell (attachmentCoefficientBoundary b (k + 1)).ι d

private abbrev allFreshAt (c : C) (k : ℕ) :=
  attachmentFamily (⟨0, Fin.elim0⟩ : Family C) c (k + 1) (Nat.succ_pos k)

private abbrev shiftedParameter (G : SimplicialPresheafDiagram C) (c : C) (k : ℕ) :=
  tensorSimplicialParameter (E G) ⋙ extend (attachmentShift c (k + 1) (Nat.succ_pos k))

/-- The two types of actual boundary map, indexed by the old-family case. -/
@[no_expose] def coefficientCellFunctor (G : SimplicialPresheafDiagram C) (c : C) (k : ℕ) (old : Bool) :
    SSet.{u} ⥤ SimplicialPresheafDiagram (Family.envelopeNonempty C) :=
  match old with
  | false => freeAt (allFreshAt c k)
  | true => shiftedParameter G c k

/-- A fixed ordering of the chosen relative coefficient simplex. -/
def coefficientCellLabels
    (s : SSet.relativeCellComplexOfMono.Cell (attachmentCoefficientBoundary b (k + 1)).ι d) :
    Fin (k + 1) → ((Δ[d] : SSet.{u}) ⟶ L) :=
  (attachmentCoefficient_cell_ordering b s).choose

private theorem coefficientCellLabels_eq
    (s : SSet.relativeCellComplexOfMono.Cell (attachmentCoefficientBoundary b (k + 1)).ι d)
    (n : SimplexCategoryᵒᵖ) (v : (Δ[d] : SSet.{u}).obj n) :
    unorderedCoefficients (attachmentLabelsAt k (coefficientCellLabels k d s) n v) = s.map.app n v :=
  (attachmentCoefficient_cell_ordering b s).choose_spec n v

private theorem coefficientCellLabels_top
    (s : SSet.relativeCellComplexOfMono.Cell (attachmentCoefficientBoundary b (k + 1)).ι d)
    (n : SimplexCategoryᵒᵖ) (v : (Δ[d] : SSet.{u}).obj n) :
    unorderedCoefficients (attachmentLabelsAt k (coefficientCellLabels k d s) n v) ∈
      (coefficientSkeleton (b := b) k (d + 1)).obj n := by
  rw [coefficientCellLabels_eq]
  exact s.range_map_le n ⟨v, rfl⟩

private theorem coefficientCellLabels_boundary
    (s : SSet.relativeCellComplexOfMono.Cell (attachmentCoefficientBoundary b (k + 1)).ι d)
    (n : SimplexCategoryᵒᵖ) (v : (∂Δ[d] : SSet.{u}).obj n) :
    unorderedCoefficients (attachmentLabelsAt k (fun p ↦ (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι ≫
      coefficientCellLabels k d s p) n v) ∈ (coefficientSkeleton (b := b) k d).obj n := by
  change unorderedCoefficients (attachmentLabelsAt k (coefficientCellLabels k d s) n v.val) ∈ _
  rw [coefficientCellLabels_eq]
  change v.val ∈ ((coefficientSkeleton (b := b) k d).preimage s.map).obj n
  rw [attachmentCoefficient_cell_boundary b s]
  exact v.property

/-- The actual map from one coefficient cell to the refined successor stage. -/
@[no_expose] def coefficientCellInterior (s : CoefficientAttachmentIndex b k d) :
    (coefficientCellFunctor G c k s.1).obj (Δ[d] : SSet.{u}) ⟶
      coefficientStageDiagram sq hb k (coefficientSkeleton (b := b) k (d + 1)) :=
  match s with
  | ⟨false, t⟩ => allFreshAttachment sq hb k _ (coefficientCellLabels k d t) (coefficientCellLabels_top k d t)
  | ⟨true, t⟩ => shiftedAttachment sq hb k _ (coefficientCellLabels k d t) (coefficientCellLabels_top k d t)

/-- The actual boundary map into the preceding coefficient skeleton. -/
@[no_expose] def coefficientCellBoundary (s : CoefficientAttachmentIndex b k d) :
    (coefficientCellFunctor G c k s.1).obj (∂Δ[d] : SSet.{u}) ⟶
      coefficientStageDiagram sq hb k (coefficientSkeleton (b := b) k d) :=
  match s with
  | ⟨false, t⟩ => allFreshAttachment sq hb k _ (fun p ↦ (∂Δ[d]).ι ≫ coefficientCellLabels k d t p)
      (coefficientCellLabels_boundary k d t)
  | ⟨true, t⟩ => shiftedAttachment sq hb k _ (fun p ↦ (∂Δ[d]).ι ≫ coefficientCellLabels k d t p)
      (coefficientCellLabels_boundary k d t)

/-- Each coefficient simplex newly admitted by a relative skeleton is supplied
by a characteristic simplex of the corresponding dimension. -/
private theorem coefficientSkeleton_cellCover {K L : SSet.{u}} {b : K ⟶ L} {k d : ℕ}
    {n : SimplexCategoryᵒᵖ} {s : Sym (L.obj n) (k + 1)}
    (h : s ∈ (coefficientSkeleton (b := b) k (d + 1)).obj n)
    (h' : s ∉ (coefficientSkeleton (b := b) k d).obj n) :
    ∃ (cell : SSet.relativeCellComplexOfMono.Cell (attachmentCoefficientBoundary b (k + 1)).ι d)
      (v : (Δ[d] : SSet.{u}).obj n), cell.map.app n v = s := by
  change s ∈ (SSet.skeletonOfMono (attachmentCoefficientBoundary b (k + 1)).ι (d + 1)).obj n at h
  rw [SSet.skeletonOfMono_succ] at h
  change s ∈ (coefficientSkeleton (b := b) k d).obj n ∪ _ at h
  rw [Set.mem_union] at h
  rcases h with h | h
  · exact False.elim (h' h)
  · simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at h
    obtain ⟨x, hx, hs⟩ := h
    let cell : SSet.relativeCellComplexOfMono.Cell (attachmentCoefficientBoundary b (k + 1)).ι d :=
      ⟨x.val, x.property, hx⟩
    have he : s ∈ (SSet.Subcomplex.range cell.map).obj n := by
      simpa only [SSet.Subcomplex.range_eq_ofSimplex, SSet.relativeCellComplexOfMono.Cell.map,
        Equiv.apply_symm_apply, cell] using hs
    exact ⟨cell, (he : s ∈ Set.range (cell.map.app n))⟩

/-- Outside the preceding coefficient skeleton, the actual tuple is represented
by a relative characteristic simplex and the corresponding old and fresh data. -/
theorem coefficientStage_cellCover {X : Family.NonemptyFamily C} (n : SimplexCategoryᵒᵖ)
    (v : (coefficientStage sq hb k (coefficientSkeleton (b := b) k (d + 1)) X : SSet.{u}).obj n)
    (hv : v.val ∉ (coefficientStage sq hb k (coefficientSkeleton (b := b) k d) X).obj n) :
    ∃ (cell : SSet.relativeCellComplexOfMono.Cell (attachmentCoefficientBoundary b (k + 1)).ι d)
      (t : (Δ[d] : SSet.{u}).obj n)
      (Y : Family C) (w : ∀ q : Fin Y.size, (G.presheaf.value (Y.obj q)).obj n)
      (f : Family.SurjArrow X (attachmentFamily Y c (k + 1) (Nat.succ_pos k)) n),
      (∀ p, act P (f.val.hom p) (attachmentEntries (i := i) (j := j) Y (Nat.succ_pos k) w
        (attachmentLabelsAt k (coefficientCellLabels k d cell) n t) (f.val.index p)) = v.val.val p) ∧
      t ∉ (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).obj n := by
  have hnew : ∃ he : (newLabels sq hb X n v.val.val).card = k + 1, tupleCoefficients sq hb he ∈ (coefficientSkeleton (b := b) k (d + 1)).obj n := by
    have h := v.property
    change _ ≤ k ∨ ∃ he : (newLabels sq hb X n v.val.val).card = k + 1,
      tupleCoefficients sq hb he ∈ (coefficientSkeleton (b := b) k (d + 1)).obj n at h
    exact h.resolve_left (fun h ↦ hv (Or.inl h))
  obtain ⟨he, h⟩ := hnew
  have h' : tupleCoefficients sq hb he ∉ (coefficientSkeleton (b := b) k d).obj n :=
    fun h' ↦ hv (Or.inr ⟨he, h'⟩)
  obtain ⟨cell, t, eq⟩ := coefficientSkeleton_cellCover h h'
  let l := attachmentLabelsAt k (coefficientCellLabels k d cell) n t
  have hcoeff : unorderedCoefficients l = tupleCoefficients sq hb he :=
    (coefficientCellLabels_eq k d cell n t).trans eq
  have hboundary : t ∉ (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).obj n := by
    rw [← attachmentCoefficient_cell_boundary b cell]
    exact fun h ↦ h' (eq ▸ h)
  have hfresh : unorderedCoefficients l ∉ (attachmentCoefficientBoundary b (k + 1)).obj n := by
    rw [hcoeff]
    exact tupleCoefficients_notMem_boundary sq hb he
  obtain ⟨hn, ha⟩ := (notMem_attachmentCoefficientBoundary_iff b _).1 hfresh
  have hlinj : Function.Injective l := by
    intro p q hp
    exact Multiset.inj_on_of_nodup_map (f := l) (s := (Finset.univ : Finset (Fin (k + 1))).val)
      hn p (Finset.mem_univ p) q (Finset.mem_univ q) hp
  have hc (z : L.obj n) : z ∈ newLabels sq hb X n v.val.val ↔ ∃ q, l q = z := by
    change z ∈ tupleCoefficients sq hb he ↔ _
    rw [← hcoeff, mem_unorderedCoefficients]
  obtain ⟨Y, w, f, hf, _⟩ := attachment_factors_with_coefficients sq hb (Nat.succ_pos k) l hlinj
    (fun p ↦ ha _ ((mem_unorderedCoefficients l).2 ⟨p, rfl⟩)) v.val.val hc
  exact ⟨cell, t, Y, w, f, hf, hboundary⟩

/-- The value of a coefficient stage is its coefficient subcomplex. -/
@[no_expose] def coefficientStageValueIso (X : Family.NonemptyFamily C) :
    (coefficientStageDiagram sq hb k (coefficientSkeleton (b := b) k (d + 1))).presheaf.value X ≅
      (coefficientStage sq hb k (coefficientSkeleton (b := b) k (d + 1)) X : SSet.{u}) :=
  Iso.refl _

/-- Each tuple outside the preceding coefficient stage is hit by one of the
actual cell maps, including the free map for the empty old family. -/
theorem coefficientCellInterior_covers {X : Family.NonemptyFamily C}
    (n : SimplexCategoryᵒᵖ)
    (v : (coefficientStage sq hb k (coefficientSkeleton (b := b) k (d + 1)) X : SSet.{u}).obj n)
    (hv : v.val ∉ (coefficientStage sq hb k (coefficientSkeleton (b := b) k d) X).obj n) :
    ∃ (s : CoefficientAttachmentIndex b k d)
      (u : (((coefficientCellFunctor G c k s.1).obj (Δ[d] : SSet.{u})).presheaf.value X).obj n),
      (coefficientStageValueIso sq hb k d X).hom.app n
        ((component (coefficientCellInterior sq hb k d s) X).app n u) = v := by
  obtain ⟨cell, t, Y, w, f, hf, _⟩ := coefficientStage_cellCover sq hb k d n v hv
  by_cases hy : 0 < Y.size
  · let Y' : Family.NonemptyFamily C := ⟨Y, hy⟩
    let z : ((E G).presheaf.value Y').obj n := (extensionValueIso G Y').inv.app n w
    let w' : (((tensorSimplicialParameter (E G)).obj (Δ[d] : SSet.{u})).presheaf.value Y').obj n := (z, t)
    let u : Coend (attachmentShift c (k + 1) (Nat.succ_pos k))
        ((tensorSimplicialParameter (E G)).obj (Δ[d] : SSet.{u})).presheaf X n :=
      Quot.mk _ ⟨Y', f, w'⟩
    refine ⟨⟨true, cell⟩, u, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    funext p
    have eq := shiftedAttachment_representative sq hb k _
      (coefficientCellLabels k d cell) (coefficientCellLabels_top k d cell) f z t p
    dsimp only [z] at eq
    rw [Iso.inv_hom_id_app_apply] at eq
    rw [coefficientStageValueIso, Iso.refl_hom]
    exact eq.trans (hf p)
  · have hY : Y = ⟨0, Fin.elim0⟩ := by
      obtain ⟨m, y⟩ := Y
      obtain rfl : m = 0 := Nat.eq_zero_of_not_pos hy
      exact congrArg (Family.mk 0) (funext fun p ↦ Fin.elim0 p)
    subst Y
    obtain rfl : w = (fun q ↦ Fin.elim0 q) := funext fun q ↦ Fin.elim0 q
    let u : (((freeAt (C := Family.envelopeNonempty C) (allFreshAt c k)).obj
      (Δ[d] : SSet.{u})).presheaf.value X).obj n := (t, f)
    refine ⟨⟨false, cell⟩, u, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    funext p
    rw [coefficientStageValueIso, Iso.refl_hom]
    exact (allFreshAttachment_representative sq hb k _
      (coefficientCellLabels k d cell) (coefficientCellLabels_top k d cell) f t p).trans (hf p)

/-- The two component formulas for the corrected cell square agree on the
standard parameter boundary. -/
theorem coefficientCellSquare_comm (s : CoefficientAttachmentIndex b k d) :
    (coefficientCellFunctor G c k s.1).map (∂Δ[d]).ι ≫ coefficientCellInterior sq hb k d s =
      coefficientCellBoundary sq hb k d s ≫ coefficientStageInclusion sq hb k
        ((SSet.skeletonOfMono (attachmentCoefficientBoundary b (k + 1)).ι).monotone (Nat.le_succ d)) := by
  obtain ⟨old, s⟩ := s
  cases old
  · apply hom_ext
    intro X
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨t, f⟩
    apply Subtype.ext
    apply Subtype.ext
    funext p
    rw [component_comp, component_comp, NatTrans.comp_app, NatTrans.comp_app, comp_apply, comp_apply,
      coefficientStageInclusion_value]
    simp only [coefficientCellFunctor, coefficientCellInterior, coefficientCellBoundary]
    rw [freeAt_component]
    change ((component (allFreshAttachment sq hb k _ (coefficientCellLabels k d s)
      (coefficientCellLabels_top k d s)) X).app n (t.val, f)).val.val p =
      ((component (allFreshAttachment sq hb k _ (fun q ↦ (∂Δ[d]).ι ≫ coefficientCellLabels k d s q)
        (coefficientCellLabels_boundary k d s)) X).app n (t, f)).val.val p
    rw [allFreshAttachment_representative, allFreshAttachment_representative]
    rfl
  · apply hom_ext
    intro X
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro v
    refine Quot.inductionOn v ?_
    rintro ⟨Y, f, w, t⟩
    apply Subtype.ext
    apply Subtype.ext
    funext p
    rw [component_comp, component_comp, NatTrans.comp_app, NatTrans.comp_app, comp_apply, comp_apply,
      coefficientStageInclusion_value]
    simp only [coefficientCellFunctor, coefficientCellInterior, coefficientCellBoundary, shiftedParameter,
      Functor.comp_map]
    let ψ := attachmentShift c (k + 1) (Nat.succ_pos k)
    let T := tensorSimplicialParameter (E G)
    let e := (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι
    have hmap : (component ((extend ψ).map (T.map e)) X).app n
        (Quot.mk (Balance ψ (T.obj (∂Δ[d] : SSet.{u})).presheaf X n) ⟨Y, f, (w, t)⟩) =
        Quot.mk (Balance ψ (T.obj (Δ[d] : SSet.{u})).presheaf X n) ⟨Y, f, (w, t.val)⟩ := by
      rw [extend_component]
      change Quot.mk (Balance ψ (T.obj (Δ[d] : SSet.{u})).presheaf X n)
        ⟨Y, f, (component (T.map e) Y).app n (w, t)⟩ = _
      rw [component_parameterMap]
      rfl
    dsimp only [ψ, T, e] at hmap
    refine (congrArg (fun v ↦ ((component (shiftedAttachment sq hb k _ (coefficientCellLabels k d s)
      (coefficientCellLabels_top k d s)) X).app n v).val.val p) hmap).trans ?_
    change ((component (shiftedAttachment sq hb k _ (coefficientCellLabels k d s)
      (coefficientCellLabels_top k d s)) X).app n
        (Quot.mk _ ⟨Y, f, (w, t.val)⟩)).val.val p =
      ((component (shiftedAttachment sq hb k _ (fun q ↦ (∂Δ[d]).ι ≫ coefficientCellLabels k d s q)
        (coefficientCellLabels_boundary k d s)) X).app n
        (Quot.mk _ ⟨Y, f, (w, t)⟩)).val.val p
    rw [shiftedAttachment_representative, shiftedAttachment_representative]
    rfl

/-- The standard-simplex parameter of a degreewise cell representative. -/
@[no_expose] def coefficientCellParameter (s : CoefficientAttachmentIndex b k d)
    (X : Family.NonemptyFamily C) (n : SimplexCategoryᵒᵖ) :
    (((coefficientCellFunctor G c k s.1).obj (Δ[d] : SSet.{u})).presheaf.value X).obj n →
      (Δ[d] : SSet.{u}).obj n :=
  match s with
  | ⟨false, _⟩ => Prod.fst
  | ⟨true, _⟩ => fun v ↦ extendTensorParameterDegree
      (attachmentShift c (k + 1) (Nat.succ_pos k)) (E G) (Δ[d] : SSet.{u}) X n v

/-- On either branch, a cell value belongs to the preceding coefficient stage
exactly when its parameter belongs to the standard boundary. -/
theorem coefficientCellInterior_preimage (s : CoefficientAttachmentIndex b k d)
    (X : Family.NonemptyFamily C) (n : SimplexCategoryᵒᵖ)
    (v : (((coefficientCellFunctor G c k s.1).obj (Δ[d] : SSet.{u})).presheaf.value X).obj n) :
    ((coefficientStageValueIso sq hb k d X).hom.app n
      ((component (coefficientCellInterior sq hb k d s) X).app n v)).val ∈
      (coefficientStage sq hb k (coefficientSkeleton (b := b) k d) X).obj n ↔
      coefficientCellParameter k d s X n v ∈ (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).obj n := by
  simp only [coefficientStageValueIso, Iso.refl_hom, NatTrans.id_app]
  obtain ⟨old, cell⟩ := s
  have hA : attachmentCoefficientBoundary b (k + 1) ≤ coefficientSkeleton (b := b) k d := by
    rw [← coefficientSkeleton_zero (b := b) k]
    exact (SSet.skeletonOfMono (attachmentCoefficientBoundary b (k + 1)).ι).monotone (Nat.zero_le d)
  have auxiliary (t : (Δ[d] : SSet.{u}).obj n)
      (w : (filtrationValue sq hb (k + 1) X).obj n)
      (h : newLabels sq hb X n w.val =
        freshSupport b (unorderedCoefficients (attachmentLabelsAt k (coefficientCellLabels k d cell) n t))) :
      w ∈ (coefficientStage sq hb k (coefficientSkeleton (b := b) k d) X).obj n ↔
        t ∈ (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).obj n := by
    rw [coefficientStage_mem_iff_of_support sq hb hA w _ h, coefficientCellLabels_eq]
    change t ∈ ((coefficientSkeleton (b := b) k d).preimage cell.map).obj n ↔ _
    rw [attachmentCoefficient_cell_boundary]
  cases old
  · obtain ⟨t, f⟩ := v
    apply auxiliary t
    have e : ((component (coefficientCellInterior sq hb k d (false, cell)) X).app n (t, f)).val.val =
        fun p ↦ act P (f.val.hom p) (attachmentEntries (i := i) (j := j) ⟨0, Fin.elim0⟩
          (Nat.succ_pos k) (fun q ↦ Fin.elim0 q) (attachmentLabelsAt k (coefficientCellLabels k d cell) n t)
            (f.val.index p)) :=
      funext (allFreshAttachment_representative sq hb k _ (coefficientCellLabels k d cell)
        (coefficientCellLabels_top k d cell) f t)
    change newLabels sq hb X n
      ((component (coefficientCellInterior sq hb k d (false, cell)) X).app n (t, f)).val.val = _
    rw [e]
    exact newLabels_attachmentEntries sq hb (Nat.succ_pos k) _ _ f
  · refine Quot.inductionOn v ?_
    rintro ⟨Y, f, w, t⟩
    apply auxiliary t
    have e := funext (shiftedAttachment_representative sq hb k _ (coefficientCellLabels k d cell)
      (coefficientCellLabels_top k d cell) f w t)
    change newLabels sq hb X n ((component (shiftedAttachment sq hb k _ (coefficientCellLabels k d cell)
      (coefficientCellLabels_top k d cell)) X).app n (Quot.mk _ ⟨Y, f, (w, t)⟩)).val.val = _
    rw [e]
    exact newLabels_attachmentEntries sq hb (Nat.succ_pos k) _ _ f

end CoefficientCells

section CoefficientPushout

open MorphismProperty

variable {K L : SSet.{u}} {c : C} {G P : SimplicialPresheafDiagram C}
  {b : K ⟶ L} {a : (freeAt c).obj K ⟶ G} {j : (freeAt c).obj L ⟶ P} {i : G ⟶ P}
  (sq : IsPushout ((freeAt c).map b) a j i) (hb : ∀ n, Function.Injective (b.app n))
  (k d : ℕ)

local instance : HasColimitsOfSize.{u, u} (SimplicialPresheafDiagram (Family.envelopeNonempty C)) :=
  hasColimitsOfSize_diagrams

/-- The corrected relative coefficient-cell square uses the coproduct of the
free empty-old-family cells and the shifted nonempty-old-family cells. -/
def CoefficientPushout : Prop :=
  IsPushout
    (Limits.Sigma.map fun s : CoefficientAttachmentIndex b k d ↦ (coefficientCellFunctor G c k s.1).map (∂Δ[d]).ι)
    (Limits.Sigma.desc (coefficientCellBoundary sq hb k d))
    (Limits.Sigma.desc (coefficientCellInterior sq hb k d))
    (coefficientStageInclusion sq hb k
      ((SSet.skeletonOfMono (attachmentCoefficientBoundary b (k + 1)).ι).monotone (Nat.le_succ d)))

/-- The left map in the corrected coefficient-cell square is a projective cofibration. -/
theorem coefficientCellMap_projectiveCofibration {I : SimplicialPresheafDiagram C}
    (hI : IsInitial I)
    (hG : projectiveCofibrations (Family.envelopeNonempty C) ((extensionIsInitial hI).to (E G))) :
    projectiveCofibrations (Family.envelopeNonempty C)
      (Limits.Sigma.map fun s : CoefficientAttachmentIndex b k d ↦ (coefficientCellFunctor G c k s.1).map (∂Δ[d]).ι) := by
  let f (s : CoefficientAttachmentIndex b k d) := (coefficientCellFunctor G c k s.1).map (∂Δ[d]).ι
  have h (s : CoefficientAttachmentIndex b k d) : projectiveCofibrations (Family.envelopeNonempty C) (f s) := by
    rcases s with ⟨old, s⟩
    cases old
    · exact freeAt_map_projectiveCofibration (C := Family.envelopeNonempty C) (∂Δ[d]).ι (allFreshAt c k)
    · exact attachmentShift_preserves_projectiveCofibration c (k + 1) (Nat.succ_pos k) _
        (tensorSimplicialParameter_projectiveCofibration (∂Δ[d]).ι (extensionIsInitial hI) hG)
  let W := projectiveCofibrations (Family.envelopeNonempty C)
  let S (s : CoefficientAttachmentIndex b k d) := (coefficientCellFunctor G c k s.1).obj (∂Δ[d] : SSet.{u})
  let T (s : CoefficientAttachmentIndex b k d) := (coefficientCellFunctor G c k s.1).obj (Δ[d] : SSet.{u})
  let α : Discrete.functor S ⟶ Discrete.functor T := Discrete.natTrans fun s ↦ f s.as
  exact IsStableUnderColimitsOfShape.condition (W := W) _ _ _ _
    (coproductIsCoproduct S) (coproductIsCoproduct T) α
      (fun s ↦ h s.as) _ (fun ⟨s⟩ ↦ Sigma.ι_map f s)

/-- The corrected coefficient-cell pushouts give the projective lifting
property of the actual successor inclusion. -/
theorem filtrationSuccessor_of_coefficientPushouts {I : SimplicialPresheafDiagram C}
    (hI : IsInitial I)
    (hG : projectiveCofibrations (Family.envelopeNonempty C) ((extensionIsInitial hI).to (E G)))
    (h : ∀ d, CoefficientPushout sq hb k d) :
    projectiveCofibrations (Family.envelopeNonempty C)
      (filtrationInclusion sq hb (Nat.le_succ k)) := by
  apply filtrationSuccessor_of_coefficientSteps
  intro d
  exact (projectiveCofibrations (Family.envelopeNonempty C)).of_isPushout (h d).flip
    (coefficientCellMap_projectiveCofibration (b := b) (c := c) (G := G) k d hI hG)

end CoefficientPushout
section ProjectiveCellComplex

open MorphismProperty
attribute [local instance] Cardinal.orderBotAleph0OrdToType

private theorem extension_preservesFilteredShape (J : Type u) [SmallCategory J] [CategoryTheory.IsFiltered J] :
    PreservesColimitsOfShape J (extension (C := C)) :=
  ⟨fun {_} ↦ ⟨fun h ↦ ⟨extensionFilteredColimit h⟩⟩⟩

private theorem extension_preservesWellOrder (J : Type u) [LinearOrder J] [OrderBot J] :
    PreservesWellOrderContinuousOfShape J (extension (C := C)) where
  preservesColimitsOfShape j hj := by
    have : Nonempty (Set.Iio j) := ⟨⟨⊥, hj.bot_lt⟩⟩
    exact extension_preservesFilteredShape _

private theorem projectiveTransfiniteOfCofibrantSource
    {B : SmallSimplicialCategory.{u}} {J : Type u} [LinearOrder J] [OrderBot J]
    [SuccOrder J] [WellFoundedLT J] {I M N : SimplicialPresheafDiagram B}
    {f : M ⟶ N} (hI : IsInitial I) (hM : projectiveCofibrations B (hI.to M))
    (d : TransfiniteCompositionOfShape J f)
    (hs : ∀ j, ¬ IsMax j → projectiveCofibrations B (hI.to (d.F.obj j)) →
      projectiveCofibrations B (d.F.map (homOfLE (Order.le_succ j)))) :
    projectiveCofibrations B f := by
  let W := projectiveCofibrations B
  have hbot : W (hI.to (d.F.obj ⊥)) := by
    rw [hI.hom_ext (hI.to _) (hI.to M ≫ d.isoBot.inv)]
    exact W.comp_mem _ _ hM (W.of_isIso _)
  have initialSegment (j : J) : W (d.F.map (homOfLE (bot_le : ⊥ ≤ j))) := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      apply W.transfiniteCompositionsOfShape_le (Set.Iic j)
      refine ⟨⟨d.iic j, ?_⟩⟩
      intro a ha
      have ha' : a.val < j := by
        have hne : a ≠ ⊤ := fun h ↦ ha (h.symm ▸ isMax_top)
        exact lt_of_le_of_ne a.property (fun h ↦ hne (Subtype.ext h))
      have hinit : W (hI.to (d.F.obj a.val)) := by
        rw [hI.hom_ext (hI.to _) (hI.to _ ≫ d.F.map (homOfLE (bot_le : ⊥ ≤ a.val)))]
        exact W.comp_mem _ _ hbot (ih _ ha')
      change W (d.F.map (homOfLE (leOfHom (homOfLE (Order.le_succ a)) :
        a.val ≤ (Order.succ a).val)))
      have he : Arrow.mk (homOfLE (leOfHom (homOfLE (Order.le_succ a)) :
          a.val ≤ (Order.succ a).val)) = Arrow.mk (homOfLE (Order.le_succ a.val)) :=
        Arrow.ext rfl (Set.Iic.coe_succ_of_not_isMax ha) rfl
      rw [← W.arrow_mk_mem_toSet_iff]
      have hmap := congrArg d.F.mapArrow.obj he
      change Arrow.mk (d.F.map (homOfLE (leOfHom (homOfLE (Order.le_succ a)) :
          a.val ≤ (Order.succ a).val))) = Arrow.mk (d.F.map (homOfLE (Order.le_succ a.val))) at hmap
      rw [hmap, W.arrow_mk_mem_toSet_iff]
      exact hs a.val (not_isMax_of_lt ha') hinit
  apply W.transfiniteCompositionsOfShape_le J
  refine ⟨⟨d, fun j hj ↦ hs j hj ?_⟩⟩
  rw [hI.hom_ext (hI.to _) (hI.to _ ≫ d.F.map (homOfLE (bot_le : ⊥ ≤ j)))]
  exact W.comp_mem _ _ hbot (initialSegment j)

open CellTree in
private theorem extension_of_cellTree {A : Type u} [PartialOrder A] [WellFoundedLT A]
    [HasColimitsOfSize.{u, u} (SimplicialPresheafDiagram C)]
    {I : SimplicialPresheafDiagram C} (hI : IsInitial I)
    (T : CellTree (projectiveBoundaryGenerators C) I A)
    (hstep : ∀ {X Y : SimplicialPresheafDiagram C} {f : X ⟶ Y},
      (projectiveBoundaryGenerators C).pushouts f →
      projectiveCofibrations (Family.envelopeNonempty C) ((extensionIsInitial hI).to (E X)) →
      projectiveCofibrations (Family.envelopeNonempty C) (extension.map f)) :
    projectiveCofibrations (Family.envelopeNonempty C)
      ((extensionIsInitial hI).to (E (colimit (restrict T.diagram Set.univ)).right)) := by
  let B : Set A := ∅
  let U : Set A := Set.univ
  let J := Stage B U
  let : WellFoundedLT J := inferInstance
  let : OrderBot J := WellFoundedLT.toOrderBot J
  let : SuccOrder J := SuccOrder.ofLinearWellFoundedLT J
  let F := CellTree.stageDiagram T.diagram (vertexPrefix B U) (prefix_mono B U) ⋙ Under.forget I
  let d : TransfiniteCompositionOfShape J (F.map (homOfLE (bot_le : (⊥ : J) ≤ ⊤))) :=
    { F := F
      isoBot := Iso.refl _
      isWellOrderContinuous := T.stageContinuous B U
      incl := (coconeOfDiagramTerminal isTerminalTop F).ι
      isColimit := colimitOfDiagramTerminal isTerminalTop F
      fac := by
        dsimp [coconeOfDiagramTerminal]
        rw [Category.id_comp]
        rfl }
  let : PreservesColimitsOfShape J (extension (C := C)) := extension_preservesFilteredShape _
  let : PreservesWellOrderContinuousOfShape J (extension (C := C)) := extension_preservesWellOrder _
  have hI₀ : IsInitial (F.obj ⊥) := by
    change IsInitial (colimit (restrict T.diagram (vertexPrefix B U ⊥))).right
    rw [prefix_bot]
    exact hI.ofIso ((Under.forget I).mapIso T.emptyColimitIso).symm
  let he := extensionIsInitial hI
  have hcof₀ : projectiveCofibrations (Family.envelopeNonempty C) (he.to (E (F.obj ⊥))) := by
    have e := he.uniqueUpToIso (extensionIsInitial hI₀)
    rw [he.hom_ext (he.to _) e.hom]
    exact (projectiveCofibrations (Family.envelopeNonempty C)).of_isIso _
  have hcof := projectiveTransfiniteOfCofibrantSource he hcof₀ (d.map extension) (by
    intro j hj hjcof
    apply hstep _ hjcof
    have hne : j ≠ ⊤ := fun h ↦ hj (h.symm ▸ isMax_top)
    obtain ⟨a, rfl⟩ := WithTop.ne_top_iff_exists.mp hne
    obtain ⟨a, rfl⟩ := toWellOrderExtension.surjective a
    change (projectiveBoundaryGenerators C).pushouts
      (inclusion T.diagram (prefix_mono B U (Order.le_succ (position B U a)))).right
    have hadjoin : (projectiveBoundaryGenerators C).pushouts
        (inclusion T.diagram (Set.subset_insert a.val (vertexPrefix B U (position B U a)))).right :=
      ⟨_, _, _, _, _, T.cell_mem a.val,
        ((T.isPushout a.val).paste_vert ((isPushout_adjoin T.diagram
          (prefix_isLowerSet B U isLowerSet_empty isLowerSet_univ _) (not_mem_prefix B U a)
          (predecessors_prefix B U isLowerSet_univ a)).map (Under.forget I))).flip⟩
    have changeTarget (S S' : Set A) (hs : S = S')
        (h : vertexPrefix B U (position B U a) ⊆ S) (h' : vertexPrefix B U (position B U a) ⊆ S') :
        (projectiveBoundaryGenerators C).pushouts (inclusion T.diagram h).right ↔
          (projectiveBoundaryGenerators C).pushouts (inclusion T.diagram h').right := by
      subst S'
      rfl
    exact (changeTarget _ _ (prefix_succ B U a) _ _).2 hadjoin)
  have htop : projectiveCofibrations (Family.envelopeNonempty C) (he.to (E (F.obj ⊤))) := by
    change projectiveCofibrations (Family.envelopeNonempty C) (he.to (extension.obj (F.obj ⊤)))
    rw [he.hom_ext (he.to _) (he.to _ ≫ extension.map (F.map (homOfLE (bot_le : (⊥ : J) ≤ ⊤))))]
    exact (projectiveCofibrations (Family.envelopeNonempty C)).comp_mem _ _ hcof₀ hcof
  change projectiveCofibrations (Family.envelopeNonempty C)
    (he.to (E (colimit (restrict T.diagram (vertexPrefix B U ⊤))).right)) at htop
  have changeTop (S S' : Set A) (h : S = S') :
      projectiveCofibrations (Family.envelopeNonempty C) (he.to (E (colimit (restrict T.diagram S)).right)) ↔
      projectiveCofibrations (Family.envelopeNonempty C) (he.to (E (colimit (restrict T.diagram S')).right)) := by
    subst S'
    rfl
  exact (changeTop _ _ (prefix_top B U (Set.empty_subset _))).1 htop

/-- The actual small-object presentation and retract reduce HTT 5.5.9.8 to
the successor lifting property for the original generating attachments. -/
theorem extension_projectivelyCofibrant_of_attachmentSteps
    (steps : ∀ {K L : SSet.{u}} {c : C} {G P : SimplicialPresheafDiagram C}
      {b : K ⟶ L} {a : (freeAt c).obj K ⟶ G} {j : (freeAt c).obj L ⟶ P} {i : G ⟶ P}
      (sq : IsPushout ((freeAt c).map b) a j i) (hb : ∀ n, Function.Injective (b.app n))
      {I : SimplicialPresheafDiagram C} (hI : IsInitial I),
      projectiveCofibrations (Family.envelopeNonempty C) ((extensionIsInitial hI).to (E G)) →
      ∀ k, projectiveCofibrations (Family.envelopeNonempty C)
        (filtrationInclusion sq hb (Nat.le_succ k)))
    {I F : SimplicialPresheafDiagram C} (hI : IsInitial I)
    (hF : projectiveCofibrations C (hI.to F)) :
    projectiveCofibrations (Family.envelopeNonempty C) ((extensionIsInitial hI).to (E F)) := by
  let : HasColimitsOfSize.{u, u} (SimplicialPresheafDiagram C) := hasColimitsOfSize_diagrams
  obtain ⟨A, ⟨r⟩, ⟨cell⟩⟩ := projectiveCofibration_initial_cellRetract hI hF
  let T := cell.cellTree (projectiveBoundaryGenerators C) (fun a ↦ a.i.property)
  let he := extensionIsInitial hI
  refine projectiveCofibration_initial_of_retract he (extensionRetract r) ?_
  have hT := extension_of_cellTree hI T (by
    intro X Y f hf hX
    obtain ⟨_, _, _, _, _, ⟨⟨c, n⟩⟩, sq⟩ := hf
    have hb (m : SimplexCategoryᵒᵖ) : Function.Injective ((SSet.boundary.{u} n).ι.app m) :=
      (mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp inferInstance m)
    exact extension_attachment_of_projectiveSuccessors sq.flip hb (steps sq.flip hb hI hX))
  let orderIso : cell.Cells ≃o (Set.univ : Set cell.Cells) :=
    { toEquiv := (Equiv.Set.univ cell.Cells).symm, map_rel_iff' := Iff.rfl }
  let t : Cocone (CellTree.restrict T.diagram Set.univ) :=
    cell.postCellCocone.whisker orderIso.symm.equivalence.functor
  let e := (colimit.isColimit (CellTree.restrict T.diagram Set.univ)).coconePointUniqueUpToIso
    (show IsColimit t from cell.postCellIsColimit.whiskerEquivalence orderIso.symm.equivalence)
  let α : (colimit (CellTree.restrict T.diagram Set.univ)).right ≅ A := (Under.forget I).mapIso e
  let β : E (colimit (CellTree.restrict T.diagram Set.univ)).right ≅ E A := extension.mapIso α
  rw [he.hom_ext (he.to _) (he.to _ ≫ β.hom)]
  exact (projectiveCofibrations (Family.envelopeNonempty C)).comp_mem _ _ hT
    ((projectiveCofibrations (Family.envelopeNonempty C)).of_isIso _)

/-- The coefficient-cell pushouts suffice for the original conclusion, with
the pinned free-boundary small-object presentation and its actual retract. -/
theorem extension_projectivelyCofibrant_of_coefficientPushouts
    (pushouts : ∀ {K L : SSet.{u}} {c : C} {G P : SimplicialPresheafDiagram C}
      {b : K ⟶ L} {a : (freeAt c).obj K ⟶ G} {j : (freeAt c).obj L ⟶ P} {i : G ⟶ P}
      (sq : IsPushout ((freeAt c).map b) a j i) (hb : ∀ n, Function.Injective (b.app n))
      (k d : ℕ), CoefficientPushout sq hb k d)
    {I F : SimplicialPresheafDiagram C} (hI : IsInitial I)
    (hF : projectiveCofibrations C (hI.to F)) :
    projectiveCofibrations (Family.envelopeNonempty C) ((extensionIsInitial hI).to (E F)) :=
  extension_projectivelyCofibrant_of_attachmentSteps (by
    intro K L c G P b a j i sq hb I hI hG k
    exact filtrationSuccessor_of_coefficientPushouts sq hb k hI hG (pushouts sq hb k)) hI hF

end ProjectiveCellComplex

end HigherToposTheory.EnrichedProductReflection.Diagram

namespace HigherToposTheory.EnrichedProductReflection.Diagram
open SimplicialPresheafDiagram


variable {C : SmallSimplicialCategory.{u}} {c : C} {r : ℕ} {hr : 0 < r}
  {X Y : Family.NonemptyFamily C} {n : SimplexCategoryᵒᵖ}
  (f : Family.SurjArrow X (attachmentFamily Y.val c r hr) n)

private def oldPositions : Finset (Fin X.val.size) := by
  classical
  exact Finset.univ.filter (fun p ↦ ∃ q : Fin Y.val.size, attachTag r Y.val (f.val.index p) = Sum.inl q)

private theorem mem_oldPositions (p : Fin X.val.size) :
    p ∈ oldPositions f ↔ ∃ q : Fin Y.val.size, attachTag r Y.val (f.val.index p) = Sum.inl q := by
  classical
  simp [oldPositions]

/-- The old block of a mixed representative is a finite family of coordinates
of the evaluating object. -/
private def coendOldFamily : Family.NonemptyFamily C := by
  let e := (oldPositions f).equivFin
  have h : 0 < (oldPositions f).card := by
    obtain ⟨p, hp⟩ := f.property ((attachTag r Y.val).symm (Sum.inl ⟨0, Y.property⟩))
    apply Finset.card_pos.mpr
    exact ⟨p, (mem_oldPositions f p).2 ⟨_, hp ▸ (attachTag r Y.val).apply_symm_apply _⟩⟩
  exact ⟨⟨_, fun q ↦ X.val.obj (e.symm q).val⟩, h⟩

private def oldIndex (p : oldPositions f) : Fin Y.val.size :=
  ((mem_oldPositions f p.val).1 p.property).choose

private theorem oldIndex_tag (p : oldPositions f) :
    attachTag r Y.val (f.val.index p.val) = Sum.inl (oldIndex f p) :=
  ((mem_oldPositions f p.val).1 p.property).choose_spec

private theorem oldObject_tag (p : oldPositions f) :
    (attachmentFamily Y.val c r hr).val.obj (f.val.index p.val) = Y.val.obj (oldIndex f p) := by
  change Sum.elim Y.val.obj (fun _ ↦ c) (attachTag r Y.val (f.val.index p.val)) = _
  rw [oldIndex_tag f p]
  rfl

private def oldHom (p : oldPositions f) : (X.val.obj p.val ⟶[SSet.{u}] Y.val.obj (oldIndex f p)).obj n :=
  Eq.recOn (motive := fun z _ ↦ (X.val.obj p.val ⟶[SSet.{u}] z).obj n)
    (oldObject_tag f p) (f.val.hom p.val)

private theorem oldHom_heq (p : oldPositions f) : HEq (oldHom f p) (f.val.hom p.val) :=
  @eqRec_heq C (fun z ↦ (X.val.obj p.val ⟶[SSet.{u}] z).obj n) _ _ (oldObject_tag f p) (f.val.hom p.val)

/-- Restrict a mixed surjection to its old positions. -/
private def coendOldArrow : Family.SurjArrow (coendOldFamily f) Y n := by
  let e := (oldPositions f).equivFin
  refine ⟨⟨fun p ↦ oldIndex f (e.symm p), fun p ↦ oldHom f (e.symm p)⟩, ?_⟩
  intro z
  obtain ⟨p, hp⟩ := f.property ((attachTag r Y.val).symm (Sum.inl z))
  have hz : attachTag r Y.val (f.val.index p) = Sum.inl z := by rw [hp, Equiv.apply_symm_apply]
  let w : oldPositions f := ⟨p, (mem_oldPositions f p).2 ⟨z, hz⟩⟩
  refine ⟨e w, ?_⟩
  change oldIndex f (e.symm (e w)) = z
  rw [Equiv.symm_apply_apply]
  exact Sum.inl.inj ((oldIndex_tag f w).symm.trans hz)

private theorem coendOldArrow_hom (p : oldPositions f) :
    HEq ((coendOldArrow f).val.hom ((oldPositions f).equivFin p)) (f.val.hom p.val) := by
  let e := (oldPositions f).equivFin
  change HEq (oldHom f (e.symm (e p))) _
  rw [Equiv.symm_apply_apply]
  exact oldHom_heq f p

private def normalizedTag (p : Fin X.val.size) : Fin (coendOldFamily f).val.size ⊕ Fin r := by
  classical
  exact if h : p ∈ oldPositions f then Sum.inl ((oldPositions f).equivFin ⟨p, h⟩)
    else (attachTag r Y.val (f.val.index p)).elim (fun _ ↦ Sum.inr ⟨0, hr⟩) Sum.inr

private theorem normalizedTag_old {p : Fin X.val.size} {q : Fin Y.val.size}
    (h : attachTag r Y.val (f.val.index p) = Sum.inl q) :
    normalizedTag f p = Sum.inl ((oldPositions f).equivFin ⟨p, (mem_oldPositions f p).2 ⟨q, h⟩⟩) := by
  rw [normalizedTag, dite_eq_left ((mem_oldPositions f p).2 ⟨q, h⟩)]
  rfl

private theorem normalizedTag_new {p : Fin X.val.size} {q : Fin r}
    (h : attachTag r Y.val (f.val.index p) = Sum.inr q) :
    normalizedTag f p = Sum.inr q := by
  have hn : p ∉ oldPositions f := by
    intro hp
    obtain ⟨z, hz⟩ := (mem_oldPositions f p).1 hp
    rw [h] at hz
    cases hz
  rw [normalizedTag, dite_eq_right hn, h]
  rfl

private abbrev normalizedTarget (p : Fin X.val.size) : C :=
  (attachmentFamily (coendOldFamily f).val c r hr).val.obj (finSumFinEquiv (normalizedTag f p))

private theorem normalizedTarget_old (p : Fin X.val.size) (hp : p ∈ oldPositions f) :
    normalizedTarget f p = X.val.obj p := by
  obtain ⟨q, hq⟩ := (mem_oldPositions f p).1 hp
  change Sum.elim (coendOldFamily f).val.obj (fun _ ↦ c)
    (finSumFinEquiv.symm (finSumFinEquiv (normalizedTag f p))) = X.val.obj p
  rw [Equiv.symm_apply_apply, normalizedTag_old f hq]
  change X.val.obj ((oldPositions f).equivFin.symm ((oldPositions f).equivFin _)).val = _
  rw [Equiv.symm_apply_apply]

private theorem normalizedTarget_new (p : Fin X.val.size) (hp : p ∉ oldPositions f) :
    normalizedTarget f p = (attachmentFamily Y.val c r hr).val.obj (f.val.index p) := by
  change Sum.elim (coendOldFamily f).val.obj (fun _ ↦ c)
    (finSumFinEquiv.symm (finSumFinEquiv (normalizedTag f p))) =
      Sum.elim Y.val.obj (fun _ ↦ c) (attachTag r Y.val (f.val.index p))
  rcases h : attachTag r Y.val (f.val.index p) with q | q
  · exact False.elim (hp ((mem_oldPositions f p).2 ⟨q, h⟩))
  · rw [Equiv.symm_apply_apply, normalizedTag_new f h]
    rfl

private def normalizedHom (p : Fin X.val.size) : (X.val.obj p ⟶[SSet.{u}] normalizedTarget f p).obj n := by
  classical
  exact if hp : p ∈ oldPositions f then
    Eq.recOn (motive := fun z _ ↦ (X.val.obj p ⟶[SSet.{u}] z).obj n)
      (normalizedTarget_old f p hp).symm (identity (X.val.obj p) n)
    else Eq.recOn (motive := fun z _ ↦ (X.val.obj p ⟶[SSet.{u}] z).obj n)
      (normalizedTarget_new f p hp).symm (f.val.hom p)

private theorem normalizeArrow_hom_old (p : Fin X.val.size) (hp : p ∈ oldPositions f) :
    HEq (normalizedHom f p) (identity (X.val.obj p) n) := by
  classical
  rw [normalizedHom, dite_eq_left hp]
  exact @eqRec_heq C (fun z ↦ (X.val.obj p ⟶[SSet.{u}] z).obj n) _ _
    (normalizedTarget_old f p hp).symm (identity (X.val.obj p) n)

private theorem normalizeArrow_hom_new (p : Fin X.val.size) (hp : p ∉ oldPositions f) :
    HEq (normalizedHom f p) (f.val.hom p) := by
  classical
  rw [normalizedHom, dite_eq_right hp]
  exact @eqRec_heq C (fun z ↦ (X.val.obj p ⟶[SSet.{u}] z).obj n) _ _
    (normalizedTarget_new f p hp).symm (f.val.hom p)

/-- The canonical representative keeps one position for every actual old
coordinate and copies the fresh tags of the original surjection. -/
private def coendNormalizeArrow : Family.SurjArrow X (attachmentFamily (coendOldFamily f).val c r hr) n := by
  let e := (oldPositions f).equivFin
  refine ⟨⟨fun p ↦ finSumFinEquiv (normalizedTag f p), normalizedHom f⟩, ?_⟩
  apply finSumFinEquiv.surjective.comp
  intro q
  rcases q with q | q
  · obtain ⟨p, rfl⟩ := e.surjective q
    obtain ⟨z, hz⟩ := (mem_oldPositions f p.val).1 p.property
    exact ⟨p.val, normalizedTag_old f hz⟩
  · obtain ⟨p, hp⟩ := f.property ((attachTag r Y.val).symm (Sum.inr q))
    refine ⟨p, normalizedTag_new f ?_⟩
    rw [hp, Equiv.apply_symm_apply]

private theorem coendOldArrow_index (p : oldPositions f) :
    attachTag r Y.val (f.val.index p.val) =
      Sum.inl ((coendOldArrow f).val.index ((oldPositions f).equivFin p)) := by
  let e := (oldPositions f).equivFin
  change _ = Sum.inl (oldIndex f (e.symm (e p)))
  rw [Equiv.symm_apply_apply]
  exact oldIndex_tag f p

/-- The normalized index map refines the original old blocks and retains the
original fresh index map. -/
private theorem coendNormalizeArrow_index (p : Fin X.val.size) :
    (appendArrow c r hr (coendOldArrow f)).val.index ((coendNormalizeArrow f).val.index p) =
      f.val.index p := by
  apply (attachTag r Y.val).injective
  change attachTag r Y.val (appendIndex r (coendOldArrow f) (finSumFinEquiv (normalizedTag f p))) =
    attachTag r Y.val (f.val.index p)
  rw [appendIndex_tag, show attachTag r (coendOldFamily f).val (finSumFinEquiv (normalizedTag f p)) =
    normalizedTag f p from Equiv.symm_apply_apply _ _]
  rcases e : attachTag r Y.val (f.val.index p) with q | q
  · rw [normalizedTag_old f e]
    exact (coendOldArrow_index f ⟨p, (mem_oldPositions f p).2 ⟨q, e⟩⟩).symm.trans e
  · rw [normalizedTag_new f e]
    rfl

private theorem heqComp {x y y' z z' : C} (ey : y = y') (ez : z = z')
    (a : H x y n) (a' : H x y' n) (ha : HEq a a')
    (b : H y z n) (b' : H y' z' n) (hb : HEq b b') : HEq (comp a b) (comp a' b') := by
  subst y' z'
  cases eq_of_heq ha
  cases eq_of_heq hb
  rfl

private theorem identity_heq {a b : C} (e : a = b) : HEq (identity a n) (identity b n) := by
  subst b
  rfl

private theorem coendNormalizeArrow_factor :
    Family.arrowComp (coendNormalizeArrow f).val (appendArrow c r hr (coendOldArrow f)).val = f.val := by
  apply Family.Arrow.ext_coords (coendNormalizeArrow_index f)
  intro p
  let ix := (coendNormalizeArrow f).val.index p
  let h := appendArrow c r hr (coendOldArrow f)
  have eix : attachTag r (coendOldFamily f).val ix = normalizedTag f p :=
    Equiv.symm_apply_apply _ _
  have hy : (attachmentFamily Y.val c r hr).val.obj (h.val.index ix) =
      (attachmentFamily Y.val c r hr).val.obj (f.val.index p) :=
    congrArg (attachmentFamily Y.val c r hr).val.obj (coendNormalizeArrow_index f p)
  have transport (a b : Fin (coendOldFamily f).val.size ⊕ Fin r) (e : a = b) :
      HEq (appendHom c r (coendOldArrow f) a) (appendHom c r (coendOldArrow f) b) := by
    subst b
    rfl
  change HEq (comp (normalizedHom f p) (h.val.hom ix)) (f.val.hom p)
  rcases e : attachTag r Y.val (f.val.index p) with q | q
  · let hp := (mem_oldPositions f p).2 ⟨q, e⟩
    have hh : HEq (h.val.hom ix) (f.val.hom p) :=
      (appendArrow_hom c r hr (coendOldArrow f) ix).trans
        ((transport _ _ (eix.trans (normalizedTag_old f e))).trans (coendOldArrow_hom f ⟨p, hp⟩))
    exact (heqComp (normalizedTarget_old f p hp) hy _ _
      (normalizeArrow_hom_old f p hp) _ _ hh).trans (heq_of_eq (identity_comp _))
  · have hp : p ∉ oldPositions f := by
      intro hp
      obtain ⟨z, hz⟩ := (mem_oldPositions f p).1 hp
      rw [e] at hz
      cases hz
    have hc : (attachmentFamily Y.val c r hr).val.obj (f.val.index p) = c := by
      change Sum.elim Y.val.obj (fun _ ↦ c) (attachTag r Y.val (f.val.index p)) = c
      rw [e]
      rfl
    have hh : HEq (h.val.hom ix) (identity ((attachmentFamily Y.val c r hr).val.obj (f.val.index p)) n) :=
      (appendArrow_hom c r hr (coendOldArrow f) ix).trans
        ((transport _ _ (eix.trans (normalizedTag_new f e))).trans (identity_heq hc.symm))
    exact (heqComp (normalizedTarget_new f p hp) hy _ _
      (normalizeArrow_hom_new f p hp) _ _ hh).trans (heq_of_eq (comp_identity _))

private theorem tensorParameter_act {B : SmallSimplicialCategory.{u}}
    (M : SimplicialPresheafDiagram B) (D : SSet.{u}) {x y : B}
    (g : H x y n) (w : (M.presheaf.value y).obj n) (t : D.obj n) :
    SimplicialPresheafDiagram.act ((tensorSimplicialParameter M).obj D).presheaf g (w, t) =
      (act M g w, t) := by
  change (((tensorSimplicialParameter M).obj D).presheaf.action x y).app n (g, w, t) = _
  have h : ((tensorSimplicialParameter M).obj D).presheaf.action x y =
      parameterAction M D x y := by
    simp only [tensorSimplicialParameter, parameterDiagram, SimplicialPresheaf.ofAction_action]
    rfl
  rw [h]
  rfl

set_option maxHeartbeats 1200000 in
private theorem shiftedRepresentative_normalize (G : SimplicialPresheafDiagram C) (D : SSet.{u})
    (w : ((E G).presheaf.value Y).obj n) (t : D.obj n) :
    Quot.mk (Balance (attachmentShift c r hr) ((tensorSimplicialParameter (E G)).obj D).presheaf X n)
      ⟨coendOldFamily f, coendNormalizeArrow f, (act (E G) (coendOldArrow f) w, t)⟩ =
    Quot.mk (Balance (attachmentShift c r hr) ((tensorSimplicialParameter (E G)).obj D).presheaf X n)
      ⟨Y, f, (w, t)⟩ := by
  have e := Quot.sound (Balance.step (i := attachmentShift c r hr)
    (F := ((tensorSimplicialParameter (E G)).obj D).presheaf)
    (coendNormalizeArrow f) (coendOldArrow f) (w, t))
  have ef : (SimplicialPresheafDiagram.comp (coendNormalizeArrow f) (mapH (attachmentShift c r hr) (coendOldArrow f)) :
      H X ((attachmentShift c r hr).obj Y) n) = f :=
    Subtype.ext (coendNormalizeArrow_factor f)
  rw [ef, tensorParameter_act (E G) D (coendOldArrow f) w t] at e
  exact e


variable {Z : Family.NonemptyFamily C} (g : Family.SurjArrow X (attachmentFamily Z.val c r hr) n)

private abbrev tagMask (p : Fin X.val.size) : Option (Fin r) :=
  Sum.elim (fun _ ↦ none) some (attachTag r Y.val (f.val.index p))

private theorem mem_oldPositions_iff_mask (p : Fin X.val.size) :
    p ∈ oldPositions f ↔ tagMask f p = none := by
  rw [mem_oldPositions]
  unfold tagMask
  cases attachTag r Y.val (f.val.index p) <;> simp

private theorem coendOldFamily_eq (e : oldPositions f = oldPositions g) :
    coendOldFamily f = coendOldFamily g := by
  apply Subtype.ext
  change (⟨(oldPositions f).card, fun q ↦ X.val.obj ((oldPositions f).equivFin.symm q).val⟩ : Family C) =
    ⟨(oldPositions g).card, fun q ↦ X.val.obj ((oldPositions g).equivFin.symm q).val⟩
  exact congrArg (fun s : Finset (Fin X.val.size) ↦
    (⟨s.card, fun q ↦ X.val.obj (s.equivFin.symm q).val⟩ : Family C)) e

private theorem coendOldFamily_eq_of_tagMask (e : ∀ p, tagMask f p = tagMask g p) :
    coendOldFamily f = coendOldFamily g :=
  coendOldFamily_eq f g (Finset.ext fun p ↦ by rw [mem_oldPositions_iff_mask, e p, ← mem_oldPositions_iff_mask])


private def oldOrdinal (s : Finset (Fin X.val.size)) (p : Fin X.val.size) (h : p ∈ s) : ℕ :=
  (s.equivFin ⟨p, h⟩).val

private theorem oldOrdinal_congr (s t : Finset (Fin X.val.size)) (e : s = t)
    (p : Fin X.val.size) (hs : p ∈ s) (ht : p ∈ t) :
    oldOrdinal s p hs = oldOrdinal t p ht := by
  subst t
  rfl

private theorem coendNormalizeIndex_eq_of_tagMask (e : ∀ p, tagMask f p = tagMask g p) (p : Fin X.val.size) :
    ((coendNormalizeArrow f).val.index p).val = ((coendNormalizeArrow g).val.index p).val := by
  have em : oldPositions f = oldPositions g :=
    Finset.ext fun p ↦ by rw [mem_oldPositions_iff_mask, e p, ← mem_oldPositions_iff_mask]
  change (finSumFinEquiv (normalizedTag f p)).val = (finSumFinEquiv (normalizedTag g p)).val
  rcases hf : attachTag r Y.val (f.val.index p) with q | q
  · have hmask := e p
    unfold tagMask at hmask
    rw [hf] at hmask
    rcases hg : attachTag r Z.val (g.val.index p) with z | z
    · rw [normalizedTag_old f hf, normalizedTag_old g hg]
      exact oldOrdinal_congr (oldPositions f) (oldPositions g) em p _ _
    · rw [hg] at hmask
      cases hmask
  · have hmask := e p
    unfold tagMask at hmask
    rw [hf] at hmask
    rcases hg : attachTag r Z.val (g.val.index p) with z | z
    · rw [hg] at hmask
      cases hmask
    · rw [hg] at hmask
      have hq : q = z := Option.some.inj hmask
      subst z
      rw [normalizedTag_new f hf, normalizedTag_new g hg]
      change (oldPositions f).card + q.val = (oldPositions g).card + q.val
      rw [em]


private theorem surjArrow_heq_of_coords {S T : Family.NonemptyFamily C} (e : S = T)
    (a : Family.SurjArrow X S n) (b : Family.SurjArrow X T n)
    (hei : ∀ p, (a.val.index p).val = (b.val.index p).val)
    (heh : ∀ p, HEq (a.val.hom p) (b.val.hom p)) : HEq a b := by
  subst T
  apply heq_of_eq
  apply Subtype.ext
  exact Family.Arrow.ext_coords (fun p ↦ Fin.ext (hei p)) heh

private theorem coendNormalizeArrow_heq_of_tagMask (e : ∀ p, tagMask f p = tagMask g p)
    (h : ∀ p, tagMask f p ≠ none → HEq (f.val.hom p) (g.val.hom p)) :
    HEq (coendNormalizeArrow f) (coendNormalizeArrow g) := by
  apply surjArrow_heq_of_coords
    (congrArg (fun F : Family.NonemptyFamily C ↦ attachmentFamily F.val c r hr)
      (coendOldFamily_eq_of_tagMask f g e)) _ _ (coendNormalizeIndex_eq_of_tagMask f g e)
  intro p
  change HEq (normalizedHom f p) (normalizedHom g p)
  by_cases hp : tagMask f p = none
  · exact (normalizeArrow_hom_old f p ((mem_oldPositions_iff_mask f p).2 hp)).trans
      (normalizeArrow_hom_old g p ((mem_oldPositions_iff_mask g p).2 ((e p).symm.trans hp))).symm
  · exact (normalizeArrow_hom_new f p (fun hf ↦ hp ((mem_oldPositions_iff_mask f p).1 hf))).trans
      ((h p hp).trans (normalizeArrow_hom_new g p
        (fun hg ↦ hp ((e p).trans ((mem_oldPositions_iff_mask g p).1 hg)))).symm)


section Coordinates

variable {K L : SSet.{u}} {G P : SimplicialPresheafDiagram C}
  {b : K ⟶ L} {a : (freeAt c).obj K ⟶ G} {j : (freeAt c).obj L ⟶ P} {i : G ⟶ P}
  (sq : IsPushout ((freeAt c).map b) a j i) (hb : ∀ n, Function.Injective (b.app n))

private abbrev oldInput (Y : Family.NonemptyFamily C) :=
  ∀ q : Fin Y.val.size, (G.presheaf.value (Y.val.obj q)).obj n

private def oldValueAt (w : oldInput (G := G) (n := n) Y) (p : oldPositions f) :
    (G.presheaf.value (X.val.obj p.val)).obj n :=
  act G (oldHom f p) (w (oldIndex f p))

private abbrev rawTupleAt (w : oldInput (G := G) (n := n) Y)
    (l : Fin r → L.obj n) (p : Fin X.val.size) :=
  act P (f.val.hom p) (attachmentEntries (i := i) (j := j) Y.val hr w l (f.val.index p))

private theorem actHeq {x y y' : C} (e : y = y') {a : H x y n} {b : H x y' n}
    {u : (P.presheaf.value y).obj n} {v : (P.presheaf.value y').obj n}
    (ea : HEq a b) (ev : HEq u v) : act P a u = act P b v := by
  subst y'
  cases eq_of_heq ea
  cases eq_of_heq ev
  rfl

private theorem rawTupleAt_old (w : oldInput (G := G) (n := n) Y)
    (l : Fin r → L.obj n) (p : oldPositions f) :
    rawTupleAt (i := i) (j := j) f w l p.val =
      orderedAttachmentCoordinate (i := i) (j := j) l (Sum.inl (oldValueAt f w p)) := by
  have ev : HEq (attachmentEntries (i := i) (j := j) Y.val hr w l (f.val.index p.val))
      ((component i (Y.val.obj (oldIndex f p))).app n (w (oldIndex f p))) := by
    change HEq (attachmentEntry (i := i) (j := j) Y.val w l
      (attachTag r Y.val (f.val.index p.val))) _
    rw [oldIndex_tag f p]
    rfl
  exact (actHeq (oldObject_tag f p) (oldHom_heq f p).symm ev).trans (component_act i _ _).symm

private theorem freshTarget {p : Fin X.val.size} {q : Fin r}
    (e : attachTag r Y.val (f.val.index p) = Sum.inr q) :
    (attachmentFamily Y.val c r hr).val.obj (f.val.index p) = c := by
  change Sum.elim Y.val.obj (fun _ ↦ c) (attachTag r Y.val (f.val.index p)) = c
  rw [e]
  rfl

private def freshHomAt {p : Fin X.val.size} {q : Fin r}
    (e : attachTag r Y.val (f.val.index p) = Sum.inr q) : H (X.val.obj p) c n :=
  Eq.recOn (motive := fun z _ ↦ H (X.val.obj p) z n) (freshTarget f e) (f.val.hom p)

private theorem freshHomAt_heq {p : Fin X.val.size} {q : Fin r}
    (e : attachTag r Y.val (f.val.index p) = Sum.inr q) : HEq (freshHomAt f e) (f.val.hom p) :=
  @eqRec_heq C (fun z ↦ H (X.val.obj p) z n) _ _ (freshTarget f e) (f.val.hom p)

private theorem rawTupleAt_fresh (w : oldInput (G := G) (n := n) Y)
    (l : Fin r → L.obj n) {p : Fin X.val.size} {q : Fin r}
    (e : attachTag r Y.val (f.val.index p) = Sum.inr q) :
    rawTupleAt (i := i) (j := j) f w l p =
      orderedAttachmentCoordinate (i := i) (j := j) l (Sum.inr (q, freshHomAt f e)) := by
  have ev : HEq (attachmentEntries (i := i) (j := j) Y.val hr w l (f.val.index p))
      ((component j c).app n (l q, identity c n)) := by
    change HEq (attachmentEntry (i := i) (j := j) Y.val w l (attachTag r Y.val (f.val.index p))) _
    rw [e]
    rfl
  refine (actHeq (freshTarget f e) (freshHomAt_heq f e).symm ev).trans ?_
  have h := (component_act j (freshHomAt f e) (l q, identity c n)).symm
  rw [freeAt_act] at h
  simpa only [orderedAttachmentCoordinate, Sum.elim_inr, comp_identity] using h

include sq hb in
private theorem rawTupleAt_same_old (w : oldInput (G := G) (n := n) Y)
    (w' : oldInput (G := G) (n := n) Z) (l : Fin r → L.obj n) (hl : Function.Injective l)
    (hf : ∀ q, l q ∉ Set.range (b.app n)) (p : Fin X.val.size)
    (hp : p ∈ oldPositions f) (hp' : p ∈ oldPositions g)
    (e : rawTupleAt (i := i) (j := j) f w l p = rawTupleAt (i := i) (j := j) g w' l p) :
    oldValueAt f w ⟨p, hp⟩ = oldValueAt g w' ⟨p, hp'⟩ :=
  Sum.inl.inj (orderedAttachmentCoordinate_injective sq hb hl hf
    ((rawTupleAt_old f w l ⟨p, hp⟩).symm.trans (e.trans (rawTupleAt_old g w' l ⟨p, hp'⟩))))

include sq hb in
private theorem rawTupleAt_same_fresh (w : oldInput (G := G) (n := n) Y)
    (w' : oldInput (G := G) (n := n) Z) (l : Fin r → L.obj n) (hl : Function.Injective l)
    (hf : ∀ q, l q ∉ Set.range (b.app n)) {p : Fin X.val.size} {q q' : Fin r}
    (ef : attachTag r Y.val (f.val.index p) = Sum.inr q)
    (eg : attachTag r Z.val (g.val.index p) = Sum.inr q')
    (e : rawTupleAt (i := i) (j := j) f w l p = rawTupleAt (i := i) (j := j) g w' l p) :
    q = q' ∧ HEq (f.val.hom p) (g.val.hom p) := by
  have e' := Sum.inr.inj (orderedAttachmentCoordinate_injective sq hb hl hf
    ((rawTupleAt_fresh f w l ef).symm.trans (e.trans (rawTupleAt_fresh g w' l eg))))
  exact ⟨congrArg Prod.fst e', (freshHomAt_heq f ef).symm.trans
    ((heq_of_eq (congrArg Prod.snd e')).trans (freshHomAt_heq g eg))⟩

private theorem oldVector_heq (s t : Finset (Fin X.val.size)) (es : s = t)
    (v : ∀ p : s, (G.presheaf.value (X.val.obj p.val)).obj n)
    (v' : ∀ p : t, (G.presheaf.value (X.val.obj p.val)).obj n)
    (hv : ∀ p (hp : p ∈ s) (hp' : p ∈ t), v ⟨p, hp⟩ = v' ⟨p, hp'⟩) :
    HEq (fun q ↦ v (s.equivFin.symm q)) (fun q ↦ v' (t.equivFin.symm q)) := by
  subst t
  exact heq_of_eq (funext fun q ↦ hv _ _ _)

private theorem tupleOf_normalized (w : ((E G).presheaf.value Y).obj n) :
    (extensionValueIso G (coendOldFamily f)).hom.app n (act (E G) (coendOldArrow f) w) =
      fun q ↦ oldValueAt f ((extensionValueIso G Y).hom.app n w) ((oldPositions f).equivFin.symm q) := by
  obtain ⟨v, rfl⟩ := ((isIso_iff_bijective ((extensionValueIso G Y).inv.app n)).mp inferInstance).2 w
  rw [Iso.inv_hom_id_app_apply]
  exact funext (E_act G (coendOldArrow f) v)

private theorem extensionValue_heq {U V : Family.NonemptyFamily C} (e : U = V)
    (w : ((E G).presheaf.value U).obj n) (v : ((E G).presheaf.value V).obj n)
    (h : HEq ((extensionValueIso G U).hom.app n w) ((extensionValueIso G V).hom.app n v)) :
    HEq w v := by
  subst V
  exact heq_of_eq (((isIso_iff_bijective ((extensionValueIso G U).hom.app n)).mp inferInstance).1 (eq_of_heq h))

private theorem generator_eq {D : SSet.{u}} {U V : Family.NonemptyFamily C} (e : U = V)
    (a : Family.SurjArrow X (attachmentFamily U.val c r hr) n)
    (b : Family.SurjArrow X (attachmentFamily V.val c r hr) n) (hab : HEq a b)
    (w : ((E G).presheaf.value U).obj n) (v : ((E G).presheaf.value V).obj n) (hwv : HEq w v)
    (t : D.obj n) :
    (⟨U, a, (w, t)⟩ : Generator (attachmentShift c r hr)
      ((tensorSimplicialParameter (E G)).obj D).presheaf X n) = ⟨V, b, (v, t)⟩ := by
  subst V
  cases eq_of_heq hab
  cases eq_of_heq hwv
  rfl

include sq hb in
private theorem shiftedRepresentative_unique {D : SSet.{u}} (t : D.obj n)
    (w : ((E G).presheaf.value Y).obj n) (v : ((E G).presheaf.value Z).obj n)
    (l : Fin r → L.obj n) (hl : Function.Injective l) (hf : ∀ q, l q ∉ Set.range (b.app n))
    (e : ∀ p, rawTupleAt (i := i) (j := j) f ((extensionValueIso G Y).hom.app n w) l p =
      rawTupleAt (i := i) (j := j) g ((extensionValueIso G Z).hom.app n v) l p) :
    Quot.mk (Balance (attachmentShift c r hr) ((tensorSimplicialParameter (E G)).obj D).presheaf X n)
      ⟨Y, f, (w, t)⟩ =
    Quot.mk (Balance (attachmentShift c r hr) ((tensorSimplicialParameter (E G)).obj D).presheaf X n)
      ⟨Z, g, (v, t)⟩ := by
  let ws := (extensionValueIso G Y).hom.app n w
  let vs := (extensionValueIso G Z).hom.app n v
  have hdata (p : Fin X.val.size) :
      tagMask f p = tagMask g p ∧ (tagMask f p ≠ none → HEq (f.val.hom p) (g.val.hom p)) := by
    rcases e₁ : attachTag r Y.val (f.val.index p) with q | q <;>
      rcases e₂ : attachTag r Z.val (g.val.index p) with q' | q'
    · unfold tagMask
      rw [e₁, e₂]
      exact ⟨rfl, fun h ↦ False.elim (h rfl)⟩
    · have eq := (rawTupleAt_old f ws l ⟨p, (mem_oldPositions f p).2 ⟨q, e₁⟩⟩).symm.trans
        ((e p).trans (rawTupleAt_fresh g vs l e₂))
      cases orderedAttachmentCoordinate_injective sq hb hl hf eq
    · have eq := (rawTupleAt_fresh f ws l e₁).symm.trans ((e p).trans
        (rawTupleAt_old g vs l ⟨p, (mem_oldPositions g p).2 ⟨q', e₂⟩⟩))
      cases orderedAttachmentCoordinate_injective sq hb hl hf eq
    · obtain ⟨eq, hh⟩ := rawTupleAt_same_fresh f g sq hb ws vs l hl hf e₁ e₂ (e p)
      exact ⟨by rw [tagMask, tagMask, e₁, e₂, eq]; rfl, fun _ ↦ hh⟩
  have hm p := (hdata p).1
  have es : oldPositions f = oldPositions g :=
    Finset.ext fun p ↦ by rw [mem_oldPositions_iff_mask, hm p, ← mem_oldPositions_iff_mask]
  have efam := coendOldFamily_eq f g es
  have harr := coendNormalizeArrow_heq_of_tagMask f g hm (fun p ↦ (hdata p).2)
  have hvec := oldVector_heq (oldPositions f) (oldPositions g) es (oldValueAt f ws) (oldValueAt g vs)
    (fun p hp hp' ↦ rawTupleAt_same_old f g sq hb ws vs l hl hf p hp hp' (e p))
  have hwv : HEq (act (E G) (coendOldArrow f) w) (act (E G) (coendOldArrow g) v) := by
    apply extensionValue_heq efam
    rw [tupleOf_normalized f w, tupleOf_normalized g v]
    exact hvec
  exact (shiftedRepresentative_normalize f G D w t).symm.trans
    ((congrArg (Quot.mk _) (generator_eq efam _ _ harr _ _ hwv t)).trans
      (shiftedRepresentative_normalize g G D v t))

end Coordinates

end HigherToposTheory.EnrichedProductReflection.Diagram

namespace HigherToposTheory.EnrichedProductReflection.Diagram
open SimplicialPresheafDiagram


variable {C : SmallSimplicialCategory.{u}} {K L : SSet.{u}} {c : C}
  {G P : SimplicialPresheafDiagram C} {b : K ⟶ L} {a : (freeAt c).obj K ⟶ G}
  {j : (freeAt c).obj L ⟶ P} {i : G ⟶ P}
  (sq : IsPushout ((freeAt c).map b) a j i) (hb : ∀ n, Function.Injective (b.app n))
  {X : Family.NonemptyFamily C} {r : ℕ} (hr : 0 < r) {n : SimplexCategoryᵒᵖ}

private abbrev emptyFamily : Family C := ⟨0, Fin.elim0⟩

private def freshIndex (q : Fin ((emptyFamily (C := C)).size + r)) : Fin r :=
  (attachTag r (emptyFamily (C := C)) q).elim Fin.elim0 id

private lemma freshIndex_tag (q : Fin ((emptyFamily (C := C)).size + r)) :
    attachTag r (emptyFamily (C := C)) q = Sum.inr (freshIndex q) := by
  unfold freshIndex
  cases attachTag r (emptyFamily (C := C)) q with
  | inl p => exact Fin.elim0 p
  | inr p => rfl

private theorem allFreshTarget (q : Fin ((emptyFamily (C := C)).size + r)) :
    (attachmentFamily (emptyFamily (C := C)) c r hr).val.obj q = c := by
  change Sum.elim (emptyFamily (C := C)).obj (fun _ ↦ c) (attachTag r (emptyFamily (C := C)) q) = c
  rw [freshIndex_tag]
  rfl

private def freshHom
    (f : Family.SurjArrow X (attachmentFamily (emptyFamily (C := C)) c r hr) n) (p : Fin X.val.size) :
    H (X.val.obj p) c n :=
  Eq.recOn (motive := fun z _ ↦ H (X.val.obj p) z n) (allFreshTarget hr (f.val.index p)) (f.val.hom p)

private theorem freshHom_heq
    (f : Family.SurjArrow X (attachmentFamily (emptyFamily (C := C)) c r hr) n) (p : Fin X.val.size) :
    HEq (freshHom hr f p) (f.val.hom p) :=
  @eqRec_heq C (fun z ↦ H (X.val.obj p) z n) _ _ (allFreshTarget hr (f.val.index p)) (f.val.hom p)

private theorem allFresh_act (l : Fin r → L.obj n)
    (f : Family.SurjArrow X (attachmentFamily (emptyFamily (C := C)) c r hr) n) (p : Fin X.val.size) :
    act P (f.val.hom p) (attachmentEntries (i := i) (j := j) emptyFamily hr
      (fun q ↦ Fin.elim0 q) l (f.val.index p)) =
    orderedAttachmentCoordinate (i := i) (j := j) l (Sum.inr (freshIndex (f.val.index p), freshHom hr f p)) := by
  let q := f.val.index p
  let v := attachmentEntries (i := i) (j := j) emptyFamily hr (fun q ↦ Fin.elim0 q) l q
  have hv : HEq v ((component j c).app n (l (freshIndex q), identity c n)) := by
    change HEq (attachmentEntry (i := i) (j := j) emptyFamily (fun q ↦ Fin.elim0 q) l
      (attachTag r (emptyFamily (C := C)) q)) _
    rw [freshIndex_tag q]
    rfl
  have hact {x y y' : C} (e : y = y') {g : H x y n} {g' : H x y' n}
      {v : (P.presheaf.value y).obj n} {v' : (P.presheaf.value y').obj n}
      (hg : HEq g g') (hv : HEq v v') : act P g v = act P g' v' := by
    subst y'
    cases eq_of_heq hg
    cases eq_of_heq hv
    rfl
  refine (hact (allFreshTarget hr q) (freshHom_heq hr f p).symm hv).trans ?_
  have h := (component_act j (freshHom hr f p) (l (freshIndex q), identity c n)).symm
  rw [freeAt_act] at h
  simpa only [orderedAttachmentCoordinate, Sum.elim_inr, comp_identity] using h

include sq hb in
private theorem allFreshRepresentatives_injective (l : Fin r → L.obj n)
    (hl : Function.Injective l) (hf : ∀ p, l p ∉ Set.range (b.app n))
    (f g : Family.SurjArrow X (attachmentFamily (emptyFamily (C := C)) c r hr) n)
    (h : ∀ p, act P (f.val.hom p) (attachmentEntries (i := i) (j := j) emptyFamily hr
        (fun q ↦ Fin.elim0 q) l (f.val.index p)) =
      act P (g.val.hom p) (attachmentEntries (i := i) (j := j) emptyFamily hr
        (fun q ↦ Fin.elim0 q) l (g.val.index p))) :
    f = g := by
  have hpair p : (freshIndex (f.val.index p), freshHom hr f p) =
      (freshIndex (g.val.index p), freshHom hr g p) := by
    have hp := h p
    rw [allFresh_act hr l f p, allFresh_act hr l g p] at hp
    exact Sum.inr.inj (orderedAttachmentCoordinate_injective sq hb hl hf hp)
  apply Subtype.ext
  apply Family.Arrow.ext_coords
  · intro p
    apply (attachTag r (emptyFamily (C := C))).injective
    rw [freshIndex_tag (f.val.index p), freshIndex_tag (g.val.index p)]
    exact congrArg Sum.inr (congrArg Prod.fst (hpair p))
  · intro p
    exact (freshHom_heq hr f p).symm.trans ((heq_of_eq (congrArg Prod.snd (hpair p))).trans
      (freshHom_heq hr g p))

end HigherToposTheory.EnrichedProductReflection.Diagram

namespace HigherToposTheory.EnrichedProductReflection.Diagram

private theorem relativeCell_exterior_parameter_injective {A B : SSet.{u}} (i : A ⟶ B)
    {d : ℕ} {n : SimplexCategoryᵒᵖ}
    {s t : SSet.relativeCellComplexOfMono.Cell i d} {a b : (Δ[d] : SSet.{u}).obj n}
    (ha : a ∉ (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).obj n)
    (hb : b ∉ (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).obj n)
    (h : s.map.app n a = t.map.app n b) : s = t ∧ a = b := by
  let f := SSet.stdSimplex.objEquiv a
  let g := SSet.stdSimplex.objEquiv b
  have : Epi f := by simpa [f, SimplexCategory.epi_iff_surjective, SSet.boundary] using! ha
  have : Epi g := by simpa [g, SimplexCategory.epi_iff_surjective, SSet.boundary] using! hb
  have e : B.map f.op s.simplex = B.map g.op t.simplex := by
    obtain ⟨n⟩ := n
    have ea : SSet.stdSimplex.objEquiv.symm f = a := SSet.stdSimplex.objEquiv.symm_apply_apply a
    have eb : SSet.stdSimplex.objEquiv.symm g = b := SSet.stdSimplex.objEquiv.symm_apply_apply b
    change (SSet.yonedaEquiv.symm s.simplex).app _ a = (SSet.yonedaEquiv.symm t.simplex).app _ b at h
    rwa [← ea, ← eb, SSet.yonedaEquiv_symm_app_objEquiv_symm,
      SSet.yonedaEquiv_symm_app_objEquiv_symm] at h
  have es : s = t := by
    ext
    exact Subtype.ext_iff.mp
      (B.unique_nonDegenerate_simplex _ f ⟨_, s.nonDegenerate⟩ rfl
        g ⟨_, t.nonDegenerate⟩ e)
  subst t
  have ef : f = g := B.unique_nonDegenerate_map _ f ⟨_, s.nonDegenerate⟩ rfl g ⟨_, s.nonDegenerate⟩ e
  exact ⟨rfl, SSet.stdSimplex.objEquiv.injective ef⟩

end HigherToposTheory.EnrichedProductReflection.Diagram

namespace HigherToposTheory.EnrichedProductReflection.Diagram

variable {C : SmallSimplicialCategory.{u}} {K L : SSet.{u}} {c : C}
  {G P : SimplicialPresheafDiagram C} {b : K ⟶ L} {a : (freeAt c).obj K ⟶ G}
  {j : (freeAt c).obj L ⟶ P} {i : G ⟶ P}
  (sq : IsPushout ((freeAt c).map b) a j i) (hb : ∀ n, Function.Injective (b.app n))

private theorem label_of_tag {Y : Family C} {r : ℕ} {n : SimplexCategoryᵒᵖ}
    (w : ∀ q : Fin Y.size, (G.presheaf.value (Y.obj q)).obj n)
    (l : Fin r → L.obj n) (hl : ∀ q, l q ∉ Set.range (b.app n))
    (p : Fin Y.size ⊕ Fin r) :
    attachmentLabel sq hb (attachmentEntry (i := i) (j := j) Y w l p) =
      (Sum.elim (fun _ ↦ none) (fun q ↦ some (l q)) p) := by
  rcases p with p | p
  · exact attachmentLabel_old sq hb (w p)
  · exact attachmentLabel_new sq hb ⟨l p, hl p⟩ _

include sq hb in
/-- Equality of represented tuples at a distinct fresh coefficient list forces
the same old mask and the same fresh tag on every coordinate. -/
private theorem attachmentRepresentatives_same_tags {X : Family.NonemptyFamily C} {Y Z : Family C}
    {r : ℕ} (hr : 0 < r) {n : SimplexCategoryᵒᵖ}
    (w : ∀ q : Fin Y.size, (G.presheaf.value (Y.obj q)).obj n)
    (w' : ∀ q : Fin Z.size, (G.presheaf.value (Z.obj q)).obj n)
    (l : Fin r → L.obj n) (hlinj : Function.Injective l) (hl : ∀ q, l q ∉ Set.range (b.app n))
    (f : Family.SurjArrow X (attachmentFamily Y c r hr) n)
    (g : Family.SurjArrow X (attachmentFamily Z c r hr) n)
    (h : ∀ p, act P (f.val.hom p) (attachmentEntries (i := i) (j := j) Y hr w l (f.val.index p)) =
      act P (g.val.hom p) (attachmentEntries (i := i) (j := j) Z hr w' l (g.val.index p))) :
    ∀ p, Sum.elim (fun _ ↦ none) some (finSumFinEquiv.symm (f.val.index p)) =
      Sum.elim (fun _ ↦ none) some (finSumFinEquiv.symm (g.val.index p)) := by
  intro p
  have eq := congrArg (attachmentLabel sq hb) (h p)
  rw [attachmentLabel_act, attachmentLabel_act] at eq
  change attachmentLabel sq hb (attachmentEntry (i := i) (j := j) Y w l
    (finSumFinEquiv.symm (f.val.index p))) =
      attachmentLabel sq hb (attachmentEntry (i := i) (j := j) Z w' l
        (finSumFinEquiv.symm (g.val.index p))) at eq
  rw [label_of_tag sq hb w l hl, label_of_tag sq hb w' l hl] at eq
  generalize finSumFinEquiv.symm (f.val.index p) = u at eq ⊢
  generalize finSumFinEquiv.symm (g.val.index p) = v at eq ⊢
  cases u <;> cases v
  · rfl
  · cases eq
  · cases eq
  · exact congrArg some (hlinj (Option.some.inj eq))

include sq hb in
/-- An all-new representative and a nonempty-old-family representative cannot
give the same tuple over a fixed fresh coefficient ordering. -/
private theorem attachmentRepresentatives_empty_disjoint {X : Family.NonemptyFamily C} {Z : Family C}
    {r : ℕ} (hr : 0 < r) {n : SimplexCategoryᵒᵖ}
    (hZ : 0 < Z.size) (w' : ∀ q : Fin Z.size, (G.presheaf.value (Z.obj q)).obj n)
    (l : Fin r → L.obj n) (hlinj : Function.Injective l) (hl : ∀ q, l q ∉ Set.range (b.app n))
    (f : Family.SurjArrow X (attachmentFamily (⟨0, Fin.elim0⟩ : Family C) c r hr) n)
    (g : Family.SurjArrow X (attachmentFamily Z c r hr) n) :
    ¬ ∀ p, act P (f.val.hom p) (attachmentEntries (i := i) (j := j) ⟨0, Fin.elim0⟩ hr
      (fun q ↦ Fin.elim0 q) l (f.val.index p)) =
      act P (g.val.hom p) (attachmentEntries (i := i) (j := j) Z hr w' l (g.val.index p)) := by
  intro h
  obtain ⟨p, hp⟩ := g.property (finSumFinEquiv (Sum.inl ⟨0, hZ⟩))
  have he := attachmentRepresentatives_same_tags sq hb hr (fun q ↦ Fin.elim0 q) w' l hlinj hl f g h p
  rw [hp, Equiv.symm_apply_apply] at he
  generalize finSumFinEquiv.symm (f.val.index p) = s at he
  rcases s with s | s
  · exact Fin.elim0 s
  · cases he

end HigherToposTheory.EnrichedProductReflection.Diagram

namespace HigherToposTheory.EnrichedProductReflection.Diagram

open SimplicialPresheafDiagram

variable {C : SmallSimplicialCategory.{u}} {K L : SSet.{u}} {c : C}
  {G P : SimplicialPresheafDiagram C} {b : K ⟶ L} {a : (freeAt c).obj K ⟶ G}
  {j : (freeAt c).obj L ⟶ P} {i : G ⟶ P}
  (sq : IsPushout ((freeAt c).map b) a j i) (hb : ∀ n, Function.Injective (b.app n))
  {k d : ℕ} {X : Family.NonemptyFamily C} {n : SimplexCategoryᵒᵖ}

private theorem support_inj_exterior {s t : Sym (L.obj n) (k + 1)}
    (hs : s ∉ (attachmentCoefficientBoundary b (k + 1)).obj n)
    (ht : t ∉ (attachmentCoefficientBoundary b (k + 1)).obj n)
    (he : freshSupport b s = freshSupport b t) : s = t := by
  obtain ⟨hn, hf⟩ := (notMem_attachmentCoefficientBoundary_iff b _).1 hs
  obtain ⟨hn', hf'⟩ := (notMem_attachmentCoefficientBoundary_iff b _).1 ht
  apply Subtype.ext
  apply (hn.ext hn').2
  intro x
  have ha : x ∈ s ↔ x ∈ freshSupport b s := by
    rw [mem_freshSupport]
    exact ⟨fun h ↦ ⟨h, hf x h⟩, And.left⟩
  have hb' : x ∈ t ↔ x ∈ freshSupport b t := by
    rw [mem_freshSupport]
    exact ⟨fun h ↦ ⟨h, hf' x h⟩, And.left⟩
  exact ha.trans (he ▸ hb'.symm)

private theorem exterior_labels {cell : SSet.relativeCellComplexOfMono.Cell
      (attachmentCoefficientBoundary b (k + 1)).ι d}
    {t : (Δ[d] : SSet.{u}).obj n} (ht : t ∉ (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).obj n) :
    let l := attachmentLabelsAt k (coefficientCellLabels k d cell) n t
    unorderedCoefficients l ∉ (attachmentCoefficientBoundary b (k + 1)).obj n ∧
      Function.Injective l ∧ ∀ q, l q ∉ Set.range (b.app n) := by
  dsimp
  let l := attachmentLabelsAt k (coefficientCellLabels k d cell) n t
  have hn : unorderedCoefficients l ∉ (attachmentCoefficientBoundary b (k + 1)).obj n := by
    rw [coefficientCellLabels_eq]
    intro h
    apply ht
    rw [← attachmentCoefficient_cell_boundary b cell]
    have he : attachmentCoefficientBoundary b (k + 1) ≤ coefficientSkeleton (b := b) k d := by
      rw [← coefficientSkeleton_zero (b := b) k]
      exact (SSet.skeletonOfMono (attachmentCoefficientBoundary b (k + 1)).ι).monotone (Nat.zero_le d)
    exact he n h
  obtain ⟨hd, hf⟩ := (notMem_attachmentCoefficientBoundary_iff b _).1 hn
  refine ⟨hn, ?_, fun q ↦ hf _ ((mem_unorderedCoefficients l).2 ⟨q, rfl⟩)⟩
  intro p q e
  exact Multiset.inj_on_of_nodup_map (f := l) (s := (Finset.univ : Finset (Fin (k + 1))).val)
    hd p (Finset.mem_univ p) q (Finset.mem_univ q) e

private theorem coefficientCellInterior_support (s : CoefficientAttachmentIndex b k d)
    (v : (((coefficientCellFunctor G c k s.1).obj (Δ[d] : SSet.{u})).presheaf.value X).obj n) :
    newLabels sq hb X n ((component (coefficientCellInterior sq hb k d s) X).app n v).val.val =
      freshSupport b (unorderedCoefficients
        (attachmentLabelsAt k (coefficientCellLabels k d s.2) n (coefficientCellParameter k d s X n v))) := by
  obtain ⟨old, cell⟩ := s
  cases old
  · obtain ⟨t, f⟩ := v
    have e := funext (allFreshAttachment_representative sq hb k _ (coefficientCellLabels k d cell)
      (coefficientCellLabels_top k d cell) f t)
    change newLabels sq hb X n ((component (allFreshAttachment sq hb k _ (coefficientCellLabels k d cell)
      (coefficientCellLabels_top k d cell)) X).app n (t, f)).val.val = _
    rw [e]
    exact newLabels_attachmentEntries sq hb (Nat.succ_pos k) _ _ f
  · refine Quot.inductionOn v ?_
    rintro ⟨Y, f, w, t⟩
    have e := funext (shiftedAttachment_representative sq hb k _ (coefficientCellLabels k d cell)
      (coefficientCellLabels_top k d cell) f w t)
    change newLabels sq hb X n ((component (shiftedAttachment sq hb k _ (coefficientCellLabels k d cell)
      (coefficientCellLabels_top k d cell)) X).app n (Quot.mk _ ⟨Y, f, (w, t)⟩)).val.val = _
    rw [e]
    exact newLabels_attachmentEntries sq hb (Nat.succ_pos k) _ _ f

private abbrev valueOfCell (s : CoefficientAttachmentIndex b k d) :=
  (((coefficientCellFunctor G c k s.1).obj (Δ[d] : SSet.{u})).presheaf.value X).obj n

include sq hb in
private theorem coefficientCell_exterior_injective
    (s s' : CoefficientAttachmentIndex b k d)
    (v : valueOfCell (G := G) (c := c) (X := X) (n := n) s)
    (v' : valueOfCell (G := G) (c := c) (X := X) (n := n) s')
    (h₁ : coefficientCellParameter k d s X n v ∉ (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).obj n)
    (h₂ : coefficientCellParameter k d s' X n v' ∉ (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).obj n)
    (h : (component (coefficientCellInterior sq hb k d s) X).app n v =
      (component (coefficientCellInterior sq hb k d s') X).app n v') :
    (⟨s, v⟩ : Sigma (valueOfCell (G := G) (c := c) (X := X) (n := n))) = ⟨s', v'⟩ := by
  have hr := congrArg (fun z ↦ newLabels sq hb X n z.val.val) h
  rw [coefficientCellInterior_support sq hb, coefficientCellInterior_support sq hb] at hr
  obtain ⟨hs, hl, hf⟩ := exterior_labels (cell := s.2) h₁
  obtain ⟨hs', _, _⟩ := exterior_labels (cell := s'.2) h₂
  have he := support_inj_exterior hs hs' hr
  rw [coefficientCellLabels_eq, coefficientCellLabels_eq] at he
  obtain ⟨eCell, eParam⟩ := relativeCell_exterior_parameter_injective _ h₁ h₂ he
  obtain ⟨old, cell⟩ := s
  obtain ⟨old', cell'⟩ := s'
  dsimp at eCell
  subst cell'
  let l := fun t ↦ attachmentLabelsAt k (coefficientCellLabels k d cell) n t
  cases old <;> cases old'
  · obtain ⟨u, f⟩ := v
    obtain ⟨u', f'⟩ := v'
    change u = u' at eParam
    subst u'
    have hvals (p : Fin X.val.size) := congrFun (congrArg (fun z ↦ z.val.val) h) p
    have e (p : Fin X.val.size) :=
      (allFreshAttachment_representative sq hb k _ _ (coefficientCellLabels_top k d cell) f u p).symm.trans
        ((hvals p).trans (allFreshAttachment_representative sq hb k _ _ (coefficientCellLabels_top k d cell) f' u p))
    have hff := allFreshRepresentatives_injective sq hb (Nat.succ_pos k) (l u) hl hf f f' e
    subst f'
    rfl
  · obtain ⟨u, f⟩ := v
    revert eParam h
    refine Quot.inductionOn v' ?_
    rintro ⟨Y, g, w, u'⟩ h eParam
    change u = u' at eParam
    subst u'
    have hvals (p : Fin X.val.size) := congrFun (congrArg (fun z ↦ z.val.val) h) p
    have e (p : Fin X.val.size) :=
      (allFreshAttachment_representative sq hb k _ _ (coefficientCellLabels_top k d cell) f u p).symm.trans
        ((hvals p).trans (shiftedAttachment_representative sq hb k _ _ (coefficientCellLabels_top k d cell) g w u p))
    exact False.elim (attachmentRepresentatives_empty_disjoint sq hb (Nat.succ_pos k) Y.property
      ((extensionValueIso G Y).hom.app n w) (l u) hl hf f g e)
  · obtain ⟨u', g⟩ := v'
    revert eParam h hl hf
    refine Quot.inductionOn v ?_
    rintro ⟨Y, f, w, u⟩ hl hf h eParam
    change u = u' at eParam
    subst u'
    have hvals (p : Fin X.val.size) := congrFun (congrArg (fun z ↦ z.val.val) h) p
    have e (p : Fin X.val.size) :=
      (allFreshAttachment_representative sq hb k _ _ (coefficientCellLabels_top k d cell) g u p).symm.trans
        ((hvals p).symm.trans (shiftedAttachment_representative sq hb k _ _ (coefficientCellLabels_top k d cell) f w u p))
    exact False.elim (attachmentRepresentatives_empty_disjoint sq hb (Nat.succ_pos k) Y.property
      ((extensionValueIso G Y).hom.app n w) (l u) hl hf g f e)
  · revert eParam h hl hf
    refine Quot.inductionOn v ?_
    rintro ⟨Y, f, w, u⟩ hl hf h eParam
    revert eParam h
    refine Quot.inductionOn v' ?_
    rintro ⟨Z, g, w', u'⟩ h eParam
    change u = u' at eParam
    subst u'
    have hvals (p : Fin X.val.size) := congrFun (congrArg (fun z ↦ z.val.val) h) p
    have e (p : Fin X.val.size) :=
      (shiftedAttachment_representative sq hb k _ _ (coefficientCellLabels_top k d cell) f w u p).symm.trans
        ((hvals p).trans (shiftedAttachment_representative sq hb k _ _ (coefficientCellLabels_top k d cell) g w' u p))
    exact congrArg (Sigma.mk (true, cell))
      (shiftedRepresentative_unique f g sq hb u w w' (l u) hl hf e)

end HigherToposTheory.EnrichedProductReflection.Diagram

namespace HigherToposTheory.EnrichedProductReflection.Diagram

open SimplicialPresheafDiagram

private theorem parameter_action_pair {B : SmallSimplicialCategory.{u}}
    (M : SimplicialPresheafDiagram B) (K : SSet.{u})
    {x y : B} {n : SimplexCategoryᵒᵖ}
    (h : (x ⟶[SSet.{u}] y).obj n) (v : (M.presheaf.value y).obj n) (k : K.obj n) :
    act ((tensorSimplicialParameter M).obj K) h (v, k) = (act M h v, k) := by
  have e : ((tensorSimplicialParameter M).obj K).presheaf.action x y = parameterAction M K x y := by
    simp only [tensorSimplicialParameter, parameterDiagram, SimplicialPresheaf.ofAction_action]
    rfl
  let z : ((x ⟶[SSet.{u}] y) ⊗ (M.presheaf.value y ⊗ K)).obj n := (h, v, k)
  exact congrArg (fun a ↦ a.app n z) e

private def coendParameterMap {B D : SmallSimplicialCategory.{u}}
    (ψ : B ⟶ D) (M : SimplicialPresheafDiagram B) {K L : SSet.{u}}
    (x : D) (n : SimplexCategoryᵒᵖ) (g : K.obj n → L.obj n) :
    Coend ψ ((tensorSimplicialParameter M).obj K).presheaf x n →
      Coend ψ ((tensorSimplicialParameter M).obj L).presheaf x n :=
  Quot.map
    (fun z : Generator ψ ((tensorSimplicialParameter M).obj K).presheaf x n ↦
      ⟨z.1, z.2.1, (z.2.2.1, g z.2.2.2)⟩) (by
    intro v w hr
    cases hr with
    | @step y z f h t =>
      rcases t with ⟨v, k⟩
      change Balance ψ ((tensorSimplicialParameter M).obj L).presheaf x n ⟨y, f, (act ((tensorSimplicialParameter M).obj K) h (v, k) |>.1,
        g (act ((tensorSimplicialParameter M).obj K) h (v, k) |>.2))⟩
        ⟨z, SimplicialPresheafDiagram.comp f (mapH ψ h), (v, g k)⟩
      rw [parameter_action_pair]
      have e := Balance.step (i := ψ) (F := ((tensorSimplicialParameter M).obj L).presheaf) f h (v, g k)
      change Balance _ _ _ _ ⟨y, f, act ((tensorSimplicialParameter M).obj L) h (v, g k)⟩ _ at e
      rwa [parameter_action_pair] at e)

private theorem coendParameterMap_injective {B D : SmallSimplicialCategory.{u}}
    (ψ : B ⟶ D) (M : SimplicialPresheafDiagram B) {K L : SSet.{u}}
    (x : D) (n : SimplexCategoryᵒᵖ) (g : K.obj n → L.obj n) (hg : Function.Injective g) :
    Function.Injective (coendParameterMap ψ M x n g) := by
  intro u v he
  revert he
  refine Quot.inductionOn u (fun ⟨y, f, w, k⟩ h ↦ ?_)
  have : Nonempty (K.obj n) := ⟨k⟩
  have hi (z : Coend ψ ((tensorSimplicialParameter M).obj K).presheaf x n) :
      coendParameterMap ψ M x n (Function.invFun g) (coendParameterMap ψ M x n g z) = z := by
    refine Quot.inductionOn z ?_
    rintro ⟨y, f, w, k⟩
    change Quot.mk (Balance ψ ((tensorSimplicialParameter M).obj K).presheaf x n)
      ⟨y, f, (w, Function.invFun g (g k))⟩ =
        Quot.mk (Balance ψ ((tensorSimplicialParameter M).obj K).presheaf x n) ⟨y, f, (w, k)⟩
    rw [Function.leftInverse_invFun hg k]
  exact (hi _).symm.trans ((congrArg (coendParameterMap ψ M x n (Function.invFun g)) h).trans (hi _))

/-- Reparameterization of the shifted tensor has exactly the degreewise image
of the parameter map. -/
private theorem coendParameterMap_range {B D : SmallSimplicialCategory.{u}}
    (ψ : B ⟶ D) (M : SimplicialPresheafDiagram B) {K L : SSet.{u}}
    (x : D) (n : SimplexCategoryᵒᵖ) (g : K.obj n → L.obj n)
    (v : Coend ψ ((tensorSimplicialParameter M).obj L).presheaf x n) :
    v ∈ Set.range (coendParameterMap ψ M x n g) ↔
      extendTensorParameterDegree ψ M L x n v ∈ Set.range g := by
  constructor
  · rintro ⟨v, rfl⟩
    refine Quot.inductionOn v ?_
    rintro ⟨y, f, w, k⟩
    exact ⟨k, rfl⟩
  · refine Quot.inductionOn v ?_
    rintro ⟨y, f, w, l⟩ ⟨k, hk⟩
    change g k = l at hk
    refine ⟨Quot.mk _ ⟨y, f, (w, k)⟩, ?_⟩
    change Quot.mk (Balance ψ ((tensorSimplicialParameter M).obj L).presheaf x n) ⟨y, f, (w, g k)⟩ =
      Quot.mk _ ⟨y, f, (w, l)⟩
    rw [hk]

private theorem coendParameterMap_eq {B D : SmallSimplicialCategory.{u}}
    (ψ : B ⟶ D) (M : SimplicialPresheafDiagram B) {K L : SSet.{u}}
    (x : D) (n : SimplexCategoryᵒᵖ) (b : K ⟶ L)
    (v : Coend ψ ((tensorSimplicialParameter M).obj K).presheaf x n) :
    coendParameterMap ψ M x n (b.app n) v =
      (component ((extend ψ).map ((tensorSimplicialParameter M).map b)) x).app n v := by
  refine Quot.inductionOn v ?_
  rintro ⟨y, f, w, k⟩
  rw [extend_component]
  change Quot.mk (Balance ψ ((tensorSimplicialParameter M).obj L).presheaf x n) ⟨y, f, (w, b.app n k)⟩ =
    Quot.mk _ ⟨y, f, (component ((tensorSimplicialParameter M).map b) y).app n (w, k)⟩
  rw [component_parameterMap]
  rfl

private theorem extendTensorParameter_map_injective {B D : SmallSimplicialCategory.{u}}
    (ψ : B ⟶ D) (M : SimplicialPresheafDiagram B) {K L : SSet.{u}}
    (x : D) (n : SimplexCategoryᵒᵖ) (b : K ⟶ L) (h : Function.Injective (b.app n)) :
    Function.Injective ((component ((extend ψ).map ((tensorSimplicialParameter M).map b)) x).app n) := by
  intro v w e
  apply coendParameterMap_injective ψ M x n _ h
  exact (coendParameterMap_eq ψ M x n b v).trans (e.trans (coendParameterMap_eq ψ M x n b w).symm)


/-- The specified enriched left Kan map hits every representative whose
parameter lies in the image of the simplicial map. -/
private theorem extendTensorParameter_map_exists_preimage {B D : SmallSimplicialCategory.{u}}
    (ψ : B ⟶ D) (M : SimplicialPresheafDiagram B) {K L : SSet.{u}}
    (x : D) (n : SimplexCategoryᵒᵖ) (b : K ⟶ L)
    (v : (((extend ψ).obj ((tensorSimplicialParameter M).obj L)).presheaf.value x).obj n)
    (hv : extendTensorParameterDegree ψ M L x n v ∈ Set.range (b.app n)) :
    ∃ w, (component ((extend ψ).map ((tensorSimplicialParameter M).map b)) x).app n w = v := by
  obtain ⟨w, hw⟩ := (coendParameterMap_range ψ M x n (b.app n) v).2 hv
  exact ⟨w, (coendParameterMap_eq ψ M x n b w).symm.trans hw⟩


/-- Each actual coefficient boundary inclusion is degreewise injective. -/
private theorem coefficientCellLeft_injective {C : SmallSimplicialCategory.{u}} {K L : SSet.{u}}
    {b : K ⟶ L} (G : SimplicialPresheafDiagram C) (c : C) (k d : ℕ)
    (s : CoefficientAttachmentIndex b k d) (X : Family.NonemptyFamily C) (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((component ((coefficientCellFunctor G c k s.1).map (∂Δ[d]).ι) X).app n) := by
  obtain ⟨old, cell⟩ := s
  cases old
  · rintro ⟨a, f⟩ ⟨a', f'⟩ h
    change (component ((freeAt (C := Family.envelopeNonempty C) (allFreshAt c k)).map (∂Δ[d]).ι) X).app n
      (a, f) = (component ((freeAt (C := Family.envelopeNonempty C) (allFreshAt c k)).map (∂Δ[d]).ι) X).app n
        (a', f') at h
    have e₁ := freeAt_component (C := Family.envelopeNonempty C) (allFreshAt c k) X (∂Δ[d]).ι n a f
    have e₂ := freeAt_component (C := Family.envelopeNonempty C) (allFreshAt c k) X (∂Δ[d]).ι n a' f'
    have e := e₁.symm.trans (h.trans e₂)
    exact Prod.ext (Subtype.val_injective (congrArg Prod.fst e))
      (congrArg (fun z : (Δ[d] : SSet.{u}).obj n × _ ↦ z.2) e)
  · exact extendTensorParameter_map_injective (attachmentShift c (k + 1) (Nat.succ_pos k))
      (E G) X n (∂Δ[d]).ι Subtype.val_injective

/-- A representative lying over a boundary simplex has an actual preimage in
the corresponding coefficient cell domain. -/
private theorem coefficientCellLeft_exists_preimage {C : SmallSimplicialCategory.{u}} {K L : SSet.{u}}
    {b : K ⟶ L} (G : SimplicialPresheafDiagram C) (c : C) (k d : ℕ)
    (s : CoefficientAttachmentIndex b k d) (X : Family.NonemptyFamily C) (n : SimplexCategoryᵒᵖ)
    (v : (((coefficientCellFunctor G c k s.1).obj (Δ[d] : SSet.{u})).presheaf.value X).obj n)
    (hv : coefficientCellParameter k d s X n v ∈ (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).obj n) :
    ∃ w, (component ((coefficientCellFunctor G c k s.1).map (∂Δ[d]).ι) X).app n w = v := by
  obtain ⟨old, cell⟩ := s
  cases old
  · rcases v with ⟨t, f⟩
    refine ⟨⟨⟨t, hv⟩, f⟩, ?_⟩
    exact freeAt_component (C := Family.envelopeNonempty C) (allFreshAt c k) X (∂Δ[d]).ι n ⟨t, hv⟩ f
  · exact extendTensorParameter_map_exists_preimage (attachmentShift c (k + 1) (Nat.succ_pos k))
      (E G) X n (∂Δ[d]).ι v ⟨⟨_, hv⟩, rfl⟩


/-- At an object and degree, each individual corrected cell square is a pullback. -/
private theorem coefficientCell_degreePullback {C : SmallSimplicialCategory.{u}} {K L : SSet.{u}} {c : C}
    {G P : SimplicialPresheafDiagram C} {b : K ⟶ L} {a : (freeAt c).obj K ⟶ G}
    {j : (freeAt c).obj L ⟶ P} {i : G ⟶ P} (sq : IsPushout ((freeAt c).map b) a j i)
    (hb : ∀ n, Function.Injective (b.app n)) (k d : ℕ) (s : CoefficientAttachmentIndex b k d)
    (X : Family.NonemptyFamily C) (n : SimplexCategoryᵒᵖ) :
    let ev := degreeValue (C := Family.envelopeNonempty C) X n
    IsPullback
      (ev.map ((coefficientCellFunctor G c k s.1).map (∂Δ[d]).ι))
      (ev.map (coefficientCellBoundary sq hb k d s))
      (ev.map (coefficientCellInterior sq hb k d s))
      (ev.map (coefficientStageInclusion sq hb k
        ((SSet.skeletonOfMono (attachmentCoefficientBoundary b (k + 1)).ι).monotone (Nat.le_succ d)))) := by
  let ev := degreeValue (C := Family.envelopeNonempty C) X n
  let left := ev.map ((coefficientCellFunctor G c k s.1).map (∂Δ[d]).ι)
  let bound := ev.map (coefficientCellBoundary sq hb k d s)
  let cell := ev.map (coefficientCellInterior sq hb k d s)
  let hle := (SSet.skeletonOfMono (attachmentCoefficientBoundary b (k + 1)).ι).monotone (Nat.le_succ d)
  let incl := ev.map (coefficientStageInclusion sq hb k hle)
  change IsPullback left bound cell incl
  have hc : left ≫ cell = bound ≫ incl := by
    exact ((ev.map_comp _ _).symm.trans (congrArg ev.map (coefficientCellSquare_comm sq hb k d s))).trans
      (ev.map_comp _ _)
  have hbmono : Function.Injective incl := by
    intro x y e
    apply Subtype.ext
    exact (coefficientStageInclusion_value sq hb k hle X n x).symm.trans
      ((congrArg Subtype.val e).trans (coefficientStageInclusion_value sq hb k hle X n y))
  apply (Types.isPullback_iff _ _ _ _).2
  refine ⟨hc, fun x y h ↦ coefficientCellLeft_injective G c k d s X n h.1, ?_⟩
  intro v w h
  have hi : coefficientCellParameter k d s X n v ∈ (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).obj n := by
    apply (coefficientCellInterior_preimage sq hb k d s X n v).mp
    change ((coefficientStageValueIso sq hb k d X).hom.app n (cell v)).val ∈ _
    rw [h, coefficientStageValueIso, Iso.refl_hom]
    change ((component (coefficientStageInclusion sq hb k hle) X).app n w).val ∈ _
    exact (coefficientStageInclusion_value sq hb k hle X n w).symm ▸ w.property
  obtain ⟨p, hp⟩ := coefficientCellLeft_exists_preimage G c k d s X n v hi
  refine ⟨p, hp, hbmono ?_⟩
  have e := congrArg (fun u ↦ u p) hc
  change cell (left p) = incl (bound p) at e
  exact e.symm.trans (congrArg cell hp |>.trans h)

end HigherToposTheory.EnrichedProductReflection.Diagram

namespace HigherToposTheory

private theorem coproductPushout_of_individualPullbacks {J : Type u} {A B : J → Type u}
    (U : Cofan A) (V : Cofan B) (hU : IsColimit U) (hV : IsColimit V)
    {X Y : Type u} (l : U.pt ⟶ V.pt) (q : U.pt ⟶ X) (s : V.pt ⟶ Y) (r : X ⟶ Y)
    [Mono r] (w : l ≫ s = q ≫ r)
    (f : ∀ j, A j ⟶ B j) (a : ∀ j, A j ⟶ X) (b : ∀ j, B j ⟶ Y)
    (hl : ∀ j, U.inj j ≫ l = f j ≫ V.inj j)
    (hq : ∀ j, U.inj j ≫ q = a j) (hs : ∀ j, V.inj j ≫ s = b j)
    (hleft : ∀ j, Function.Injective (f j))
    (hp : ∀ j, IsPullback (f j) (a j) (b j) r)
    (hc : ∀ y : Y, y ∉ Set.range r → ∃ j x, b j x = y)
    (he : ∀ j k (x : B j) (y : B k), x ∉ Set.range (f j) → y ∉ Set.range (f k) →
      b j x = b k y → (⟨j, x⟩ : Sigma B) = ⟨k, y⟩) :
    IsPushout q l r s := by
  have hl' (j : J) (x : A j) : l (U.inj j x) = V.inj j (f j x) :=
    congrArg (fun m : A j ⟶ V.pt ↦ m x) (hl j)
  have hq' (j : J) (x : A j) : q (U.inj j x) = a j x :=
    congrArg (fun m : A j ⟶ X ↦ m x) (hq j)
  have hs' (j : J) (x : B j) : s (V.inj j x) = b j x :=
    congrArg (fun m : B j ⟶ Y ↦ m x) (hs j)
  refine Types.isPushout_of_isPullback_of_mono' ((Types.isPullback_iff _ _ _ _).2 ⟨w.symm, ?_, ?_⟩) ?_ ?_
  · intro x y h
    obtain ⟨j, x, rfl⟩ := U.inj_jointly_surjective_of_isColimit hU x
    obtain ⟨k, y, rfl⟩ := U.inj_jointly_surjective_of_isColimit hU y
    have e : V.inj j (f j x) = V.inj k (f k y) := (hl' j x).symm.trans (h.2.trans (hl' k y))
    have ej := V.eq_of_inj_apply_eq_of_isColimit hV _ _ e
    subst k
    exact congrArg (U.inj j) (hleft j (V.inj_injective_of_isColimit hV j e))
  · intro y x h
    obtain ⟨j, x, rfl⟩ := V.inj_jointly_surjective_of_isColimit hV x
    have e := (hs' j x).symm.trans h.symm
    obtain ⟨z, hz, hz'⟩ := ((Types.isPullback_iff _ _ _ _).1 (hp j)).2.2 x y e
    exact ⟨U.inj j z, (hq' j z).trans hz', (hl' j z).trans (congrArg (V.inj j) hz)⟩
  · ext y
    simp only [Set.mem_univ, iff_true, Set.mem_union]
    by_cases hy : y ∈ Set.range r
    · exact Or.inl hy
    · obtain ⟨j, x, hx⟩ := hc y hy
      exact Or.inr ⟨V.inj j x, (hs' j x).trans hx⟩
  · intro x y hx hy h
    obtain ⟨j, x, rfl⟩ := V.inj_jointly_surjective_of_isColimit hV x
    obtain ⟨k, y, rfl⟩ := V.inj_jointly_surjective_of_isColimit hV y
    have hex (j : J) (x : B j) (hx : V.inj j x ∉ Set.range l) :
        x ∉ Set.range (f j) := by
      rintro ⟨z, rfl⟩
      exact hx ⟨U.inj j z, hl' j z⟩
    have e := he j k x y (hex j x hx) (hex k y hy) ((hs' j x).symm.trans (h.trans (hs' k y)))
    exact congrArg (fun z : Sigma B ↦ V.inj z.1 z.2) e

end HigherToposTheory

namespace HigherToposTheory.EnrichedProductReflection.Diagram

open SimplicialPresheafDiagram

variable {C : SmallSimplicialCategory.{u}} {K L : SSet.{u}} {c : C}
  {G P : SimplicialPresheafDiagram C} {b : K ⟶ L} {a : (freeAt c).obj K ⟶ G}
  {j : (freeAt c).obj L ⟶ P} {i : G ⟶ P}
  (sq : IsPushout ((freeAt c).map b) a j i) (hb : ∀ n, Function.Injective (b.app n))
  (k d : ℕ)

local instance : HasColimitsOfSize.{u, u} (SimplicialPresheafDiagram (Family.envelopeNonempty C)) :=
  hasColimitsOfSize_diagrams

theorem coefficientPushout (sq : IsPushout ((freeAt c).map b) a j i)
    (hb : ∀ n, Function.Injective (b.app n)) (k d : ℕ) : CoefficientPushout sq hb k d := by
  let S (s : CoefficientAttachmentIndex b k d) := (coefficientCellFunctor G c k s.1).obj (∂Δ[d] : SSet.{u})
  let T (s : CoefficientAttachmentIndex b k d) := (coefficientCellFunctor G c k s.1).obj (Δ[d] : SSet.{u})
  let f (s : CoefficientAttachmentIndex b k d) : S s ⟶ T s :=
    (coefficientCellFunctor G c k s.1).map (∂Δ[d]).ι
  let q := Limits.Sigma.desc (coefficientCellBoundary sq hb k d)
  let l := Limits.Sigma.map f
  let e := Limits.Sigma.desc (coefficientCellInterior sq hb k d)
  let hle := (SSet.skeletonOfMono (attachmentCoefficientBoundary b (k + 1)).ι).monotone (Nat.le_succ d)
  let r := coefficientStageInclusion sq hb k hle
  have w : l ≫ e = q ≫ r := by
    apply Limits.Sigma.hom_ext
    intro s
    simpa only [l, q, e, Category.assoc, Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_comp_desc,
      Limits.Sigma.ι_comp_desc_assoc] using coefficientCellSquare_comm sq hb k d s
  refine ⟨⟨w⟩, ⟨?_⟩⟩
  apply isColimitOfValues
  intro X
  apply evaluationJointlyReflectsColimits
  intro n
  let ev := degreeValue (C := Family.envelopeNonempty C) X n
  change IsColimit (ev.mapCocone (PushoutCocone.mk _ _ w))
  apply (isColimitMapCoconePushoutCoconeEquiv ev _).2
  apply IsPushout.isColimit
  apply IsPushout.flip
  let : PreservesColimitsOfShape (Discrete (CoefficientAttachmentIndex b k d)) (evaluateAt X) :=
    preservesColimitsOfShape_valueFunctor _
  let U := Cofan.mk (ev.obj (∐ S)) (fun s ↦ ev.map (Limits.Sigma.ι S s))
  let V := Cofan.mk (ev.obj (∐ T)) (fun s ↦ ev.map (Limits.Sigma.ι T s))
  have hU : IsColimit U :=
    isColimitCofanMkObjOfIsColimit ev S _ (coproductIsCoproduct S)
  have hV : IsColimit V :=
    isColimitCofanMkObjOfIsColimit ev T _ (coproductIsCoproduct T)
  have hr : Function.Injective (ev.map r) := by
    intro x y ee
    apply Subtype.ext
    exact (coefficientStageInclusion_value sq hb k hle X n x).symm.trans
      ((congrArg Subtype.val ee).trans (coefficientStageInclusion_value sq hb k hle X n y))
  let : Mono (ev.map r) := (mono_iff_injective _).2 hr
  refine coproductPushout_of_individualPullbacks U V hU hV (ev.map l) (ev.map q) (ev.map e)
    (ev.map r) ((ev.map_comp _ _).symm.trans ((congrArg ev.map w).trans (ev.map_comp _ _)))
    (fun s ↦ ev.map (f s)) (fun s ↦ ev.map (coefficientCellBoundary sq hb k d s))
    (fun s ↦ ev.map (coefficientCellInterior sq hb k d s)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    change ev.map (Limits.Sigma.ι S s) ≫ ev.map l = ev.map (f s) ≫ ev.map (Limits.Sigma.ι T s)
    rw [← ev.map_comp, ← ev.map_comp, Limits.Sigma.ι_map]
  · intro s
    change ev.map (Limits.Sigma.ι S s) ≫ ev.map q = _
    rw [← ev.map_comp, Limits.Sigma.ι_comp_desc]
  · intro s
    change ev.map (Limits.Sigma.ι T s) ≫ ev.map e = _
    rw [← ev.map_comp, Limits.Sigma.ι_comp_desc]
  · intro s
    exact coefficientCellLeft_injective G c k d s X n
  · exact fun s ↦ coefficientCell_degreePullback sq hb k d s X n
  · intro y hy
    apply coefficientCellInterior_covers sq hb k d n y
    intro hm
    apply hy
    let z : (coefficientStage sq hb k (coefficientSkeleton (b := b) k d) X : SSet.{u}).obj n :=
      ⟨y.val, hm⟩
    exact ⟨z, Subtype.ext (coefficientStageInclusion_value sq hb k hle X n z)⟩
  · intro s s' v v' hv hv' hvv'
    exact coefficientCell_exterior_injective sq hb s s' v v'
      (fun h ↦ hv (coefficientCellLeft_exists_preimage G c k d s X n v h))
      (fun h ↦ hv' (coefficientCellLeft_exists_preimage G c k d s' X n v' h)) hvv'

/-- The actual individual successor in Lurie's finite-label filtration is
a projective cofibration when the old diagram already has cofibrant extension. -/
theorem filtrationSuccessor_projectiveCofibration
    {I : SimplicialPresheafDiagram C} (hI : IsInitial I)
    (hG : projectiveCofibrations (Family.envelopeNonempty C) ((extensionIsInitial hI).to (E G))) :
    projectiveCofibrations (Family.envelopeNonempty C) (filtrationInclusion sq hb (Nat.le_succ k)) :=
  filtrationSuccessor_of_coefficientPushouts sq hb k hI hG (coefficientPushout sq hb k)

/-- HTT 5.5.9.8. The literal extension to the nonempty surjective product
envelope carries every projectively cofibrant input to a projectively
cofibrant diagram. -/
theorem extension_projectivelyCofibrant
    {I F : SimplicialPresheafDiagram C} (hI : IsInitial I)
    (hF : projectiveCofibrations C (hI.to F)) :
    projectiveCofibrations (Family.envelopeNonempty C) ((extensionIsInitial hI).to (E F)) :=
  extension_projectivelyCofibrant_of_coefficientPushouts coefficientPushout hI hF

end HigherToposTheory.EnrichedProductReflection.Diagram
