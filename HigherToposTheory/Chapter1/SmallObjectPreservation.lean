module

public import HigherToposTheory.Chapter3.MarkedAnodyne
public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import Mathlib.CategoryTheory.SmallObject.IsCardinalForSmallObjectArgument

import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Presentable.Comma

/-!
# The small object argument and filtered colimits

[HTT Proposition A.1.2.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=808),
April 2017, printed pp. 790–791.

The stages of Mathlib's small object argument attach a cell for each commutative
square from a generator. When both endpoints of each generator are
`κ`-presentable, the generator arrows are `κ`-presentable in the arrow category.
Thus each stage preserves `κ`-filtered colimits. This property passes to the
transfinite iteration and yields the preservation claim for the same
factorization whose left factor is a relative cell complex. Constructing the
factorization at the least suitable regular cardinal gives a single functor
that works at every suitable regular cardinal.
-/

open CategoryTheory Limits MorphismProperty Opposite

universe u v w t

namespace HigherToposTheory

/-- The composable-pair functor of a functorial factorization. Its action on a
commutative square uses the given map between the intermediate objects. -/
@[expose] public def factorizationDiagram {C : Type u} [Category.{v} C]
    {L R : MorphismProperty C} (data : FunctorialFactorizationData L R) :
    Arrow C ⥤ ComposableArrows C 2 :=
  { obj a := ComposableArrows.mk₂ (data.i.app a) (data.p.app a)
    map m := ComposableArrows.homMk₂ m.left (data.Z.map m) m.right
      (data.i.naturality m).symm (data.p.naturality m).symm
    map_id a := by
      apply ComposableArrows.hom_ext₂
      · rfl
      · exact data.Z.map_id a
      · rfl
    map_comp m n := by
      apply ComposableArrows.hom_ext₂
      · rfl
      · exact data.Z.map_comp m n
      · rfl }

/-- The two edges are the actual left and right maps of the factorization. -/
public theorem factorizationDiagram_obj {C : Type u} [Category.{v} C]
    {L R : MorphismProperty C} (data : FunctorialFactorizationData L R) (a : Arrow C) :
    (factorizationDiagram data).obj a = ComposableArrows.mk₂ (data.i.app a) (data.p.app a) := rfl

section CellAttachment

open CategoryTheory.SmallObject

variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w, w} C]
  {I : Type t} {A B : I → C} (f : ∀ i, A i ⟶ B i)
  [∀ {X S : C} (p : X ⟶ S), HasColimitsOfShape (Discrete (FunctorObjIndex f p)) C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular]
  {J : Type w} [SmallCategory J] [IsCardinalFiltered J κ]

private noncomputable def cell {p : Arrow C} {i : I} (s : Arrow.mk (f i) ⟶ p) :
    B i ⟶ functorObj f p.hom :=
  Sigma.ι (functorObjTgtFamily f p.hom) ⟨i, s.left, s.right, s.w⟩ ≫ ρFunctorObj f p.hom

@[reassoc]
private theorem cell_naturality {p q : Arrow C} {i : I} (s : Arrow.mk (f i) ⟶ p)
    (m : p ⟶ q) : cell f s ≫ functorMap f m = cell f (s ≫ m) := by
  simp [cell, functorMap, ι_functorMapTgt_assoc f m i s.left s.right s.w _ rfl _ rfl]

@[reassoc]
private theorem cell_boundary {p : Arrow C} {i : I} (s : Arrow.mk (f i) ⟶ p) :
    f i ≫ cell f s = s.left ≫ ιFunctorObj f p.hom :=
  FunctorObjIndex.comm f p.hom ⟨i, s.left, s.right, s.w⟩

set_option backward.isDefEq.respectTransparency false in
private theorem preservesColimit_cellAttachment (hκ : ∀ i, IsCardinalPresentable (Arrow.mk (f i)) κ)
    (D : J ⥤ Arrow C) :
    PreservesColimit D (SmallObject.functor f) := by
  constructor
  intro c hc
  refine ⟨Comma.fstSndJointlyReflectColimit (L := 𝟭 C) (R := 𝟭 C) ?_ ?_⟩
  · let hleft := isColimitOfPreserves Arrow.leftFunc hc
    have homColimit (i : I) : IsColimit ((coyoneda.obj (op (Arrow.mk (f i)))).mapCocone c) := by
      let := hκ i
      let := preservesColimitsOfShape_of_isCardinalPresentable (Arrow.mk (f i)) κ J
      exact isColimitOfPreserves _ hc
    let F := D ⋙ SmallObject.functor f ⋙ Arrow.leftFunc
    change IsColimit ((SmallObject.functor f ⋙ Arrow.leftFunc).mapCocone c)
    let leftCocone (s : Cocone F) : Cocone (D ⋙ Arrow.leftFunc) :=
      ⟨s.pt, Functor.whiskerLeft D (Functor.whiskerRight (ε f) Arrow.leftFunc) ≫ s.ι⟩
    have left_fac (s : Cocone F) (j : J) :
        (c.ι.app j).left ≫ hleft.desc (leftCocone s) =
          ιFunctorObj f (D.obj j).hom ≫ s.ι.app j := hleft.fac (leftCocone s) j
    let cellCocone (s : Cocone F) (i : I) : Cocone (D ⋙ coyoneda.obj (op (Arrow.mk (f i)))) :=
      ⟨B i ⟶ s.pt, { app := fun j ↦ TypeCat.ofHom (fun t ↦ cell f (i := i) t ≫ s.ι.app j)
                     naturality := fun j j' e ↦ by
                       ext t
                       change cell f (t ≫ D.map e) ≫ s.ι.app j' = cell f t ≫ s.ι.app j
                       rw [← cell_naturality_assoc]
                       exact congrArg (cell f t ≫ ·) (s.w e) }⟩
    -- Each cell in the colimit arrow has the compatible image prescribed at the stages.
    let liftCell (s : Cocone F) (i : I) := (homColimit i).desc (cellCocone s i)
    have liftCell_fac (s : Cocone F) {i : I} {j : J} (t : Arrow.mk (f i) ⟶ D.obj j) :
        liftCell s i (t ≫ c.ι.app j) = cell f t ≫ s.ι.app j :=
      ConcreteCategory.congr_hom ((homColimit i).fac (cellCocone s i) j) t
    let lift (s : Cocone F) : functorObj f c.pt.hom ⟶ s.pt :=
      pushout.desc (hleft.desc (leftCocone s)) (Sigma.desc (fun x ↦
        liftCell s x.i (Arrow.homMk x.t x.b x.w))) (by
          ext x
          rcases x with ⟨i, t, b, w⟩
          let p : Arrow.mk (f i) ⟶ c.pt := Arrow.homMk t b w
          let := hκ i
          obtain ⟨j, q, hq⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hc p
          simp only [Sigma.ι_comp_desc_assoc, Sigma.ι_map_assoc, Sigma.ι_comp_desc]
          change p.left ≫ hleft.desc (leftCocone s) = f i ≫ liftCell s i p
          rw [← hq, liftCell_fac, cell_boundary_assoc]
          change (q.left ≫ (c.ι.app j).left) ≫ hleft.desc (leftCocone s) =
            q.left ≫ ιFunctorObj f (D.obj j).hom ≫ s.ι.app j
          rw [Category.assoc, left_fac])
    refine { desc := lift, fac := ?_, uniq := ?_ }
    · intro s j
      change functorMap f (c.ι.app j) ≫ lift s = s.ι.app j
      apply pushout.hom_ext
      · change ιFunctorObj f (D.obj j).hom ≫ functorMap f (c.ι.app j) ≫ lift s = _
        rw [ιFunctorObj_naturality_assoc]
        change (c.ι.app j).left ≫ pushout.inl _ _ ≫ pushout.desc _ _ _ = _
        rw [pushout.inl_desc, left_fac]
      · ext x
        rcases x with ⟨i, t, b, w⟩
        let q : Arrow.mk (f i) ⟶ D.obj j := Arrow.homMk t b w
        have eq : cell f q ≫ functorMap f (c.ι.app j) ≫ lift s = cell f q ≫ s.ι.app j := by
          rw [cell_naturality_assoc]
          change (Sigma.ι _ _ ≫ pushout.inr _ _) ≫ pushout.desc _ _ _ = _
          rw [Category.assoc, pushout.inr_desc, Sigma.ι_comp_desc]
          exact liftCell_fac s q
        simpa only [cell, q, Arrow.homMk_left, Arrow.homMk_right, Category.assoc] using! eq
    · intro s m hm
      have hstage (j : J) : functorMap f (c.ι.app j) ≫ m = s.ι.app j := hm j
      apply pushout.hom_ext
      · change ιFunctorObj f c.pt.hom ≫ m = pushout.inl _ _ ≫ pushout.desc _ _ _
        rw [pushout.inl_desc]
        apply hleft.hom_ext
        intro j
        change (c.ι.app j).left ≫ ιFunctorObj f c.pt.hom ≫ m = _
        rw [← ιFunctorObj_naturality_assoc, hstage]
        exact (left_fac s j).symm
      · ext x
        rcases x with ⟨i, t, b, w⟩
        let p : Arrow.mk (f i) ⟶ c.pt := Arrow.homMk t b w
        let := hκ i
        obtain ⟨j, q, hq⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hc p
        have eval : cell f p ≫ lift s = liftCell s i p := by
          change (Sigma.ι (functorObjTgtFamily f c.pt.hom) ⟨i, t, b, w⟩ ≫
            pushout.inr _ _) ≫ pushout.desc _ _ _ = _
          rw [Category.assoc, pushout.inr_desc, Sigma.ι_comp_desc]
        have eq : cell f p ≫ m = cell f p ≫ lift s := by
          rw [eval, ← hq, ← cell_naturality_assoc, hstage, liftCell_fac]
        simpa only [cell, p, Arrow.homMk_left, Arrow.homMk_right, Category.assoc] using! eq
  · change IsColimit (Arrow.rightFunc.mapCocone c)
    exact isColimitOfPreserves Arrow.rightFunc hc

end CellAttachment

section Iteration

open CategoryTheory.SmallObject

variable {C : Type u} [Category.{v} C] {J K : Type w} [SmallCategory J]

private theorem preservesColimit_colimit_functors [SmallCategory K] [HasColimitsOfShape K C]
    (D : J ⥤ C) (F : K ⥤ C ⥤ C) (h : ∀ k, PreservesColimit D (F.obj k)) :
    PreservesColimit D (colimit F) := by
  let : PreservesColimit D F.flip := preservesColimit_of_evaluation F.flip D h
  let : PreservesColimit D (F.flip ⋙ colim) := inferInstance
  exact preservesColimit_of_natIso D (colimitFlipIsoCompColim F.flip).symm

private theorem preservesColimit_iteration [LinearOrder K] [OrderBot K]
    [SuccOrder K] [WellFoundedLT K] [HasIterationOfShape K C] (D : J ⥤ C) {F : C ⥤ C}
    (ε : 𝟭 C ⟶ F) (hF : ∀ G : J ⥤ C, PreservesColimit G F) :
    PreservesColimit D ((SuccStruct.ofNatTrans ε).iteration K) := by
  let Φ := SuccStruct.ofNatTrans ε
  have h (k : K) : PreservesColimit D ((Φ.iterationFunctor K).obj k) := by
    induction k using SuccOrder.limitRecOn with
    | isMin k hk =>
      rw [show k = ⊥ from le_antisymm (hk bot_le) bot_le]
      let : PreservesColimit D Φ.X₀ := inferInstanceAs (PreservesColimit D (𝟭 C))
      exact preservesColimit_of_natIso D (Φ.iterationFunctorObjBotIso K).symm
    | succ k hk ih =>
      let := ih
      let := hF (D ⋙ (Φ.iterationFunctor K).obj k)
      have inst : PreservesColimit D (Φ.succ ((Φ.iterationFunctor K).obj k)) :=
        inferInstanceAs (PreservesColimit D (((Φ.iterationFunctor K).obj k) ⋙ F))
      exact preservesColimit_of_natIso D (Φ.iterationFunctorObjSuccIso k hk).symm
    | isSuccLimit k hk ih =>
      let := hasColimitsOfShape_of_isSuccLimit C k hk
      let G := (Set.principalSegIio k).monotone.functor ⋙ Φ.iterationFunctor K
      let c := (Set.principalSegIio k).cocone (Φ.iterationFunctor K)
      let hc := (Φ.iterationFunctor K).isColimitOfIsWellOrderContinuous k hk
      let := preservesColimit_colimit_functors D G (fun j ↦ ih j.1 j.2)
      exact preservesColimit_of_natIso D (colimit.isoColimitCocone ⟨c, hc⟩)
  exact preservesColimit_colimit_functors D _ h

end Iteration

section SmallObject

open CategoryTheory.SmallObject

variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w, w} C] [LocallySmall.{w} C]
  (G : MorphismProperty C) [IsSmall.{w} G] (κ : Cardinal.{w}) [Fact κ.IsRegular]

private noncomputable abbrev cardinalIterationOrderBot : OrderBot κ.ord.ToType :=
  letI := Cardinal.nonempty_ord_toType (Fact.out : κ.IsRegular).ne_zero
  WellFoundedLT.toOrderBot _

attribute [local instance] cardinalIterationOrderBot

private theorem isCardinalForSmallObjectArgument
    (hA : ∀ a : G.toSet, IsCardinalPresentable a.1.left κ) :
    G.IsCardinalForSmallObjectArgument κ where
  preservesColimit {A _ _ _} i hi _ hf := by
    let : IsCardinalPresentable A κ := hA ⟨Arrow.mk i, hi⟩
    let := preservesColimitsOfShape_of_isCardinalPresentable A κ κ.ord.ToType
    infer_instance

variable (hA : ∀ a : G.toSet, IsCardinalPresentable a.1.left κ)

/-- The functorial factorization in HTT Proposition A.1.2.5 (1), constructed at
a regular cardinal at which the sources of the generators are presentable. For a
small family of maps, take `G` to be its image under `MorphismProperty.ofHoms`. -/
public noncomputable def smallObjectFactorization :
    FunctorialFactorizationData (weakSaturation.{w} G) G.rlp := by
  let := isCardinalForSmallObjectArgument G κ hA
  let data := SmallObject.functorialFactorizationData G κ
  exact
    { Z := data.Z
      i := data.i
      p := data.p
      fac := data.fac
      hi a := by
        apply (transfiniteCompositions_le_iff.2 (pushouts_le_iff.2
          (coproducts_le_iff.2 (le_weakSaturation G)))) _
        exact transfiniteCompositionsOfShape_le_transfiniteCompositions _ _ _
          (transfiniteCompositionsOfShape_ιObj G κ a.hom)
      hp := data.hp }

/-- The functor `C^[1] ⥤ C^[2]` of HTT Proposition A.1.2.5 at a prescribed
regular cardinal, using `Arrow C` for `C^[1]`. -/
@[expose] public noncomputable def smallObjectFactorizationFunctor : Arrow C ⥤ ComposableArrows C 2 :=
  factorizationDiagram (smallObjectFactorization G κ hA)

/-- HTT Proposition A.1.2.5 (2): the functorial factorization at `κ` preserves
`κ`-filtered colimits when the targets of the generators are also
`κ`-presentable. -/
public theorem isCardinalAccessible_smallObjectFactorizationFunctor
    (hB : ∀ a : G.toSet, IsCardinalPresentable a.1.right κ) :
    (smallObjectFactorizationFunctor G κ hA).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    let := isCardinalForSmallObjectArgument G κ hA
    let := SmallObject.hasColimitsOfShape_discrete G κ
    have hArrow (a : G.toSet) : IsCardinalPresentable (Arrow.mk (G.homFamily a)) κ := by
      let := hA a
      let := hB a
      exact Comma.isCardinalPresentable_mk (F₁ := 𝟭 C) (F₂ := 𝟭 C) (G.homFamily a)
    have hIteration : PreservesColimitsOfShape J (iteration G κ) := by
      constructor
      intro D
      exact preservesColimit_iteration D (ε G.homFamily)
        (preservesColimit_cellAttachment G.homFamily hArrow)
    apply preservesColimitsOfShape_of_evaluation
    intro j
    fin_cases j
    · change PreservesColimitsOfShape J (Arrow.leftFunc : Arrow C ⥤ C)
      infer_instance
    · change PreservesColimitsOfShape J (iteration G κ ⋙ Arrow.leftFunc)
      infer_instance
    · change PreservesColimitsOfShape J (Arrow.rightFunc : Arrow C ⥤ C)
      infer_instance

end SmallObject

/-- HTT Proposition A.1.2.5. One functorial factorization has weakly saturated
left maps and right lifting maps, and its diagram functor preserves
`κ`-filtered colimits for every regular `κ` at which both endpoint families
are `κ`-presentable. -/
public theorem exists_smallObjectFactorization {C : Type u} [Category.{v} C]
    [IsLocallyPresentable.{w} C] (G : MorphismProperty C) [IsSmall.{w} G] :
    ∃ data : FunctorialFactorizationData (weakSaturation.{w} G) G.rlp,
      ∀ (κ : Cardinal.{w}) [Fact κ.IsRegular],
        (∀ a : G.toSet, IsCardinalPresentable a.1.left κ) →
        (∀ a : G.toSet, IsCardinalPresentable a.1.right κ) →
        (factorizationDiagram data).IsCardinalAccessible κ := by
  let endpoints : G.toSet ⊕ G.toSet → C :=
    Sum.elim (fun a ↦ a.1.left) (fun a ↦ a.1.right)
  let admissible : Set (Cardinal.{w}) := {κ | ∃ _ : Fact κ.IsRegular,
    (∀ a : G.toSet, IsCardinalPresentable a.1.left κ) ∧
    (∀ a : G.toSet, IsCardinalPresentable a.1.right κ)}
  have hNonempty : admissible.Nonempty := by
    obtain ⟨κ, hκ, h⟩ := (ObjectProperty.ofObj endpoints).le_isCardinalPresentable
    exact ⟨κ, hκ, (fun a ↦ h _ ⟨Sum.inl a⟩), (fun a ↦ h _ ⟨Sum.inr a⟩)⟩
  let κ₀ := WellFoundedLT.min admissible hNonempty
  obtain ⟨hRegular, hA, hB⟩ := wellFounded_lt.min_mem admissible hNonempty
  let data := smallObjectFactorization G κ₀ hA
  refine ⟨data, ?_⟩
  intro κ hκ hAκ hBκ
  have hle : κ₀ ≤ κ := WellFoundedLT.min_le (show κ ∈ admissible from ⟨hκ, hAκ, hBκ⟩)
  let : (factorizationDiagram data).IsCardinalAccessible κ₀ :=
    isCardinalAccessible_smallObjectFactorizationFunctor G κ₀ hA hB
  exact Functor.isCardinalAccessible_of_le (factorizationDiagram data) hle

/-- HTT Proposition A.1.2.5 (1) without the colimit preservation assertion,
in Mathlib's functorial factorization interface. -/
public theorem hasFunctorialFactorization_smallObject {C : Type u} [Category.{v} C]
    [IsLocallyPresentable.{w} C] (G : MorphismProperty C) [IsSmall.{w} G] :
    HasFunctorialFactorization (weakSaturation.{w} G) G.rlp := by
  obtain ⟨data, _⟩ := exists_smallObjectFactorization G
  exact ⟨⟨data⟩⟩

/-- A property invariant under arrow isomorphism has a small family of
representatives on morphisms between objects presentable at a fixed rank. -/
public theorem exists_boundedMorphismPropertyRepresentatives {C : Type u} [Category.{v} C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable C κ]
    (W : MorphismProperty C) [W.RespectsIso] :
    ∃ (K : MorphismProperty C) (_ : IsSmall.{w} K),
      ∀ ⦃F H : C⦄ (f : F ⟶ H),
        K.isoClosure f ↔ IsCardinalPresentable F κ ∧ IsCardinalPresentable H κ ∧ W f := by
  let P : ObjectProperty (Arrow C) :=
    isCardinalPresentable (Arrow C) κ ⊓ fun a ↦ W a.hom
  have : P.IsClosedUnderIsomorphisms := ⟨fun e h ↦ by
    have : IsCardinalPresentable _ κ := h.1
    exact ⟨isCardinalPresentable_of_iso e κ, (W.arrow_iso_iff e).mp h.2⟩⟩
  have : ObjectProperty.EssentiallySmall.{w} P :=
    ObjectProperty.EssentiallySmall.of_le (show P ≤ isCardinalPresentable _ κ from inf_le_left)
  obtain ⟨ι, arrows, h⟩ := ObjectProperty.EssentiallySmall.exists_eq_isoClosure_ofObj.{w} P
  let K := MorphismProperty.ofHoms (fun i : ι ↦ (arrows i).hom)
  refine ⟨K, inferInstance, fun F H f ↦ ?_⟩
  have hP : P (Arrow.mk f) ↔ IsCardinalPresentable F κ ∧ IsCardinalPresentable H κ ∧ W f := by
    constructor
    · rintro ⟨hpres, hf⟩
      have : IsCardinalPresentable (Arrow.mk f) κ := hpres
      exact ⟨inferInstanceAs (IsCardinalPresentable (Arrow.mk f).left κ),
        inferInstanceAs (IsCardinalPresentable (Arrow.mk f).right κ), hf⟩
    · rintro ⟨hF, hH, hf⟩
      exact ⟨Comma.isCardinalPresentable_mk (F₁ := 𝟭 _) (F₂ := 𝟭 _) f, hf⟩
  change K.isoClosure f ↔ IsCardinalPresentable F κ ∧ IsCardinalPresentable H κ ∧ W f
  rw [← hP, h, ObjectProperty.prop_isoClosure_iff]
  constructor
  · rintro ⟨_, _, g, hg, ⟨e⟩⟩
    obtain ⟨i, hi⟩ := (MorphismProperty.ofHoms_iff _ _).mp hg
    exact ⟨arrows i, ⟨i⟩, ⟨e.symm ≪≫ eqToIso hi⟩⟩
  · rintro ⟨_, ⟨i⟩, ⟨e⟩⟩
    exact ⟨_, _, (arrows i).hom, ⟨i⟩, ⟨e.symm⟩⟩

end HigherToposTheory
