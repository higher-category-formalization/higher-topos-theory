module

public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter2.InfinityColimits
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import all HigherToposTheory.Chapter1.SimplicialJoin
import all HigherToposTheory.Chapter4.StrictFilteredRightCones
import LeanFormalizations.Quasicategories.JoinExtensions
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import Mathlib.CategoryTheory.IsoCat
import Mathlib.CategoryTheory.SmallObject.WellOrderInductionData

/-!
# Continuous diagrams on well-orders

An ordinal diagram is built on the nerve of the ordering. At a limit, its
strictly earlier restrictions glue degreewise, since a simplex has a last
vertex. The extension across the limit is the given colimit cocone.
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u w

namespace HigherToposTheory.ContinuousOrdinalDiagrams

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {J : Type u} [LinearOrder J]

private def closedInclusion {i j : J} (h : i ≤ j) : Set.Iic i ⥤ Set.Iic j :=
  (show Set.Iic i →o Set.Iic j from
    ⟨fun x ↦ ⟨x, x.2.trans h⟩, fun _ _ hxy ↦ hxy⟩).monotone.functor

private def intoOpen {i j : J} (h : i < j) : Set.Iic i ⥤ Set.Iio j :=
  (show Set.Iic i →o Set.Iio j from
    ⟨fun x ↦ ⟨x, x.2.trans_lt h⟩, fun _ _ hxy ↦ hxy⟩).monotone.functor

private def intoClosed (j : J) : Set.Iio j ⥤ Set.Iic j :=
  (show Set.Iio j →o Set.Iic j from
    ⟨fun x ↦ ⟨x, x.2.le⟩, fun _ _ hxy ↦ hxy⟩).monotone.functor

private abbrev prefixes (C : SSet.{u}) : Jᵒᵖ ⥤ Type u where
  obj j := nerve (Set.Iic j.unop) ⟶ C
  map f := ↾fun q ↦ nerveMap (closedInclusion (leOfHom f.unop)) ≫ q
  map_id j := by
    apply ConcreteCategory.hom_ext
    intro q
    change nerveMap (closedInclusion (le_refl j.unop)) ≫ q = q
    rw [show closedInclusion (le_refl j.unop) = 𝟭 _ from rfl]
    exact Category.id_comp q
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro q
    change nerveMap (closedInclusion (leOfHom (f ≫ g).unop)) ≫ q =
      nerveMap (closedInclusion (leOfHom g.unop)) ≫
        nerveMap (closedInclusion (leOfHom f.unop)) ≫ q
    rw [← Category.assoc]
    rfl

private def cutSimplex {j : J} {n : ℕ}
    (s : Fin (n + 1) ⥤ Set.Iio j) (i : J) (hi : ∀ k, (s.obj k).val ≤ i) :
    Fin (n + 1) ⥤ Set.Iic i :=
  (show Fin (n + 1) →o Set.Iic i from
    ⟨fun k ↦ ⟨(s.obj k).val, hi k⟩,
      fun _ _ hkl ↦ leOfHom (s.map (homOfLE hkl))⟩).monotone.functor

private lemma simplex_le_last {j : J} {n : ℕ} (s : Fin (n + 1) ⥤ Set.Iio j) (k : Fin (n + 1)) :
    (s.obj k).val ≤ (s.obj (Fin.last n)).val :=
  leOfHom (s.map (homOfLE (Fin.le_last k)))

private def openPrefix {C : SSet.{u}} (j : J)
    (a : ((Set.Iio j).mono_coe.functor.op ⋙ prefixes C).sections) :
    nerve (Set.Iio j) ⟶ C where
  app d := ↾fun s ↦
    let i := s.obj (Fin.last d.unop.len)
    (a.val (op i)).app d (cutSimplex s i (simplex_le_last s))
  naturality := by
    intro d e f
    ext s
    let s' : Fin (e.unop.len + 1) ⥤ Set.Iio j := (nerve (Set.Iio j)).map f s
    let i := s.obj (Fin.last d.unop.len)
    let i' := s'.obj (Fin.last e.unop.len)
    let qi : nerve (Set.Iic i.val) ⟶ C := a.val (op i)
    let qi' : nerve (Set.Iic i'.val) ⟶ C := a.val (op i')
    have hle : i' ≤ i := simplex_le_last s _
    have ha : nerveMap (closedInclusion (J := J) hle) ≫ qi = qi' :=
      a.property (homOfLE hle).op
    change qi'.app e (cutSimplex s' i' (simplex_le_last s')) =
      C.map f (qi.app d (cutSimplex s i (simplex_le_last s)))
    rw [← ha]
    exact NatTrans.naturality_apply qi f (cutSimplex s i (simplex_le_last s))

private lemma openPrefix_restrict {C : SSet.{u}} (j : J)
    (a : ((Set.Iio j).mono_coe.functor.op ⋙ prefixes C).sections) (i : J) (hi : i < j) :
    nerveMap (intoOpen hi) ≫ openPrefix j a = a.val (op ⟨i, hi⟩) := by
  ext d s
  let t := ((nerveMap (intoOpen hi)).app d s)
  let l := t.obj (Fin.last d.unop.len)
  have hle : l ≤ (⟨i, hi⟩ : Set.Iio j) := (s.obj (Fin.last d.unop.len)).2
  have ha := a.property (homOfLE hle).op
  change nerveMap (closedInclusion (J := J) hle) ≫ a.val (op ⟨i, hi⟩) = a.val (op l) at ha
  change (a.val (op l)).app d (cutSimplex t l (simplex_le_last t)) = _
  rw [← ha]
  rfl

private def appendBlocks {A B D : Type u} [Preorder A] [Preorder B] [Preorder D]
    (a : A ↪o D) (b : B ↪o D) (h : ∀ x y, a x < b y) : Join A B ⥤ D :=
  Join.mkFunctor a.monotone.functor b.monotone.functor
    { app := fun xy ↦ homOfLE (h xy.1 xy.2).le
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }

private def appendIso {A B D : Type u} [Preorder A] [Preorder B] [Preorder D]
    (a : A ↪o D) (b : B ↪o D) (h : ∀ x y, a x < b y)
    (cover : ∀ z, z ∈ Set.range a ∨ z ∈ Set.range b) :
    nerve (Join A B) ≅ nerve D := by
  let F := appendBlocks a b h
  let : F.Faithful := {
    map_injective := by
      rintro (x | x) (y | y) f g _
      · exact Subsingleton.elim (α := ULift (x ⟶ y)) f g
      · exact Subsingleton.elim _ _
      · exact (Join.false_of_right_to_left f).elim
      · exact Subsingleton.elim (α := ULift (x ⟶ y)) f g }
  let : F.Full := {
    map_surjective := by
      rintro (x | x) (y | y) f
      · exact ⟨(Join.inclLeft A B).map (homOfLE (a.le_iff_le.mp (leOfHom f))),
          Subsingleton.elim _ _⟩
      · exact ⟨Join.edge x y, Subsingleton.elim _ _⟩
      · exact ((h y x).not_ge (leOfHom f)).elim
      · exact ⟨(Join.inclRight A B).map (homOfLE (b.le_iff_le.mp (leOfHom f))),
          Subsingleton.elim _ _⟩ }
  let : F.IsIso := {
    bijective_obj := by
      constructor
      · rintro (x | x) (y | y) e
        · exact congrArg Join.left (a.injective e)
        · exact ((h x y).ne e).elim
        · exact ((h y x).ne e.symm).elim
        · exact congrArg Join.right (b.injective e)
      · intro z
        rcases cover z with ⟨x, rfl⟩ | ⟨y, rfl⟩
        · exact ⟨Join.left x, rfl⟩
        · exact ⟨Join.right y, rfl⟩ }
  let e := F.asIsomorphism
  exact
    { hom := nerveMap F
      inv := nerveMap e.inverse
      hom_inv_id := congrArg nerveMap e.unit_eq.symm
      inv_hom_id := congrArg nerveMap e.counit_eq }

private def openEmbedding (j : J) : Set.Iio j ↪o Set.Iic j where
  toFun x := ⟨x, x.2.le⟩
  inj' _ _ h := Subtype.ext (congrArg (fun z : Set.Iic j ↦ z.val) h)
  map_rel_iff' := Iff.rfl

private def lastEmbedding (j : J) : ULift.{u} (Fin 1) ↪o Set.Iic j where
  toFun _ := ⟨j, le_rfl⟩
  inj' _ _ _ := Subsingleton.elim _ _
  map_rel_iff' := by
    intro x y
    have h : x = y := Subsingleton.elim _ _
    subst y
    exact iff_of_true le_rfl le_rfl

private def closedChart (j : J) : nerve (OrdinaryRightCone (Set.Iio j)) ≅ nerve (Set.Iic j) :=
  appendIso (openEmbedding j) (lastEmbedding j) (fun x _ ↦ x.2)
    (fun z ↦ z.2.lt_or_eq.elim (fun h ↦ Or.inl ⟨⟨z, h⟩, rfl⟩)
      (fun h ↦ Or.inr ⟨ULift.up 0, Subtype.ext h.symm⟩))

/-- The nerve of a closed initial segment is the right cone on its strict
initial segment. -/
def prefixCone (j : J) :
    simplicialRightCone (nerve (Set.Iio j)) ≅ nerve (Set.Iic j) :=
  (OrdinaryRightCone.nerveIso _).symm ≪≫ closedChart j

private lemma prefixCone_base (j : J) :
    simplicialRightConeDiagram.app (nerve (Set.Iio j)) ≫ (prefixCone j).hom =
      nerveMap (intoClosed j) := by
  change simplicialRightConeDiagram.app _ ≫ ((OrdinaryRightCone.nerveIso _).inv ≫ _) = _
  rw [← Category.assoc, OrdinaryRightCone.nerveIso_inv_base]
  rfl

/-- Restrict a diagram to the closed initial segment ending at an earlier stage. -/
def restrict {C : SSet.{u}} {i j : J} (h : i ≤ j) (q : nerve (Set.Iic j) ⟶ C) :
    nerve (Set.Iic i) ⟶ C :=
  nerveMap (closedInclusion h) ≫ q

theorem restrict_refl {C : SSet.{u}} {j : J} (d : nerve (Set.Iic j) ⟶ C) :
    restrict le_rfl d = d := by
  change 𝟙 _ ≫ d = d
  exact Category.id_comp d

private theorem exists_limit_extension {C : SSet.{u}} (j : J)
    (hColim : ∀ d : nerve (Set.Iio j) ⟶ C, ∃ c, IsInfinityColimit d c)
    (a : ((Set.Iio j).mono_coe.functor.op ⋙ prefixes C).sections) :
    ∃ q : nerve (Set.Iic j) ⟶ C, IsColimitDiagram ((prefixCone j).hom ≫ q) ∧
      ∀ (i : J) (hi : i < j), restrict hi.le q = a.val (op ⟨i, hi⟩) := by
  let d := openPrefix j a
  obtain ⟨c, hc⟩ := hColim d
  let q := (simplicialUndercategoryVertexEquiv d c).val
  have hq : simplicialRightConeDiagram.app (nerve (Set.Iio j)) ≫ q = d :=
    (simplicialUndercategoryVertexEquiv d c).property
  refine ⟨(prefixCone j).inv ≫ q, ?_, ?_⟩
  · rw [Iso.hom_inv_id_assoc]
    exact (isInfinityColimit_iff_isColimitDiagram d c).1 hc
  · intro i hi
    have hInc : nerveMap (closedInclusion hi.le) =
        nerveMap (intoOpen hi) ≫ nerveMap (intoClosed j) := rfl
    rw [restrict, hInc, Category.assoc, ← prefixCone_base,
      Category.assoc, Iso.hom_inv_id_assoc, hq, openPrefix_restrict]

/-- Build a coherent diagram from the initial point, a successor extension
rule, and the actual colimits indexed by the strict limit segments.
The successor rule can depend on the diagram on the entire previous segment. -/
theorem exists_continuous [OrderBot J] [OrderTop J] [SuccOrder J] [WellFoundedLT J]
    {C : SSet.{u}} (initial : nerve (Set.Iic (⊥ : J)) ⟶ C)
    (P : ∀ j : J, (nerve (Set.Iic j) ⟶ C) → (nerve (Set.Iic (Order.succ j)) ⟶ C) → Prop)
    (hStep : ∀ (j : J), ¬ IsMax j → ∀ q : nerve (Set.Iic j) ⟶ C,
      ∃ next, restrict (Order.le_succ j) next = q ∧ P j q next)
    (hColim : ∀ (j : J), Order.IsSuccLimit j →
      ∀ d : nerve (Set.Iio j) ⟶ C, ∃ c, IsInfinityColimit d c) :
    ∃ diagram : nerve (Set.Iic (⊤ : J)) ⟶ C,
      restrict bot_le diagram = initial ∧
      (∀ (j : J) (hj : j < ⊤),
        P j (restrict hj.le diagram) (restrict (Order.succ_le_of_lt hj) diagram)) ∧
      ∀ (j : J), Order.IsSuccLimit j →
        IsColimitDiagram ((prefixCone j).hom ≫ restrict le_top diagram) := by
  classical
  let succ j (hj : ¬ IsMax j) q := Classical.choose (hStep j hj q)
  let lim j (hj : Order.IsSuccLimit j) a :=
    Classical.choose (exists_limit_extension j (hColim j hj) a)
  let data : (prefixes (J := J) C).WellOrderInductionData :=
    { succ := succ
      map_succ := fun j hj q ↦ (Classical.choose_spec (hStep j hj q)).1
      lift := lim
      map_lift := fun j hj a i hi ↦
        (Classical.choose_spec (exists_limit_extension j (hColim j hj) a)).2 i hi }
  let e : data.Extension initial ⊤ := default
  refine ⟨e.val, e.map_zero, ?_, ?_⟩
  · intro j hj
    have h : restrict (Order.succ_le_of_lt hj) e.val =
        succ j (not_isMax_iff.2 ⟨_, hj⟩) (restrict hj.le e.val) :=
      e.map_succ j hj
    rw [h]
    exact (Classical.choose_spec (hStep j (not_isMax_iff.2 ⟨_, hj⟩) _)).2
  · intro j hj
    have h := e.map_limit j hj le_top
    change restrict (j := (⊤ : J)) le_top e.val = lim j hj _ at h
    rw [h]
    exact (Classical.choose_spec (exists_limit_extension j (hColim j hj) _)).1

section Successor

variable [SuccOrder J]

private def beforePair (j : J) : Set.Iio j ↪o Set.Iic (Order.succ j) where
  toFun x := ⟨x, x.2.le.trans (Order.le_succ j)⟩
  inj' _ _ h := Subtype.ext (congrArg (fun z : Set.Iic (Order.succ j) ↦ z.val) h)
  map_rel_iff' := Iff.rfl

private def pair (j : J) (hj : ¬ IsMax j) : ULift.{u} (Fin 2) ↪o Set.Iic (Order.succ j) :=
  OrderEmbedding.ofStrictMono
    (fun k ↦ if k.down = 0 then ⟨j, Order.le_succ j⟩ else ⟨Order.succ j, le_rfl⟩) (by
      rintro ⟨k⟩ ⟨l⟩ h
      change k < l at h
      fin_cases k <;> fin_cases l
      · exact (lt_irrefl _ h).elim
      · exact Order.lt_succ_of_not_isMax hj
      · exact (by decide : ¬ (1 : Fin 2) < 0) h |>.elim
      · exact (lt_irrefl _ h).elim)

private theorem pair_sep (j : J) (hj : ¬ IsMax j) (x : Set.Iio j) (k : ULift.{u} (Fin 2)) :
    beforePair j x < pair j hj k := by
  rcases k with ⟨k⟩
  fin_cases k
  · exact x.2
  · exact x.2.trans_le (Order.le_succ j)

private theorem pair_cover (j : J) (hj : ¬ IsMax j) (z : Set.Iic (Order.succ j)) :
    z ∈ Set.range (beforePair j) ∨ z ∈ Set.range (pair j hj) := by
  rcases z.2.lt_or_eq with h | h
  · rcases ((Order.lt_succ_iff_of_not_isMax hj).1 h).lt_or_eq with h' | h'
    · exact Or.inl ⟨⟨z, h'⟩, rfl⟩
    · exact Or.inr ⟨ULift.up 0, Subtype.ext h'.symm⟩
  · exact Or.inr ⟨ULift.up 1, Subtype.ext h.symm⟩

private def pairChart (j : J) (hj : ¬ IsMax j) :
    nerve (Join (Set.Iio j) (ULift.{u} (Fin 2))) ≅ nerve (Set.Iic (Order.succ j)) :=
  appendIso (beforePair j) (pair j hj) (pair_sep j hj) (pair_cover j hj)

private def successorChart (j : J) (hj : ¬ IsMax j) :
    LeanFormalizations.Quasicategories.simplicialJoin (nerve (Set.Iio j)) (Δ[1] : SSet.{u}) ≅
      nerve (Set.Iic (Order.succ j)) :=
  (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso
    ((Iso.refl _).prod (stdSimplex.isoNerve 1))) ≪≫
    (nerveJoinIso _ _).symm ≪≫ pairChart j hj

private def head : ULift.{u} (Fin 1) ⥤ ULift.{u} (Fin 2) :=
  (Functor.const _).obj (ULift.up 0)

private lemma isoNerve_head :
    stdSimplex.δ.{u} (1 : Fin 2) ≫ (stdSimplex.isoNerve 1).hom =
      (stdSimplex.isoNerve 0).hom ≫ nerveMap head := by
  apply SSet.yonedaEquiv.injective
  apply ComposableArrows.ext₀
  rfl

private lemma successorChart_restrict (j : J) (hj : ¬ IsMax j) :
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 (nerve (Set.Iio j)) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ (successorChart j hj).hom =
      (prefixCone j).hom ≫ nerveMap (closedInclusion (Order.le_succ j)) := by
  let I := Set.Iio j
  let B := LeanFormalizations.Quasicategories.simplicialJoinBifunctor
  let e₀ := nerveJoinIso I (ULift.{u} (Fin 1))
  let e₁ := nerveJoinIso I (ULift.{u} (Fin 2))
  have hNat : B.map (𝟙 (nerve I) ×ₘ nerveMap head) ≫ e₁.inv =
      e₀.inv ≫ nerveMap (Join.mapPair (𝟭 I) head) := by
    apply (cancel_mono e₁.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
    rw [show nerveMap (Join.mapPair (𝟭 I) head) ≫ e₁.hom =
      e₀.hom ≫ B.map (𝟙 (nerve I) ×ₘ nerveMap head) from nerveJoinIso_naturality _ _]
    exact (Iso.inv_hom_id_assoc _ _).symm
  have hFun : Join.mapPair (𝟭 I) head ⋙ appendBlocks (beforePair j) (pair j hj) (pair_sep j hj) =
      appendBlocks (openEmbedding j) (lastEmbedding j) (fun x _ ↦ x.2) ⋙
        closedInclusion (Order.le_succ j) := by
    refine CategoryTheory.Functor.ext (fun x ↦ ?_)
    cases x <;> rfl
  simp only [successorChart, prefixCone, OrdinaryRightCone.nerveIso, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Category.assoc]
  change B.map (𝟙 (nerve I) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
      (B.map (𝟙 (nerve I) ×ₘ (stdSimplex.isoNerve 1).hom) ≫ e₁.inv ≫ (pairChart j hj).hom) =
    B.map (𝟙 (nerve I) ×ₘ (stdSimplex.isoNerve 0).hom) ≫ e₀.inv ≫ (closedChart j).hom ≫ _
  rw [← Category.assoc, ← B.map_comp, CategoryTheory.prod_comp, Category.id_comp, isoNerve_head]
  rw [show (𝟙 (nerve I) ×ₘ ((stdSimplex.isoNerve 0).hom ≫ nerveMap head)) =
    (𝟙 (nerve I) ×ₘ (stdSimplex.isoNerve 0).hom) ≫ (𝟙 (nerve I) ×ₘ nerveMap head) by
      rw [CategoryTheory.prod_comp, Category.id_comp], B.map_comp]
  simp only [Category.assoc]
  rw [← Category.assoc (B.map (𝟙 (nerve I) ×ₘ nerveMap head)), hNat]
  simp only [Category.assoc]
  exact congrArg (fun g ↦ B.map (𝟙 (nerve I) ×ₘ (stdSimplex.isoNerve 0).hom) ≫ e₀.inv ≫ g)
    (congrArg nerveMap hFun)

/-- The interval from a stage to its successor, in the closed successor segment. -/
def successorEdge (j : J) (hj : ¬ IsMax j) : (Δ[1] : SSet.{u}) ⟶ nerve (Set.Iic (Order.succ j)) :=
  LeanFormalizations.Quasicategories.simplicialJoinInr (nerve (Set.Iio j)) Δ[1] ≫
    (successorChart j hj).hom

/-- The last vertex of the closed segment. -/
@[expose] def stagePoint (j : J) : (Δ[0] : SSet.{u}) ⟶ nerve (Set.Iic j) :=
  simplicialRightConePoint.app (nerve (Set.Iio j)) ≫ (prefixCone j).hom

/-- Extend a closed ordinal segment by a prescribed original edge, using the
left fibration of cocones under the strict segment. -/
theorem exists_extend_successor {C : SSet.{u}} [C.Quasicategory]
    (j : J) (hj : ¬ IsMax j) (q : nerve (Set.Iic j) ⟶ C)
    (e : (Δ[1] : SSet.{u}) ⟶ C) (he : stdSimplex.δ (1 : Fin 2) ≫ e = stagePoint j ≫ q) :
    ∃ next : nerve (Set.Iic (Order.succ j)) ⟶ C,
      restrict (Order.le_succ j) next = q ∧ successorEdge j hj ≫ next = e := by
  let K := nerve (Set.Iio j)
  let cone := (prefixCone j).hom ≫ q
  let d : K ⟶ C := simplicialRightConeDiagram.app K ≫ cone
  let p := HigherToposTheory.simplicialUndercategoryProjection d
  let point := (simplicialUndercategoryHomEquiv d Δ[0]).symm ⟨cone, rfl⟩
  have hpoint : point ≫ p = stdSimplex.δ (1 : Fin 2) ≫ e := by
    rw [HigherToposTheory.simplicialUndercategoryProjection_homEquiv, he]
    change simplicialRightConePoint.app K ≫
      (simplicialUndercategoryHomEquiv d Δ[0] point).val = _
    rw [show simplicialUndercategoryHomEquiv d Δ[0] point = ⟨cone, rfl⟩ from
      Equiv.apply_symm_apply _ _]
    exact (Category.assoc _ _ _).symm
  let s : CommSq point (stdSimplex.δ (1 : Fin 2)) p e := ⟨hpoint⟩
  let : HasLiftingProperty (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) p :=
    leftAnodyneExtensions_initialEndpoint p ((isLeftFibration_iff_leftFibrations p).1
      (HigherToposTheory.isLeftFibration_simplicialUndercategoryProjection d))
  let Q := (simplicialUndercategoryHomEquiv d Δ[1] s.lift).val
  have hQ : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ Q = cone := by
    refine (simplicialUndercategoryHomEquiv_naturality d _ s.lift).symm.trans ?_
    rw [s.fac_left]
    exact congrArg Subtype.val (Equiv.apply_symm_apply (simplicialUndercategoryHomEquiv d Δ[0]) _)
  refine ⟨(successorChart j hj).inv ≫ Q, ?_, ?_⟩
  · apply (cancel_epi (prefixCone j).hom).1
    rw [restrict, ← Category.assoc, ← successorChart_restrict j hj]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact hQ
  · rw [successorEdge, Category.assoc, Iso.hom_inv_id_assoc]
    exact (HigherToposTheory.simplicialUndercategoryProjection_homEquiv d s.lift).symm.trans
      s.fac_right

end Successor

theorem stagePoint_eq_const (j : J) :
    stagePoint j = SSet.const (nerveEquiv.symm (⟨j, le_rfl⟩ : Set.Iic j)) := by
  change simplicialRightConePoint.app _ ≫ ((OrdinaryRightCone.nerveIso _).inv ≫ _) = _
  rw [← Category.assoc, OrdinaryRightCone.nerveIso_inv_apex, SSet.const_comp]
  exact congrArg SSet.const
    (nerveMap_app_mk₀ (appendBlocks (openEmbedding j) (lastEmbedding j) (fun x _ ↦ x.2)) _)

/-- The original interval between two stages, in the segment ending at the
second stage. -/
def segmentEdge {i j : J} (h : i ≤ j) : (Δ[1] : SSet.{u}) ⟶ nerve (Set.Iic j) :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁
    (homOfLE (show (⟨i, h⟩ : Set.Iic j) ≤ ⟨j, le_rfl⟩ from h)))

/-- The cone leg at an earlier vertex is the original interval to the
last vertex of the closed segment. -/
theorem prefixCone_leg (j : J) (i : Set.Iio j) :
    ((HigherToposTheory.simplicialJoinStdIso 0 0).inv ≫
      simplicialRightConeFunctor.map (SSet.const (nerveEquiv.symm i))) ≫
        (prefixCone j).hom = segmentEdge i.2.le := by
  let K := nerve (Set.Iio j)
  let v : (Δ[0] : SSet.{u}) ⟶ K := SSet.const (nerveEquiv.symm i)
  let e := ((HigherToposTheory.simplicialJoinStdIso 0 0).inv ≫
    simplicialRightConeFunctor.map v) ≫ (prefixCone j).hom
  have hs : stdSimplex.δ (1 : Fin 2) ≫ e =
      SSet.const (nerveEquiv.symm (⟨i, i.2.le⟩ : Set.Iic j)) := by
    have h := (simplicialRightConeDiagram.naturality v).symm
    change simplicialRightConeDiagram.app Δ[0] ≫ simplicialRightConeFunctor.map v =
      v ≫ simplicialRightConeDiagram.app K at h
    have hf : stdSimplex.δ (1 : Fin 2) ≫ (HigherToposTheory.simplicialJoinStdIso.{u} 0 0).inv =
        simplicialRightConeDiagram.app Δ[0] := by
      rw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl]
      change (_ ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv = _
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
    have he := congrArg (fun m ↦ m ≫ simplicialRightConeFunctor.map v ≫ (prefixCone j).hom) hf
    simp only [e, Category.assoc]
    rw [show _ ≫ _ ≫ _ ≫ _ = _ from by simpa only [Category.assoc] using he,
      ← Category.assoc (simplicialRightConeDiagram.app Δ[0]), h,
      Category.assoc, prefixCone_base, SSet.const_comp]
    rfl
  have ht : stdSimplex.δ (0 : Fin 2) ≫ e =
      SSet.const (nerveEquiv.symm (⟨j, le_rfl⟩ : Set.Iic j)) := by
    have h := (simplicialRightConePoint.naturality v).symm
    change simplicialRightConePoint.app Δ[0] ≫ simplicialRightConeFunctor.map v =
      𝟙 _ ≫ simplicialRightConePoint.app K at h
    have hf : stdSimplex.δ (0 : Fin 2) ≫ (HigherToposTheory.simplicialJoinStdIso.{u} 0 0).inv =
        simplicialRightConePoint.app Δ[0] := by
      rw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr]
      change (_ ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv = _
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
    have he := congrArg (fun m ↦ m ≫ simplicialRightConeFunctor.map v ≫ (prefixCone j).hom) hf
    simp only [e, Category.assoc]
    rw [show _ ≫ _ ≫ _ ≫ _ = _ from by simpa only [Category.assoc] using he,
      ← Category.assoc (simplicialRightConePoint.app Δ[0]), h, Category.id_comp]
    exact stagePoint_eq_const j
  change e = _
  apply SSet.yonedaEquiv.injective
  rw [segmentEdge, Equiv.apply_symm_apply]
  have hs' := congrArg SSet.yonedaEquiv hs
  have ht' := congrArg SSet.yonedaEquiv ht
  rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] at hs' ht'
  refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  fin_cases k
  · exact CategoryTheory.Functor.congr_obj hs' 0
  · exact CategoryTheory.Functor.congr_obj ht' 0

/-- The edge from the first stage to the final vertex of a closed segment. -/
@[expose] def stagePath [OrderBot J] (j : J) : (Δ[1] : SSet.{u}) ⟶ nerve (Set.Iic j) :=
  segmentEdge (bot_le : (⊥ : J) ≤ j)

theorem successorEdge_eq_segmentEdge [SuccOrder J] (j : J) (hj : ¬ IsMax j) :
    successorEdge j hj = segmentEdge (Order.le_succ j) := by
  let I := Set.Iio j
  let U := ULift.{u} (Fin 2)
  let B := LeanFormalizations.Quasicategories.simplicialJoinBifunctor
  change LeanFormalizations.Quasicategories.simplicialJoinInr (nerve I) Δ[1] ≫
      (B.map (𝟙 (nerve I) ×ₘ (stdSimplex.isoNerve 1).hom) ≫
        (nerveJoinIso I U).inv ≫ (pairChart j hj).hom) = _
  rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
    Category.assoc, ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _),
    nerveJoinIso_inr]
  apply SSet.yonedaEquiv.injective
  rw [segmentEdge, Equiv.apply_symm_apply]
  exact CategoryTheory.Functor.ext (fun i ↦ by fin_cases i <;> rfl)
    (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- The two adjacent intervals in an ordinal diagram compose to its actual
interval across both stages. -/
theorem exists_segment_triangle {C : SSet.{u}} {i j k : J} (hij : i ≤ j) (hjk : j ≤ k)
    (d : nerve (Set.Iic k) ⟶ C) :
    ∃ t : (Δ[2] : SSet.{u}) ⟶ C,
      stdSimplex.δ (2 : Fin 3) ≫ t = segmentEdge hij ≫ restrict hjk d ∧
      stdSimplex.δ (0 : Fin 3) ≫ t = segmentEdge hjk ≫ d ∧
      stdSimplex.δ (1 : Fin 3) ≫ t = segmentEdge (hij.trans hjk) ≫ d := by
  let s : (nerve (Set.Iic k)) _⦋2⦌ :=
    ComposableArrows.mk₂ (homOfLE (show (⟨i, hij.trans hjk⟩ : Set.Iic k) ≤ ⟨j, hjk⟩ from hij))
      (homOfLE (show (⟨j, hjk⟩ : Set.Iic k) ≤ ⟨k, le_rfl⟩ from hjk))
  let t := SSet.yonedaEquiv.symm s
  refine ⟨t ≫ d, ?_, ?_, ?_⟩
  · simp only [restrict, ← Category.assoc]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, yonedaEquiv_comp]
    rw [segmentEdge, Equiv.apply_symm_apply]
    exact CategoryTheory.Functor.ext (fun i ↦ by fin_cases i <;> rfl)
  · rw [← Category.assoc]
    congr 1
  · rw [← Category.assoc]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, segmentEdge, Equiv.apply_symm_apply]
    exact CategoryTheory.Functor.ext (fun i ↦ by fin_cases i <;> rfl)

theorem segmentEdge_source {C : SSet.{u}} {i j : J} (hij : i ≤ j) (q : nerve (Set.Iic j) ⟶ C) :
    stdSimplex.δ (1 : Fin 2) ≫ (segmentEdge hij ≫ q) =
      stagePoint i ≫ restrict hij q := by
  have h : stdSimplex.δ (1 : Fin 2) ≫ segmentEdge hij =
      stagePoint i ≫ nerveMap (closedInclusion hij) := by
    rw [stagePoint_eq_const, SSet.const_comp]
    apply SSet.yonedaEquiv.injective
    rw [segmentEdge, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
      SSet.yonedaEquiv_const]
    apply ComposableArrows.ext₀
    rfl
  simpa only [restrict, Category.assoc] using congrArg (· ≫ q) h

theorem stagePath_source {C : SSet.{u}} [OrderBot J] (j : J) (q : nerve (Set.Iic j) ⟶ C) :
    stdSimplex.δ (1 : Fin 2) ≫ (stagePath j ≫ q) =
      stagePoint (⊥ : J) ≫ restrict bot_le q :=
  segmentEdge_source bot_le q

theorem stagePath_target [OrderBot J] (j : J) :
    stdSimplex.δ (0 : Fin 2) ≫ stagePath j = stagePoint j := by
  rw [stagePoint_eq_const]
  apply SSet.yonedaEquiv.injective
  rw [stagePath, segmentEdge, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
    SSet.yonedaEquiv_const]
  apply ComposableArrows.ext₀
  rfl

theorem restrict_restrict {C : SSet.{u}} {i j k : J} (hij : i ≤ j) (hjk : j ≤ k)
    (d : nerve (Set.Iic k) ⟶ C) :
    restrict hij (restrict hjk d) = restrict (hij.trans hjk) d := by
  rw [restrict, restrict, restrict, ← Category.assoc]
  rfl

/-- Smallness of the ordinal shapes is controlled by the index type, independently
of the universe in which its nerve is used. -/
theorem small_nerve (A : Type u) [Preorder A] [Small.{w} A] :
    FunctorToTypes.Small.{w} (nerve A) := by
  intro d
  refine small_of_injective (f := fun s : (nerve A).obj d ↦ s.obj) ?_
  intro a b h
  exact CategoryTheory.Functor.ext (congrFun h)

end

end HigherToposTheory.ContinuousOrdinalDiagrams
