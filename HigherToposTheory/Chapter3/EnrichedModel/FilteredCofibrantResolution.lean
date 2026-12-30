module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedGrothendieck
public import HigherToposTheory.Chapter3.EnrichedModel.FilteredHomotopyColimit
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedCocompleteness
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedObjectFirstPresentation
public import HigherToposTheory.Chapter1.SmallObjectPreservation
public import Mathlib.CategoryTheory.Presentable.Comma
public import Mathlib.CategoryTheory.Presentable.IsDiscrete

/-!
# The rank-respecting small object argument for filtered enriched categories

[HTT Lemma A.3.5.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=912), April 2017,
printed p. 894.

Let `C` be an `A`-filtered enriched category, with filtration `r : Ob(C) → A`. The source
proves Lemma A.3.5.9 with the small object argument, attaching a generating cell
`[1]_{S k} ⟶ [1]_{T k}` between objects `x` and `y` only when `r x ≤ r y`. This file carries
out that construction in the slice category `EnrichedCat_V / C`.

* `cells i F` is the set of rank-respecting generating cells over `C`: the maps
  `[1]_{S k} ⟶ [1]_{T k}` over a functor `[1]_{T k} ⟶ C` that picks out objects `x, y` with
  `r x ≤ r y`. A map over `C` lifts against them exactly when its Hom maps between objects
  in the right order lift against the generators `i k` of `V` (`cells_rlp_iff`).
* The discrete enriched category `C₀` on the objects of `C` is factored over `C` by the small
  object argument as `C₀ ⟶ C' ⟶ C`, with the first map in the weak saturation of the cells
  and the second lifting against them (`RankedFactorization`).
* Every object of `C'` comes from `C₀`, so `C' ⟶ C` is bijective on objects
  (`RankedFactorization.bijective`), and `C'` is filtered by the composite rank
  (`RankedFactorization.filtration`): a truncation of `C'` that replaces the Hom objects
  against the order by initial objects lifts against the cells, so the Hom objects of `C'`
  against the order are retracts of initial objects. Under `hI`, the Hom maps of `C' ⟶ C` are
  trivial fibrations (`RankedFactorization.fibration_map`,
  `RankedFactorization.weakEquivalence_map`).

These are conditions (1) and (2) of Lemma A.3.5.9. The colimits used by the small object
argument exist because `V` is locally presentable (it is combinatorial in the source) and the
tensor product preserves colimits in each variable, so `EnrichedCat_V` and its slices are
locally presentable.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w u

attribute [local instance] enrichedCategory

namespace FilteredResolution

open WalkingArrow (Obj)

section Basics

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]

/-- Equal enriched functors have equal Hom maps, up to the transport of the targets. -/
theorem map_congr {D E : EnrichedCat.{w,u,w} V} {G G' : D ⟶ E} (h : G = G') (x y : D) :
    G.map x y ≫ eqToHom (by rw [h]) = G'.map x y := by
  subst h
  exact Category.comp_id _

/-- Transporting a map into a Hom object commutes with a Hom map of a functor. -/
theorem transport_map {D E : EnrichedCat.{w,u,w} V} (G : D ⟶ E) {x x' y y' : D}
    (hx : x' = x) (hy : y' = y) {K : V} (m : K ⟶ (x' ⟶[V] y')) :
    (m ≫ eqToHom (by rw [hx, hy])) ≫ G.map x y = (m ≫ G.map x' y') ≫ eqToHom (by rw [hx, hy]) := by
  subst hx hy
  simp

/-- An object that is a retract of an initial object is initial. -/
def isInitialOfRetract {X Y : V} (hY : IsInitial Y) (r : X ⟶ Y) (s : Y ⟶ X)
    (h : r ≫ s = 𝟙 X) : IsInitial X :=
  IsInitial.ofUniqueHom (fun W ↦ r ≫ hY.to W) fun W f ↦ by
    rw [← Category.id_comp f, ← h, Category.assoc, hY.hom_ext (s ≫ f) (hY.to W)]

/-- The objects of the full enriched subcategory of `D` on the objects satisfying `P`. -/
def FullObj (D : EnrichedCat.{w,u,w} V) (P : D → Prop) : Type w := {d : D // P d}

instance (D : EnrichedCat.{w,u,w} V) (P : D → Prop) : EnrichedCategory V (FullObj D P) where
  Hom x y := x.1 ⟶[V] y.1
  id x := eId V x.1
  comp x y z := eComp V x.1 y.1 z.1
  id_comp x y := e_id_comp V x.1 y.1
  comp_id x y := e_comp_id V x.1 y.1
  assoc x y z t := e_assoc V x.1 y.1 z.1 t.1

/-- The full enriched subcategory of `D` on the objects satisfying `P`. -/
def full (D : EnrichedCat.{w,u,w} V) (P : D → Prop) : EnrichedCat.{w,u,w} V :=
  EnrichedCat.of V (FullObj D P)

/-- The inclusion of a full enriched subcategory. -/
def fullι (D : EnrichedCat.{w,u,w} V) (P : D → Prop) : full D P ⟶ D where
  obj x := x.1
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by
    change _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ _
    simp only [Category.comp_id, tensorHom_id, id_whiskerRight]
    exact (Category.id_comp _).symm

/-- The corestriction of a functor whose objects satisfy `P`. -/
def fullLift {E D : EnrichedCat.{w,u,w} V} (G : E ⟶ D) (P : D → Prop) (h : ∀ e, P (G.obj e)) :
    E ⟶ full D P where
  obj e := ⟨G.obj e, h e⟩
  map x y := G.map x y
  map_id x := G.map_id x
  map_comp x y z := G.map_comp x y z

theorem fullLift_fullι {E D : EnrichedCat.{w,u,w} V} (G : E ⟶ D) (P : D → Prop)
    (h : ∀ e, P (G.obj e)) : fullLift G P h ≫ fullι D P = G :=
  EnrichedFunctor.ext V (fun _ ↦ rfl) fun x y ↦ by
    change (G.map x y ≫ 𝟙 _) ≫ 𝟙 _ = G.map x y
    simp

end Basics

section WalkingArrowLifts

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]

/-- A lifting problem of `[1]_j` against `p` is solved by a lift of `j` against the single
Hom map of `p` between the two objects that the problem picks out. -/
theorem walkingArrow_hasLift {K L : V} (j : K ⟶ L) {B D : EnrichedCat.{w,u,w} V} (p : B ⟶ D)
    {a : walkingArrow.{w} K ⟶ B} {b : walkingArrow.{w} L ⟶ D}
    (sq : CommSq a (walkingArrowMap j) p b)
    (h : HasLiftingProperty j (p.map (a.obj Obj.source) (a.obj Obj.target))) : sq.HasLift := by
  have hx : b.obj Obj.source = p.obj (a.obj Obj.source) :=
    (congrArg (fun G : walkingArrow K ⟶ D ↦ G.obj Obj.source) sq.w).symm
  have hy : b.obj Obj.target = p.obj (a.obj Obj.target) :=
    (congrArg (fun G : walkingArrow K ⟶ D ↦ G.obj Obj.target) sq.w).symm
  have hw := map_congr sq.w Obj.source Obj.target
  change (a.map Obj.source Obj.target ≫ p.map _ _) ≫ _ = j ≫ b.map Obj.source Obj.target at hw
  let bot : L ⟶ (p.obj (a.obj Obj.source) ⟶[V] p.obj (a.obj Obj.target)) :=
    b.map Obj.source Obj.target ≫ eqToHom (by rw [hx, hy])
  have hs : CommSq (a.map Obj.source Obj.target) j (p.map _ _) bot := ⟨by
    have := congrArg (· ≫ eqToHom (show (b.obj Obj.source ⟶[V] b.obj Obj.target) =
      (p.obj (a.obj Obj.source) ⟶[V] p.obj (a.obj Obj.target)) by rw [hx, hy])) hw
    exact (GrothendieckCore.comp_eqToHom_eqToHom_self _ _ _).symm.trans
      (this.trans (Category.assoc _ _ _))⟩
  obtain ⟨m⟩ := (h.sq_hasLift hs).exists_lift
  refine CommSq.HasLift.mk' ⟨WalkingArrow.desc L (a.obj Obj.source) (a.obj Obj.target) m.l,
    ?_, ?_⟩
  · refine WalkingArrow.ext K rfl rfl ?_
    change (j ≫ m.l) ≫ 𝟙 _ = _
    rw [Category.comp_id, m.fac_left]
  · refine WalkingArrow.ext L hx.symm hy.symm ?_
    change (m.l ≫ p.map _ _) ≫ _ = _
    rw [m.fac_right]
    exact GrothendieckCore.comp_eqToHom_eqToHom_self _ _ _

/-- The lifting problem of `[1]_j` against `p` induced by one for a Hom map of `p`. -/
theorem walkingArrow_commSq {K L : V} (j : K ⟶ L) {B D : EnrichedCat.{w,u,w} V}
    (p : B ⟶ D) (x y : B) {top : K ⟶ (x ⟶[V] y)} {bot : L ⟶ (p.obj x ⟶[V] p.obj y)}
    (sq : CommSq top j (p.map x y) bot) :
    CommSq (WalkingArrow.desc.{w} K x y top : walkingArrow.{w} K ⟶ B) (walkingArrowMap j) p
      (WalkingArrow.desc.{w} L (p.obj x) (p.obj y) bot : walkingArrow.{w} L ⟶ D) :=
  ⟨WalkingArrow.ext K rfl rfl (by
    change (top ≫ p.map x y) ≫ 𝟙 _ = j ≫ bot
    rw [Category.comp_id, sq.w])⟩

/-- Conversely, a lift of `[1]_j` against `p` gives a lift of `j` against a Hom map of `p`. -/
theorem hasLift_of_walkingArrow {K L : V} (j : K ⟶ L) {B D : EnrichedCat.{w,u,w} V}
    (p : B ⟶ D) (x y : B) {top : K ⟶ (x ⟶[V] y)} {bot : L ⟶ (p.obj x ⟶[V] p.obj y)}
    (sq : CommSq top j (p.map x y) bot) (h : (walkingArrow_commSq j p x y sq).HasLift) :
    sq.HasLift := by
  obtain ⟨l⟩ := h.exists_lift
  have hx : l.l.obj Obj.source = x :=
    congrArg (fun G : walkingArrow K ⟶ B ↦ G.obj Obj.source) l.fac_left
  have hy : l.l.obj Obj.target = y :=
    congrArg (fun G : walkingArrow K ⟶ B ↦ G.obj Obj.target) l.fac_left
  have h₁ := map_congr l.fac_left Obj.source Obj.target
  have h₂ := map_congr l.fac_right Obj.source Obj.target
  change (j ≫ l.l.map Obj.source Obj.target) ≫ _ = top at h₁
  change (l.l.map Obj.source Obj.target ≫ p.map _ _) ≫ _ = bot at h₂
  refine CommSq.HasLift.mk' ⟨l.l.map Obj.source Obj.target ≫ eqToHom (by rw [hx, hy]),
    (Category.assoc _ _ _).symm.trans h₁, Eq.trans ?_ h₂⟩
  exact transport_map p hx hy _

end WalkingArrowLifts

section Discrete

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]

variable (V) in
/-- The discrete enriched category on a type: the coproduct of one point for each element. -/
def disc (O : Type w) : EnrichedCat.{w,u,w} V :=
  EnrichedCoproducts.obj (fun _ : O ↦ point.{w,w,u} V)

/-- The object of the discrete enriched category for an element. -/
def discMk {O : Type w} (o : O) : disc V O := (⟨o, PUnit.unit⟩ : EnrichedCoproducts.Obj _)

/-- The functor out of a discrete enriched category given by a map on objects. -/
def discDesc {O : Type w} {D : EnrichedCat.{w,u,w} V} (f : O → D) : disc V O ⟶ D :=
  EnrichedCoproducts.desc _ (fun o ↦ selectObject V (f o))

theorem discDesc_obj {O : Type w} {D : EnrichedCat.{w,u,w} V} (f : O → D) (o : O) :
    (discDesc f).obj (discMk o) = f o := rfl

theorem disc_surjective {O : Type w} (z : disc V O) : ∃ o, discMk o = z := by
  obtain ⟨o, ⟨⟩⟩ := z
  exact ⟨o, rfl⟩

theorem disc_hom_ext {O : Type w} {D : EnrichedCat.{w,u,w} V} {G G' : disc V O ⟶ D}
    (h : ∀ o, G.obj (discMk o) = G'.obj (discMk o)) : G = G' :=
  EnrichedCoproducts.hom_ext _ fun o ↦ point_ext' (h o)

end Discrete

section Cells

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  {I : Type w} {S T : I → V} (i : ∀ k, S k ⟶ T k)
  {A : Type w} [PartialOrder A] {C : EnrichedCat.{w,u,w} V} (F : EnrichedFiltration A C)

variable (T) in
/-- The index of a rank-respecting cell over `C`: a generator `k`, objects `x, y` of `C`
with `r x ≤ r y`, and a map `T k ⟶ C(x, y)`. -/
structure CellIndex where
  /-- The generator. -/
  k : I
  /-- The source object. -/
  x : C
  /-- The target object. -/
  y : C
  le : F.rank x ≤ F.rank y
  /-- The map `T k ⟶ C(x, y)`. -/
  v : T k ⟶ (x ⟶[V] y)

/-- The functor `[1]_{T k} ⟶ C` of a cell. -/
def cellArrow (c : CellIndex T F) : walkingArrow.{w} (T c.k) ⟶ C :=
  WalkingArrow.desc.{w} (T c.k) c.x c.y c.v

/-- The target `[1]_{T k} ⟶ C` of a cell. -/
abbrev cellTarget (c : CellIndex T F) : Over C := Over.mk (cellArrow F c)

/-- The source `[1]_{S k} ⟶ C` of a cell. -/
abbrev cellSource (c : CellIndex T F) : Over C :=
  Over.mk (walkingArrowMap.{w} (i c.k) ≫ cellArrow F c)

/-- The rank-respecting cell `[1]_{S k} ⟶ [1]_{T k}` over `C`. -/
def cell (c : CellIndex T F) : cellSource i F c ⟶ cellTarget F c :=
  Over.homMk (walkingArrowMap.{w} (i c.k))

/-- The rank-respecting generating cells over `C`. -/
def cells : MorphismProperty (Over C) := ofHoms (cell i F)

instance : IsSmall.{w} (cells i F) := by
  unfold cells
  infer_instance

/-- The rank of an object of an enriched category over `C`. -/
abbrev overRank (X : Over C) (x : X.left) : A := F.rank (X.hom.obj x)

/-- A map over `C` lifts against a rank-respecting cell if its Hom maps between objects in
the right order lift against the generators. -/
theorem cell_hasLiftingProperty {X Y : Over C} (q : X ⟶ Y)
    (h : ∀ x y : X.left, overRank F X x ≤ overRank F X y →
      ∀ k, HasLiftingProperty (i k) (q.left.map x y)) (c : CellIndex T F) :
    HasLiftingProperty (cell i F c) q := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  have sq' : CommSq a.left (walkingArrowMap (i c.k)) q.left b.left :=
    ⟨congrArg CommaMorphism.left sq.w⟩
  have ha := Over.w a
  have hrx : X.hom.obj (a.left.obj Obj.source) = c.x :=
    congrArg (fun G : walkingArrow (S c.k) ⟶ C ↦ G.obj Obj.source) ha
  have hry : X.hom.obj (a.left.obj Obj.target) = c.y :=
    congrArg (fun G : walkingArrow (S c.k) ⟶ C ↦ G.obj Obj.target) ha
  have hle : overRank F X (a.left.obj Obj.source) ≤ overRank F X (a.left.obj Obj.target) := by
    simp only [overRank, hrx, hry]
    exact c.le
  obtain ⟨l⟩ := (walkingArrow_hasLift (i c.k) q.left sq' (h _ _ hle c.k)).exists_lift
  refine CommSq.HasLift.mk' ⟨Over.homMk l.l ?_, ?_, ?_⟩
  · rw [← Over.w q, ← Category.assoc, l.fac_right, Over.w b]
  · ext1
    exact l.fac_left
  · ext1
    exact l.fac_right

/-- A map over `C` lifts against the rank-respecting cells if its Hom maps between objects in
the right order lift against the generators. -/
theorem cells_rlp_of {X Y : Over C} (q : X ⟶ Y)
    (h : ∀ x y : X.left, overRank F X x ≤ overRank F X y →
      ∀ k, HasLiftingProperty (i k) (q.left.map x y)) : (cells i F).rlp q := by
  rintro _ _ _ ⟨c⟩
  exact cell_hasLiftingProperty i F q h c

/-- A map to `C` lifting against the rank-respecting cells has Hom maps between objects in
the right order that lift against the generators. -/
theorem hasLiftingProperty_of_cells_rlp {X : Over C} (q : X ⟶ Over.mk (𝟙 C))
    (hq : (cells i F).rlp q) (x y : X.left) (hxy : F.rank (q.left.obj x) ≤ F.rank (q.left.obj y))
    (k : I) : HasLiftingProperty (i k) (q.left.map x y) := by
  have hX : q.left = X.hom := (Category.comp_id _).symm.trans (Over.w q)
  refine ⟨fun {top bot} sq ↦ hasLift_of_walkingArrow (i k) q.left x y sq ?_⟩
  let c : CellIndex T F := ⟨k, q.left.obj x, q.left.obj y, hxy, bot⟩
  have hl := hq (cell i F c) ⟨c⟩
  let a : cellSource i F c ⟶ X := Over.homMk (WalkingArrow.desc.{w} (S k) x y top) (by
    rw [← hX]
    refine WalkingArrow.ext _ rfl rfl ?_
    change (top ≫ q.left.map x y) ≫ 𝟙 _ = i k ≫ bot
    rw [Category.comp_id, sq.w])
  let b : cellTarget F c ⟶ Over.mk (𝟙 C) :=
    Over.homMk (WalkingArrow.desc.{w} (T k) (q.left.obj x) (q.left.obj y) bot)
      (Category.comp_id _)
  have sqo : CommSq a (cell i F c) q b := ⟨by
    ext1
    exact (walkingArrow_commSq (i k) q.left x y sq).w⟩
  obtain ⟨l⟩ := (hl.sq_hasLift sqo).exists_lift
  exact CommSq.HasLift.mk' ⟨l.l.left, congrArg CommaMorphism.left l.fac_left,
    congrArg CommaMorphism.left l.fac_right⟩

end Cells

section Slices

universe v' u'

/-- The slices of a locally presentable category are locally presentable. -/
theorem isLocallyPresentable_over' {D : Type u'} [Category.{v'} D] [IsLocallyPresentable.{w} D]
    (X : D) : IsLocallyPresentable.{w} (Over X) := by
  obtain ⟨κ, hκ, h⟩ := IsLocallyPresentable.exists_cardinal.{w} D
  have : IsCardinalAccessibleCategory (Over X) κ :=
    Comma.isCardinalAccessibleCategory (𝟭 D) (Functor.fromPUnit X) κ
  exact ⟨κ, hκ, {}⟩

end Slices

section Truncation

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  {A : Type w} [PartialOrder A] {C : EnrichedCat.{w,u,w} V} (F : EnrichedFiltration A C)
  (Z : Over C)

open GrothendieckCore

/-- The objects of the truncation of an enriched category `Z` over `C`, which depends on the
filtration `F` of `C`. -/
@[nolint unusedArguments]
def TruncObj (_ : EnrichedFiltration A C) (Z : Over C) : Type w := Z.left

variable {F Z} in
/-- An object of `Z` as an object of its truncation. -/
def truncMk (x : Z.left) : TruncObj F Z := x

variable {F Z} in
/-- An object of the truncation as an object of `Z`. -/
def tv (x : TruncObj F Z) : Z.left := x

open Classical in
/-- The Hom objects of the truncation: those of `Z` between objects in the right order, and
initial objects otherwise. -/
def truncHom (x y : TruncObj F Z) : V :=
  if overRank F Z (tv x) ≤ overRank F Z (tv y) then (tv x ⟶[V] tv y) else ⊥_ V

variable {F Z}

omit [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
theorem truncHom_of_le {x y : TruncObj F Z} (h : overRank F Z (tv x) ≤ overRank F Z (tv y)) :
    truncHom F Z x y = (tv x ⟶[V] tv y) := by
  simp only [truncHom, h, ite_true]

omit [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
/-- A Hom object of the truncation against the order is initial. -/
def truncHomIsInitial {x y : TruncObj F Z} (h : ¬ overRank F Z (tv x) ≤ overRank F Z (tv y)) :
    IsInitial (truncHom F Z x y) :=
  initialIsInitial.ofIso (eqToIso (by simp [truncHom, h]))

variable (F Z) in
open Classical in
/-- Composition in the truncation. -/
def truncComp (x y z : TruncObj F Z) : truncHom F Z x y ⊗ truncHom F Z y z ⟶ truncHom F Z x z :=
  if hxy : overRank F Z (tv x) ≤ overRank F Z (tv y) then
    if hyz : overRank F Z (tv y) ≤ overRank F Z (tv z) then
      (eqToHom (truncHom_of_le hxy) ⊗ₘ eqToHom (truncHom_of_le hyz)) ≫
        eComp V (tv x) (tv y) (tv z) ≫
          eqToHom (truncHom_of_le (hxy.trans hyz)).symm
    else ((truncHomIsInitial hyz).isInitialObj (tensorLeft _) _).to _
  else ((truncHomIsInitial hxy).isInitialObj (tensorRight _) _).to _

variable (F Z) in
/-- The identities of the truncation. -/
def truncId (x : TruncObj F Z) : 𝟙_ V ⟶ truncHom F Z x x :=
  eId V (tv x) ≫ eqToHom (truncHom_of_le le_rfl).symm

theorem truncComp_of_le {x y z : TruncObj F Z} (hxy : overRank F Z (tv x) ≤ overRank F Z (tv y))
    (hyz : overRank F Z (tv y) ≤ overRank F Z (tv z)) :
    truncComp F Z x y z = (eqToHom (truncHom_of_le hxy) ⊗ₘ eqToHom (truncHom_of_le hyz)) ≫
      eComp V (tv x) (tv y) (tv z) ≫
        eqToHom (truncHom_of_le (hxy.trans hyz)).symm := by
  simp only [truncComp, hxy, hyz, dite_true]

instance truncEnrichedCategory : EnrichedCategory V (TruncObj F Z) where
  Hom := truncHom F Z
  id := truncId F Z
  comp := truncComp F Z
  id_comp x y := by
    by_cases h : overRank F Z (tv x) ≤ overRank F Z (tv y)
    · rw [truncComp_of_le le_rfl h]
      exact conj_id_comp _ _ _ _ (e_id_comp V _ _)
    · exact (truncHomIsInitial h).hom_ext _ _
  comp_id x y := by
    by_cases h : overRank F Z (tv x) ≤ overRank F Z (tv y)
    · rw [truncComp_of_le h le_rfl]
      exact conj_comp_id _ _ _ _ (e_comp_id V _ _)
    · exact (truncHomIsInitial h).hom_ext _ _
  assoc x y z t := by
    by_cases hxy : overRank F Z (tv x) ≤ overRank F Z (tv y)
    · by_cases hyz : overRank F Z (tv y) ≤ overRank F Z (tv z)
      · by_cases hzt : overRank F Z (tv z) ≤ overRank F Z (tv t)
        · rw [truncComp_of_le hxy hyz, truncComp_of_le (hxy.trans hyz) hzt,
            truncComp_of_le hyz hzt, truncComp_of_le hxy (hyz.trans hzt)]
          exact conj_assoc (truncHom_of_le hxy) (truncHom_of_le hyz) (truncHom_of_le hzt)
            (truncHom_of_le (hxy.trans hyz)) (truncHom_of_le (hyz.trans hzt))
            (truncHom_of_le ((hxy.trans hyz).trans hzt)) _ _ _ _ (e_assoc V _ _ _ _)
        · exact (((truncHomIsInitial hzt).isInitialObj (tensorLeft _) _).isInitialObj
            (tensorLeft _) _).hom_ext _ _
      · exact (((truncHomIsInitial hyz).isInitialObj (tensorRight _) _).isInitialObj
          (tensorLeft _) _).hom_ext _ _
    · exact ((truncHomIsInitial hxy).isInitialObj (tensorRight _) _).hom_ext _ _

variable (F Z) in
/-- The truncation of an enriched category `Z` over `C`: the Hom objects against the order
are replaced by initial objects. -/
def trunc : EnrichedCat.{w,u,w} V := EnrichedCat.of V (TruncObj F Z)

variable (F Z) in
open Classical in
/-- The Hom maps of the projection from the truncation. -/
def truncProjMap (x y : TruncObj F Z) : truncHom F Z x y ⟶ (tv x ⟶[V] tv y) :=
  if h : overRank F Z (tv x) ≤ overRank F Z (tv y) then eqToHom (truncHom_of_le h)
  else (truncHomIsInitial h).to _

omit [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
theorem truncProjMap_of_le {x y : TruncObj F Z} (h : overRank F Z (tv x) ≤ overRank F Z (tv y)) :
    truncProjMap F Z x y = eqToHom (truncHom_of_le h) := by
  simp only [truncProjMap, h, dite_true]

omit [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
theorem truncId_truncProjMap (x : TruncObj F Z) :
    truncId F Z x ≫ truncProjMap F Z x x = eId V (tv x) := by
  rw [truncProjMap_of_le le_rfl, truncId, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]

theorem truncComp_truncProjMap (x y z : TruncObj F Z) :
    truncComp F Z x y z ≫ truncProjMap F Z x z =
      (truncProjMap F Z x y ⊗ₘ truncProjMap F Z y z) ≫ eComp V (tv x) (tv y) (tv z) := by
  by_cases hxy : overRank F Z (tv x) ≤ overRank F Z (tv y)
  · by_cases hyz : overRank F Z (tv y) ≤ overRank F Z (tv z)
    · rw [truncComp_of_le hxy hyz, truncProjMap_of_le hxy, truncProjMap_of_le hyz,
        truncProjMap_of_le (hxy.trans hyz)]
      simp
    · exact ((truncHomIsInitial hyz).isInitialObj (tensorLeft _) _).hom_ext _ _
  · exact ((truncHomIsInitial hxy).isInitialObj (tensorRight _) _).hom_ext _ _

variable (F Z) in
/-- The projection from the truncation. -/
def truncProj : trunc F Z ⟶ Z.left where
  obj x := tv x
  map := truncProjMap F Z
  map_id x := truncId_truncProjMap x
  map_comp x y z := truncComp_truncProjMap x y z

variable (F Z) in
/-- The truncation as an enriched category over `C`. -/
abbrev truncOver : Over C := Over.mk (truncProj F Z ≫ Z.hom)

variable (F Z) in
/-- The projection from the truncation, over `C`. -/
def truncOverProj : truncOver F Z ⟶ Z := Over.homMk (truncProj F Z)

variable {I : Type w} {S T : I → V} (i : ∀ k, S k ⟶ T k)

variable (F Z) in
/-- The projection from the truncation lifts against the rank-respecting cells: its Hom maps
between objects in the right order are identities. -/
theorem truncOverProj_rlp : (cells i F).rlp (truncOverProj F Z) := by
  refine cells_rlp_of i F _ fun x y h k ↦ ?_
  change HasLiftingProperty (i k) (truncProjMap F Z x y)
  rw [truncProjMap_of_le (Z := Z) (x := x) (y := y) h]
  infer_instance

end Truncation

section Factorization

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  {I : Type w} {S T : I → V} (i : ∀ k, S k ⟶ T k)
  {A : Type w} [PartialOrder A] {C : EnrichedCat.{w,u,w} V} (F : EnrichedFiltration A C)

variable (C) in
/-- The discrete enriched category on the objects of `C`, over `C`. -/
abbrev discOver : Over C := Over.mk (discDesc (fun c : C ↦ c))

variable (C) in
/-- The map from the discrete enriched category on the objects of `C` to `C`, over `C`. -/
def discOverTo : discOver C ⟶ Over.mk (𝟙 C) := Over.homMk (discDesc (fun c : C ↦ c))
  (Category.comp_id _)

/-- The output of the rank-respecting small object argument: a factorization
`C₀ ⟶ C' ⟶ C` of the discrete enriched category on the objects of `C`, whose first map is
in the weak saturation of the rank-respecting cells and whose second map lifts against them. -/
structure RankedFactorization where
  /-- The enriched category `C'` over `C`. -/
  Z : Over C
  /-- The map `C₀ ⟶ C'`. -/
  j : discOver C ⟶ Z
  /-- The map `C' ⟶ C`. -/
  q : Z ⟶ Over.mk (𝟙 C)
  fac : j ≫ q = discOverTo C
  hj : weakSaturation.{w} (cells i F) j
  hq : (cells i F).rlp q

omit [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
/-- The slices of `EnrichedCat_V` are locally presentable when `V` is locally presentable and
its tensor product preserves colimits in each variable. -/
theorem isLocallyPresentable_over [IsLocallyPresentable.{w} V] [HasColimitsOfSize.{w,w} V]
    [∀ Z : V, PreservesColimitsOfSize.{w,w} (tensorLeft Z)]
    [∀ Z : V, PreservesColimitsOfSize.{w,w} (tensorRight Z)] (X : EnrichedCat.{w,u,w} V) :
    IsLocallyPresentable.{w} (Over X) :=
  have := EnrichedCocompleteness.locallyPresentable (V := V)
  isLocallyPresentable_over' X

/-- The rank-respecting small object argument: a `RankedFactorization` exists. -/
theorem RankedFactorization.nonempty [IsLocallyPresentable.{w} V] [HasColimitsOfSize.{w,w} V]
    [∀ Z : V, PreservesColimitsOfSize.{w,w} (tensorLeft Z)]
    [∀ Z : V, PreservesColimitsOfSize.{w,w} (tensorRight Z)] :
    Nonempty (RankedFactorization i F) := by
  have := isLocallyPresentable_over (V := V) C
  have := hasFunctorialFactorization_smallObject (cells i F)
  obtain ⟨d⟩ := HasFactorization.nonempty_mapFactorizationData
    (W₁ := weakSaturation.{w} (cells i F)) (W₂ := (cells i F).rlp) (discOverTo C)
  exact ⟨⟨d.Z, d.i, d.p, d.fac, d.hi, d.hp⟩⟩

namespace RankedFactorization

variable {i F} (R : RankedFactorization i F)

theorem hasLiftingProperty_j {X Y : Over C} (p : X ⟶ Y) (hp : (cells i F).rlp p) :
    HasLiftingProperty R.j p :=
  weakSaturation_le (le_llp_rlp (cells i F)) _ R.hj _ hp

theorem q_left : R.q.left = R.Z.hom := (Category.comp_id _).symm.trans (Over.w R.q)

theorem hom_obj_j (c : C) : R.Z.hom.obj (R.j.left.obj (discMk c)) = c :=
  congrArg (fun G : disc V C ⟶ C ↦ G.obj (discMk c)) (Over.w R.j)

/-- Every object of `C'` comes from an object of `C`. -/
theorem exists_j_obj (z : R.Z.left) : ∃ c : C, R.j.left.obj (discMk c) = z := by
  let P : R.Z.left → Prop := fun z ↦ ∃ c : C, R.j.left.obj (discMk c) = z
  have hP (e : disc V C) : P (R.j.left.obj e) := by
    obtain ⟨c, rfl⟩ := disc_surjective e
    exact ⟨c, rfl⟩
  let ImO : Over C := Over.mk (fullι R.Z.left P ≫ R.Z.hom)
  let incl : ImO ⟶ R.Z := Over.homMk (fullι R.Z.left P)
  have hincl : (cells i F).rlp incl := by
    refine cells_rlp_of i F _ fun x y _ k ↦ ?_
    change HasLiftingProperty (i k) (𝟙 _)
    infer_instance
  let top : discOver C ⟶ ImO := Over.homMk (fullLift R.j.left P hP) (by
    change fullLift R.j.left P hP ≫ fullι R.Z.left P ≫ R.Z.hom = _
    rw [← Category.assoc, fullLift_fullι, Over.w R.j])
  have sq : CommSq top R.j incl (𝟙 R.Z) := ⟨by
    ext1
    exact (fullLift_fullι R.j.left P hP).trans (Category.comp_id _).symm⟩
  have := R.hasLiftingProperty_j incl hincl
  have hl := congrArg (fun G : R.Z ⟶ R.Z ↦ G.left.obj z) sq.fac_right
  obtain ⟨c, hc⟩ := (sq.lift.left.obj z).2
  exact ⟨c, hc.trans hl⟩

/-- The functor `C' ⟶ C` is bijective on objects. -/
theorem bijective : Function.Bijective R.Z.hom.obj := by
  refine ⟨fun x y hxy ↦ ?_, fun c ↦ ⟨_, R.hom_obj_j c⟩⟩
  obtain ⟨c, rfl⟩ := R.exists_j_obj x
  obtain ⟨d, rfl⟩ := R.exists_j_obj y
  rw [R.hom_obj_j, R.hom_obj_j] at hxy
  rw [hxy]

/-- A section of the projection from the truncation of `C'`. -/
theorem exists_truncSection : ∃ s : R.Z ⟶ truncOver F R.Z, s ≫ truncOverProj F R.Z = 𝟙 R.Z := by
  let d : disc V C ⟶ trunc F R.Z :=
    discDesc (fun c : C ↦ (truncMk (F := F) (R.j.left.obj (discMk c)) : TruncObj F R.Z))
  let top : discOver C ⟶ truncOver F R.Z := Over.homMk d (by
    refine disc_hom_ext fun c ↦ ?_
    exact R.hom_obj_j c)
  have sq : CommSq top R.j (truncOverProj F R.Z) (𝟙 R.Z) := ⟨by
    ext1
    exact disc_hom_ext fun c ↦ rfl⟩
  have := R.hasLiftingProperty_j _ (truncOverProj_rlp F R.Z i)
  exact ⟨sq.lift, sq.fac_right⟩

/-- The Hom objects of `C'` against the order are initial. -/
def isInitialHom {x y : R.Z.left} (h : ¬ overRank F R.Z x ≤ overRank F R.Z y) :
    IsInitial (x ⟶[V] y) := by
  let s := R.exists_truncSection.choose
  have hs : s.left ≫ truncProj F R.Z = 𝟙 R.Z.left :=
    congrArg CommaMorphism.left R.exists_truncSection.choose_spec
  have hsx (z : R.Z.left) : tv (F := F) (Z := R.Z) (s.left.obj z) = z :=
    congrArg (fun G : R.Z.left ⟶ R.Z.left ↦ G.obj z) hs
  have h' : ¬ overRank F R.Z (tv (F := F) (Z := R.Z) (s.left.obj x)) ≤
      overRank F R.Z (tv (F := F) (Z := R.Z) (s.left.obj y)) := by
    rwa [hsx, hsx]
  refine isInitialOfRetract (truncHomIsInitial h') (s.left.map x y)
    (truncProjMap F R.Z _ _ ≫ eqToHom (by rw [hsx, hsx])) ?_
  exact (Category.assoc _ _ _).symm.trans (map_congr hs x y)

/-- The filtration of `C'` by the rank of its image in `C`. -/
def filtration : EnrichedFiltration A R.Z.left where
  rank x := F.rank (R.Z.hom.obj x)
  isInitial_hom _ _ h := ⟨R.isInitialHom h⟩

variable [ModelCategory V] (hI : weakSaturation.{w} (ofHoms i) = cofibrations V)
include hI

theorem trivialFibration_map (x y : R.Z.left) : trivialFibrations V (R.Z.hom.map x y) := by
  by_cases h : overRank F R.Z x ≤ overRank F R.Z y
  · have hl := hasLiftingProperty_of_cells_rlp i F R.q R.hq
    rw [R.q_left] at hl
    have hr : (ofHoms i).rlp (R.Z.hom.map x y) := by
      rintro _ _ _ ⟨k⟩
      exact hl x y h k
    rw [← cofibrations_rlp, ← hI]
    exact (le_antisymm (antitone_rlp (le_weakSaturation _))
      ((le_llp_iff_le_rlp _ _).1 (weakSaturation_le (le_llp_rlp _))) :
        (weakSaturation.{w} (ofHoms i)).rlp = (ofHoms i).rlp) ▸ hr
  · have hx := R.isInitialHom h
    have hy := F.isInitial_hom _ _ h
    obtain ⟨hy⟩ := hy
    have : IsIso (R.Z.hom.map x y) :=
      ⟨⟨hy.to _, hx.hom_ext _ _, hy.hom_ext _ _⟩⟩
    exact ⟨(fibration_iff _).1 inferInstance, (weakEquivalence_iff _).1 inferInstance⟩

/-- Condition (1) of HTT Lemma A.3.5.9: the Hom maps of `C' ⟶ C` are fibrations. -/
theorem fibration_map (x y : R.Z.left) : Fibration (R.Z.hom.map x y) :=
  (fibration_iff _).2 (R.trivialFibration_map hI x y).1

/-- Condition (1) of HTT Lemma A.3.5.9: the Hom maps of `C' ⟶ C` are weak equivalences. -/
theorem weakEquivalence_map (x y : R.Z.left) : WeakEquivalence (R.Z.hom.map x y) :=
  (weakEquivalence_iff _).2 (R.trivialFibration_map hI x y).2

end RankedFactorization

end Factorization

section Cofibrancy

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]

omit [MonoidalCategory V] in
/-- The preimage of a weakly saturated class under a functor preserving colimits is weakly
saturated. -/
theorem isWeaklySaturated_inverseImage_of_preserves {D : Type*} [Category D] (G : D ⥤ V)
    [PreservesColimitsOfSize.{0, 0} G] [PreservesColimitsOfSize.{w, w} G]
    (W : MorphismProperty V) [IsWeaklySaturated.{w} W] :
    IsWeaklySaturated.{w} (W.inverseImage G) :=
  { of_isPushout := fun sq hf ↦ W.of_isPushout (sq.map G) hf
    isStableUnderTransfiniteCompositionOfShape := fun J _ _ _ _ ↦ by
      have : PreservesWellOrderContinuousOfShape J G := ⟨fun _ _ ↦ inferInstance⟩
      rw [isStableUnderTransfiniteCompositionOfShape_iff]
      intro _ _ f hf
      exact W.transfiniteCompositionsOfShape_le J _
        (transfiniteCompositionsOfShape_map_of_preserves J G f hf)
    of_retract := fun h hg ↦ W.of_retract (h.map G) hg
    isStableUnderCoproductsOfShape := fun J ↦ by
      constructor
      intro X₁ X₂ c₁ c₂ h₁ h₂ f hf φ hφ
      exact IsStableUnderColimitsOfShape.condition (W := W) (X₁ ⋙ G) (X₂ ⋙ G)
        (G.mapCocone c₁) (G.mapCocone c₂) (isColimitOfPreserves G h₁)
        (isColimitOfPreserves G h₂) (Functor.whiskerRight f G) (fun j ↦ hf j) (G.map φ)
        (fun j ↦ by
          simp only [Functor.mapCocone_ι_app, Functor.whiskerRight_app, ← G.map_comp, hφ]) }

variable [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [ModelCategory (EnrichedCat.{w,u,w} V)]
  {I : Type w} {S T : I → V} (i : ∀ k, S k ⟶ T k)
  (hC : cofibrations (EnrichedCat.{w,u,w} V) =
    weakSaturation.{w} (ofHoms (enrichedGenerator.{w,w,u} S T i)))

include hC

/-- Under the generating cofibrations of HTT Proposition A.3.2.4, the trivial fibrations of
enriched categories are the functors surjective on objects whose Hom maps lift against the
generators of `V`. -/
theorem trivialFibrations_iff {X Y : EnrichedCat.{w,u,w} V} (p : X ⟶ Y) :
    trivialFibrations _ p ↔ Function.Surjective p.obj ∧ ∀ x y, (ofHoms i).rlp (p.map x y) := by
  rw [← cofibrations_rlp, hC, rlp_weakSaturation]
  exact ObjectFirst.mixedGenerators_rlp i p

/-- A discrete enriched category is cofibrant. -/
theorem isCofibrant_disc (O : Type w) : IsCofibrant (disc V O) := by
  rw [isCofibrant_iff, cofibration_iff, ← trivialFibrations_llp]
  intro X Y p hp
  obtain ⟨hs, -⟩ := (trivialFibrations_iff i hC p).1 hp
  choose s hs' using hs
  refine ⟨fun {a b} _ ↦ CommSq.HasLift.mk'
    ⟨discDesc (fun o ↦ s (b.obj (discMk o))), initialIsInitial.hom_ext _ _,
      disc_hom_ext fun o ↦ hs' _⟩⟩

variable {A : Type w} [PartialOrder A] {C : EnrichedCat.{w,u,w} V} {F : EnrichedFiltration A C}

/-- The map `C₀ ⟶ C'` of the rank-respecting factorization is a cofibration: the forgetful
functor from the slice preserves colimits and takes the cells to generating cofibrations. -/
theorem RankedFactorization.cofibration_j [IsLocallyPresentable.{w} V]
    [HasColimitsOfSize.{w,w} V] [∀ Z : V, PreservesColimitsOfSize.{w,w} (tensorLeft Z)]
    [∀ Z : V, PreservesColimitsOfSize.{w,w} (tensorRight Z)] (R : RankedFactorization i F) :
    cofibrations _ R.j.left := by
  have := EnrichedCocompleteness.locallyPresentable (V := V)
  have : HasColimitsOfSize.{w, w} (EnrichedCat.{w,u,w} V) := inferInstance
  have : HasColimitsOfSize.{0, 0} (EnrichedCat.{w,u,w} V) := hasColimitsOfSizeShrink.{0, 0} _
  have : PreservesColimitsOfSize.{0, 0} (Over.forget C) := inferInstance
  have : PreservesColimitsOfSize.{w, w} (Over.forget C) := inferInstance
  have := isWeaklySaturated_inverseImage_of_preserves (Over.forget C)
    (weakSaturation.{w} (ofHoms (enrichedGenerator.{w,w,u} S T i)))
  have hle : cells i F ≤ (weakSaturation.{w} (ofHoms (enrichedGenerator.{w,w,u} S T i))).inverseImage
      (Over.forget C) := by
    rintro _ _ _ ⟨c⟩
    exact le_weakSaturation _ _ (ofHoms.mk (f := enrichedGenerator.{w,w,u} S T i) (some c.k))
  rw [hC]
  exact weakSaturation_le hle _ R.hj

/-- The enriched category `C'` of the rank-respecting factorization is cofibrant. -/
theorem RankedFactorization.isCofibrant [IsLocallyPresentable.{w} V]
    [HasColimitsOfSize.{w,w} V] [∀ Z : V, PreservesColimitsOfSize.{w,w} (tensorLeft Z)]
    [∀ Z : V, PreservesColimitsOfSize.{w,w} (tensorRight Z)] (R : RankedFactorization i F) :
    IsCofibrant R.Z.left := by
  have h₀ := isCofibrant_disc i hC C
  rw [isCofibrant_iff, cofibration_iff] at h₀ ⊢
  have : initial.to R.Z.left = initial.to (disc V C) ≫ R.j.left := initialIsInitial.hom_ext _ _
  rw [this]
  exact comp_mem _ _ _ h₀ (R.cofibration_j i hC)

end Cofibrancy

section Existence

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [ModelCategory V] [ModelCategory (EnrichedCat.{w,u,w} V)]

variable (V) in
/-- Every `A`-filtration of a cofibrant enriched category has a projectively cofibrant diagram
of stages. With the factorization of this file it gives HTT Lemma A.3.5.9 for arbitrary
filtered enriched categories (`cofibrantResolutionsExist_of_stageCofibrancy`). -/
def StageCofibrancy (A : Type w) [PartialOrder A] : Prop :=
  ∀ ⦃D : EnrichedCat.{w,u,w} V⦄ (FD : EnrichedFiltration A D), IsCofibrant D →
    IsProjectivelyCofibrant FD.stageFunctor

variable [IsLocallyPresentable.{w} V] [HasColimitsOfSize.{w,w} V]
  [∀ Z : V, PreservesColimitsOfSize.{w,w} (tensorLeft Z)]
  [∀ Z : V, PreservesColimitsOfSize.{w,w} (tensorRight Z)]
  {I : Type w} {S T : I → V} (i : ∀ k, S k ⟶ T k)
  (hI : weakSaturation.{w} (ofHoms i) = cofibrations V)
  (hC : cofibrations (EnrichedCat.{w,u,w} V) =
    weakSaturation.{w} (ofHoms (enrichedGenerator.{w,w,u} S T i)))
  {A : Type w} [PartialOrder A]

/-- HTT Lemma A.3.5.9 from `StageCofibrancy`: the rank-respecting factorization
`C₀ ⟶ C' ⟶ C` gives a cofibrant resolution. -/
def RankedFactorization.cofibrantResolution {C : EnrichedCat.{w,u,w} V}
    {F : EnrichedFiltration A C} (R : RankedFactorization i F) (hG : StageCofibrancy V A) :
    F.CofibrantResolution where
  src := R.Z.left
  hom := R.Z.hom
  bijective_obj := R.bijective
  fibration_map := R.fibration_map hI
  weakEquivalence_map := R.weakEquivalence_map hI
  filtration := R.filtration
  rank_eq _ := rfl
  cofibrant := hG R.filtration (R.isCofibrant i hC)

include hI hC in
/-- HTT Lemma A.3.5.9, reduced to `StageCofibrancy`. -/
theorem cofibrantResolutionsExist_of_stageCofibrancy (hG : StageCofibrancy V A) :
    EnrichedFiltration.CofibrantResolutionsExist V A := fun _ F ↦
  (RankedFactorization.nonempty i F).map fun R ↦ R.cofibrantResolution i hI hC hG

end Existence

end FilteredResolution

end

end HigherToposTheory.EnrichedModel
