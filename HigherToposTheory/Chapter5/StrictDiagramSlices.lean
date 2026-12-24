module

public import HigherToposTheory.Chapter5.CovariantDiagramHomotopy

/-!
# Slices of cofibrant diagrams of two variables

Let `X` be a simplicial functor on the product of an ordinary category `C` with a simplicial
category `P`. If `X` is projectively cofibrant, then so is the diagram `X(-, p)` on `C`.
The proof uses the right adjoint of evaluation at `p`.
-/

@[expose] public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory Limits MonoidalCategory Opposite
open HigherToposTheory.SimplicialPresheafDiagram
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd)
open HigherToposTheory.NativeCoherentOpposite (O opHom)

universe v u

namespace HigherToposTheory.StrictDiagram

noncomputable section

attribute [local instance 3000] kanEnrichment kanEnriched

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

section Apply

variable {K L Y Z : SSet.{u}} {d : SimplexCategoryᵒᵖ}

/-- The value of a simplex of an internal hom at a simplex. -/
def ap (h : ((ihom K).obj Y).obj d) (t : K.obj d) : Y.obj d :=
  ((ihom.ev K).app Y).app d (t, h)

theorem ap_curry (f : K ⊗ L ⟶ Y) (x : L.obj d) (t : K.obj d) :
    ap ((MonoidalClosed.curry f).app d x) t = f.app d (t, x) := by
  have h := congrArg (fun k : K ⊗ L ⟶ Y ↦ k.app d (t, x)) (MonoidalClosed.uncurry_curry f)
  rw [MonoidalClosed.uncurry_eq] at h
  exact h

theorem ap_map (q : Y ⟶ Z) (h : ((ihom K).obj Y).obj d) (t : K.obj d) :
    ap (((ihom K).map q).app d h) t = q.app d (ap h t) :=
  congr($((ihom.ev K).naturality q).app d (t, h))

theorem hom_ext_ap {f g : L ⟶ (ihom K).obj Y}
    (h : ∀ (d : SimplexCategoryᵒᵖ) (x : L.obj d) (t : K.obj d),
      ap (f.app d x) t = ap (g.app d x) t) : f = g := by
  apply ((ihom.adjunction K).homEquiv L Y).symm.injective
  change MonoidalClosed.uncurry f = MonoidalClosed.uncurry g
  rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨t, x⟩
  exact h d x t

theorem ap_naturality (h : ((ihom K).obj Y).obj d) (t : K.obj d) {e : SimplexCategoryᵒᵖ}
    (a : d ⟶ e) : Y.map a (ap h t) = ap (((ihom K).obj Y).map a h) (K.map a t) :=
  (congr($(((ihom.ev K).app Y).naturality a) (t, h))).symm

theorem ap_smul (h : ((ihom K).obj Y).obj d) (k : ((ihom Y).obj Z).obj d) (t : K.obj d) :
    ap (smul (D := SSet.{u}) (x := K) (y := Y) (z := Z) h k) t = ap k (ap h t) := by
  refine (ap_curry (MonoidalClosed.compTranspose K Y Z) (h, k) t).trans ?_
  rw [MonoidalClosed.compTranspose_eq]
  rfl

/-- Simplices of an internal hom agree when all their restrictions take the same values. -/
theorem ext_ap {h k : ((ihom K).obj Y).obj d}
    (H : ∀ (e : SimplexCategoryᵒᵖ) (a : d ⟶ e) (t : K.obj e),
      ap (((ihom K).obj Y).map a h) t = ap (((ihom K).obj Y).map a k) t) : h = k := by
  apply (SSet.yonedaEquiv (n := d.unop)).symm.injective
  refine hom_ext_ap fun e x t ↦ ?_
  obtain ⟨x⟩ := x
  exact H e x.op t

end Apply

section Action

variable {B : SmallSimplicialCategory.{u}}

/-- The action of a simplex of a hom object on a simplex of a value. -/
def CovDiagram.act (F : CovDiagram B) {x y : B} {d : SimplexCategoryᵒᵖ}
    (f : (x ⟶[SSet.{u}] y).obj d) (a : (F.toFunctor.obj x).obj d) :
    (F.toFunctor.obj y).obj d :=
  (F.presheaf.action (op y) (op x)).app d (f, a)

theorem CovDiagram.act_eq (F : CovDiagram B) {x y : B} {d : SimplexCategoryᵒᵖ}
    (f : (x ⟶[SSet.{u}] y).obj d) (a : (F.toFunctor.obj x).obj d) :
    F.act f a = ap ((F.toFunctor.map x y).app d f) a := by
  change (MonoidalClosed.uncurry (F.presheaf.map (op (op x)) (op (op y)))).app d (a, f) = _
  rw [MonoidalClosed.uncurry_eq]
  rfl

theorem CovDiagram.act_one (F : CovDiagram B) {x : B} {d : SimplexCategoryᵒᵖ}
    (a : (F.toFunctor.obj x).obj d) : F.act (one x d) a = a :=
  congr($(F.presheaf.action_id (op x)).app d a)

theorem CovDiagram.act_smul (F : CovDiagram B) {x y z : B} {d : SimplexCategoryᵒᵖ}
    (f : (x ⟶[SSet.{u}] y).obj d) (g : (y ⟶[SSet.{u}] z).obj d)
    (a : (F.toFunctor.obj x).obj d) : F.act (smul f g) a = F.act g (F.act f a) := by
  have h := congr($(F.presheaf.action_comp (op z) (op y) (op x)).app d (g, f, a))
  refine Eq.trans ?_ h
  change _ = (F.presheaf.action (op z) (op x)).app d
    ((eComp SSet.{u} (op z : O B) (op y) (op x)).app d (g, f), a)
  rfl

/-- A component of a map of covariant diagrams. -/
def CovDiagram.comp {F G : CovDiagram B} (α : F ⟶ G) (x : B) :
    F.toFunctor.obj x ⟶ G.toFunctor.obj x := component α (op x)

theorem CovDiagram.comp_act {F G : CovDiagram B} (α : F ⟶ G) {x y : B} {d : SimplexCategoryᵒᵖ}
    (f : (x ⟶[SSet.{u}] y).obj d) (a : (F.toFunctor.obj x).obj d) :
    (CovDiagram.comp α y).app d (F.act f a) = G.act f ((CovDiagram.comp α x).app d a) :=
  congr($(SimplicialPresheaf.Transformation.action_naturality α (op y) (op x)).app d (f, a))

/-- Construct a covariant diagram from an action given on simplices. -/
def CovDiagram.ofAct (V : B → SSet.{u}) (a : ∀ x y : B, (x ⟶[SSet.{u}] y) ⊗ V x ⟶ V y)
    (hid : ∀ (x : B) (d : SimplexCategoryᵒᵖ) (v : (V x).obj d), (a x x).app d (one x d, v) = v)
    (hcomp : ∀ (x y z : B) (d : SimplexCategoryᵒᵖ) (f : (x ⟶[SSet.{u}] y).obj d)
      (g : (y ⟶[SSet.{u}] z).obj d) (v : (V x).obj d),
        (a x z).app d (smul f g, v) = (a y z).app d (g, (a x y).app d (f, v))) :
    CovDiagram B where
  presheaf := SimplicialPresheaf.ofAction (fun x ↦ V x.unop) (fun x y ↦ a y.unop x.unop)
    (fun x ↦ by
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      intro v
      exact hid x.unop d v)
    (fun x y z ↦ by
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      rintro ⟨g, f, v⟩
      refine Eq.trans ?_ (hcomp z.unop y.unop x.unop d f g v)
      change (a z.unop x.unop).app d ((eComp SSet.{u} (x : O B) y z).app d (g, f), v) = _
      rfl)

theorem CovDiagram.ofAct_act (V : B → SSet.{u}) (a : ∀ x y : B, (x ⟶[SSet.{u}] y) ⊗ V x ⟶ V y)
    (hid hcomp) {x y : B} {d : SimplexCategoryᵒᵖ} (f : (x ⟶[SSet.{u}] y).obj d)
    (v : (V x).obj d) :
    (CovDiagram.ofAct V a hid hcomp).act f v = (a x y).app d (f, v) :=
  (CovDiagram.act_eq (CovDiagram.ofAct V a hid hcomp) f v).trans
    (ap_curry ((β_ (V x) (x ⟶[SSet.{u}] y)).hom ≫ a x y) f v)

/-- Construct a map of covariant diagrams from components compatible with the actions. -/
def CovDiagram.ofComp {F G : CovDiagram B} (m : ∀ x : B, F.toFunctor.obj x ⟶ G.toFunctor.obj x)
    (h : ∀ (x y : B) (d : SimplexCategoryᵒᵖ) (f : (x ⟶[SSet.{u}] y).obj d)
      (a : (F.toFunctor.obj x).obj d), (m y).app d (F.act f a) = G.act f ((m x).app d a)) : F ⟶ G :=
  SimplicialPresheaf.Transformation.ofAction (fun x ↦ m x.unop) (fun x y ↦ by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨f, a⟩
    exact h y.unop x.unop d f a)

theorem CovDiagram.comp_ofComp {F G : CovDiagram B}
    (m : ∀ x : B, F.toFunctor.obj x ⟶ G.toFunctor.obj x) (h) (x : B) :
    CovDiagram.comp (CovDiagram.ofComp (F := F) (G := G) m h) x = m x :=
  SimplicialPresheaf.Transformation.mapValue_ofAction (P := F.presheaf) (Q := G.presheaf)
    (fun x ↦ m x.unop) _ (op x)

end Action

variable {C : Type u} [SmallCategory C] {P : SmallSimplicialCategory.{u}}

theorem slice_map_app (X : CovDiagram (Prod C P)) (p : P) {c c' : C} (f : c ⟶ c')
    {d : SimplexCategoryᵒᵖ} (a : (X.toFunctor.obj (Prod.mk c p)).obj d) :
    ((slice X.toFunctor p).map f).app d a = X.act (Prod.arrow f (one p d)) a := by
  rw [CovDiagram.act_eq]
  have h : (slice X.toFunctor p).map f =
      (ρ_ _).inv ≫ MonoidalClosed.uncurry (constArrow P f p ≫ X.toFunctor.map _ _) := rfl
  rw [h, MonoidalClosed.uncurry_eq]
  rfl

theorem smul_naturality {D : Type v} [EnrichedCategory SSet.{u} D] {x y z : D}
    {d e : SimplexCategoryᵒᵖ} (a : d ⟶ e) (f : (x ⟶[SSet.{u}] y).obj d)
    (g : (y ⟶[SSet.{u}] z).obj d) :
    (x ⟶[SSet.{u}] z).map a (smul f g) =
      smul ((x ⟶[SSet.{u}] y).map a f) ((y ⟶[SSet.{u}] z).map a g) :=
  (congr($((eComp SSet.{u} x y z).naturality a) (f, g))).symm

section Coinduced

variable (p : P) (Y : C ⥤ SSet.{u})

/-- The value at `(c, q)` of the diagram coinduced from the slice at `p`. -/
abbrev coinducedValue (x : Prod C P) : SSet.{u} :=
  (ihom (EnrichedCategory.Hom (V := SSet.{u}) (show P from x.2) p)).obj
    (Y.obj (show C from x.1))

/-- The transpose of the action on the coinduced diagram. -/
def coinducedTranspose (x y : Prod C P) :
    EnrichedCategory.Hom (V := SSet.{u}) (show P from y.2) p ⊗
      ((x ⟶[SSet.{u}] y) ⊗ coinducedValue p Y x) ⟶ Y.obj (show C from y.1) where
  app d := ↾fun z ↦ (Y.map (show (show C from x.1) ⟶ (show C from y.1) from z.2.1.1)).app d
    (ap z.2.2 (smul (D := P) z.2.1.2 z.1))
  naturality d e a := by
    apply ConcreteCategory.hom_ext
    rintro ⟨t, ⟨f, s⟩, h⟩
    have hf := discreteSimplicialHom_restrict (C := Cat.of C) (x := x.1) (y := y.1) a f
    change (Y.map (show (show C from x.1) ⟶ (show C from y.1) from
        ((x.1 ⟶[SSet.{u}] y.1).map a f))).app e
      (ap ((coinducedValue p Y x).map a h)
        (smul (D := P) ((x.2 ⟶[SSet.{u}] y.2).map a s) ((y.2 ⟶[SSet.{u}] p).map a t))) =
      (Y.obj (show C from y.1)).map a ((Y.map (show (show C from x.1) ⟶ (show C from y.1) from
        f)).app d (ap h (smul (D := P) s t)))
    rw [← smul_naturality, ← ap_naturality]
    refine (congrArg (fun k ↦ (Y.map (show (show C from x.1) ⟶ (show C from y.1) from k)).app e _)
      hf).trans ?_
    exact congr($((Y.map _).naturality a) _)

private theorem one_naturality {D : Type v} [EnrichedCategory SSet.{u} D] (x : D)
    {d e : SimplexCategoryᵒᵖ} (a : d ⟶ e) : (x ⟶[SSet.{u}] x).map a (one x d) = one x e :=
  (congr($((eId SSet.{u} x).naturality a) PUnit.unit)).symm

private theorem coinducedAction_ap (x y : Prod C P) {d : SimplexCategoryᵒᵖ}
    (f : (show C from x.1) ⟶ (show C from y.1))
    (s : ((show P from x.2) ⟶[SSet.{u}] (show P from y.2)).obj d)
    (v : (coinducedValue p Y x).obj d)
    (t : ((show P from y.2) ⟶[SSet.{u}] p).obj d) :
    ap ((MonoidalClosed.curry (coinducedTranspose p Y x y)).app d
      (((f, s) : (x ⟶[SSet.{u}] y).obj d), v)) t = (Y.map f).app d (ap v (smul s t)) :=
  ap_curry (coinducedTranspose p Y x y) _ t

private theorem hom_restrict (x y : Prod C P) {d e : SimplexCategoryᵒᵖ} (a : d ⟶ e)
    (f : (show C from x.1) ⟶ (show C from y.1))
    (s : ((show P from x.2) ⟶[SSet.{u}] (show P from y.2)).obj d) :
    (x ⟶[SSet.{u}] y).map a ((f, s) : (x ⟶[SSet.{u}] y).obj d) =
      (f, ((show P from x.2) ⟶[SSet.{u}] (show P from y.2)).map a s) :=
  Prod.ext (discreteSimplicialHom_restrict (C := Cat.of C) (x := x.1) (y := y.1) a f) rfl

private theorem coinducedAction_restrict (x y : Prod C P) {d e : SimplexCategoryᵒᵖ} (a : d ⟶ e)
    (f : (show C from x.1) ⟶ (show C from y.1))
    (s : ((show P from x.2) ⟶[SSet.{u}] (show P from y.2)).obj d)
    (v : (coinducedValue p Y x).obj d)
    (t : ((show P from y.2) ⟶[SSet.{u}] p).obj e) :
    ap ((coinducedValue p Y y).map a ((MonoidalClosed.curry (coinducedTranspose p Y x y)).app d
      (((f, s) : (x ⟶[SSet.{u}] y).obj d), v))) t =
        (Y.map f).app e (ap ((coinducedValue p Y x).map a v)
          (smul (((show P from x.2) ⟶[SSet.{u}] (show P from y.2)).map a s) t)) := by
  have h := congr($((MonoidalClosed.curry (coinducedTranspose p Y x y)).naturality a)
    (((f, s) : (x ⟶[SSet.{u}] y).obj d), v))
  refine (congrArg (fun k ↦ ap k t) h.symm).trans ?_
  refine Eq.trans ?_ (coinducedAction_ap p Y x y f _ _ t)
  exact congrArg (fun k ↦ ap ((MonoidalClosed.curry (coinducedTranspose p Y x y)).app e
    (k, (coinducedValue p Y x).map a v)) t) (hom_restrict x y a f s)

/-- The diagram coinduced from a diagram on `C`, by the right adjoint of evaluation at `p`. -/
def coinduced : CovDiagram (Prod C P) :=
  CovDiagram.ofAct (coinducedValue p Y)
    (fun x y ↦ MonoidalClosed.curry (coinducedTranspose p Y x y))
    (fun x d v ↦ ext_ap fun e a t ↦ by
      refine (coinducedAction_restrict p Y x x a (𝟙 _) (one (show P from x.2) d) v t).trans ?_
      rw [one_naturality, one_smul, Y.map_id]
      rfl)
    (fun x y z d f g v ↦ ext_ap fun e a t ↦ by
      obtain ⟨f, s⟩ := f
      obtain ⟨g, s'⟩ := g
      refine (coinducedAction_restrict p Y x z a (f ≫ g) (smul s s') v t).trans ?_
      refine Eq.trans ?_ (coinducedAction_restrict p Y y z a g s' _ t).symm
      refine Eq.trans ?_ (congrArg ((Y.map g).app e)
        (coinducedAction_restrict p Y x y a f s v _)).symm
      rw [smul_naturality, smul_assoc]
      exact congr($(Y.map_comp (show (show C from x.1) ⟶ (show C from y.1) from f)
        (show (show C from y.1) ⟶ (show C from z.1) from g)).app e _))

variable {p Y}

private theorem coinduced_act_ap {x y : Prod C P} {d : SimplexCategoryᵒᵖ}
    (f : (show C from x.1) ⟶ (show C from y.1))
    (s : ((show P from x.2) ⟶[SSet.{u}] (show P from y.2)).obj d)
    (v : (coinducedValue p Y x).obj d)
    (t : ((show P from y.2) ⟶[SSet.{u}] p).obj d) :
    ap ((coinduced p Y).act ((f, s) : (x ⟶[SSet.{u}] y).obj d) v) t =
      (Y.map f).app d (ap v (smul s t)) :=
  (congrArg (fun k ↦ ap k t) (CovDiagram.ofAct_act _ _ _ _ _ v)).trans
    (coinducedAction_ap p Y x y f s v t)

private theorem coinduced_act_restrict {x y : Prod C P} {d e : SimplexCategoryᵒᵖ} (a : d ⟶ e)
    (f : (show C from x.1) ⟶ (show C from y.1))
    (s : ((show P from x.2) ⟶[SSet.{u}] (show P from y.2)).obj d)
    (v : (coinducedValue p Y x).obj d)
    (t : ((show P from y.2) ⟶[SSet.{u}] p).obj e) :
    ap ((coinducedValue p Y y).map a
      ((coinduced p Y).act ((f, s) : (x ⟶[SSet.{u}] y).obj d) v)) t =
        (Y.map f).app e (ap ((coinducedValue p Y x).map a v)
          (smul (((show P from x.2) ⟶[SSet.{u}] (show P from y.2)).map a s) t)) :=
  (congrArg (fun k ↦ ap ((coinducedValue p Y y).map a k) t)
    (CovDiagram.ofAct_act _ _ _ _ _ v)).trans (coinducedAction_restrict p Y x y a f s v t)

theorem CovDiagram.act_naturality {B : SmallSimplicialCategory.{u}} (F : CovDiagram B) {x y : B}
    {d e : SimplexCategoryᵒᵖ} (a : d ⟶ e) (f : (x ⟶[SSet.{u}] y).obj d)
    (v : (F.toFunctor.obj x).obj d) :
    (F.toFunctor.obj y).map a (F.act f v) =
      F.act ((x ⟶[SSet.{u}] y).map a f) ((F.toFunctor.obj x).map a v) :=
  (congr($((F.presheaf.action (op y) (op x)).naturality a) (f, v))).symm

variable {X : CovDiagram (Prod C P)}

/-- The transpose of a map from a slice to a diagram on `C`. -/
def sliceTranspose (g : slice X.toFunctor p ⟶ Y) (x : Prod C P) :
    EnrichedCategory.Hom (V := SSet.{u}) (show P from x.2) p ⊗ X.toFunctor.obj x ⟶
      Y.obj (show C from x.1) where
  app d := ↾fun z ↦ (g.app (show C from x.1)).app d
    (X.act (y := Prod.mk (show C from x.1) p) (Prod.arrow (𝟙 (show C from x.1)) z.1) z.2)
  naturality d e a := by
    apply ConcreteCategory.hom_ext
    rintro ⟨t, v⟩
    refine Eq.trans ?_ (congr($((g.app (show C from x.1)).naturality a) _))
    refine congrArg ((g.app (show C from x.1)).app e) ?_
    refine Eq.trans ?_ (X.act_naturality (y := Prod.mk (show C from x.1) p) a _ v).symm
    exact congrArg (fun k ↦ X.act (y := Prod.mk (show C from x.1) p) k
      ((X.toFunctor.obj x).map a v))
      (hom_restrict x (Prod.mk (show C from x.1) p) a (𝟙 _) t).symm

private theorem app_act (g : slice X.toFunctor p ⟶ Y) {c c' : C} (f : c ⟶ c')
    {d : SimplexCategoryᵒᵖ} (v : (X.toFunctor.obj (Prod.mk c p)).obj d) :
    (g.app c').app d (X.act (Prod.arrow f (one p d)) v) = (Y.map f).app d ((g.app c).app d v) := by
  rw [← slice_map_app]
  exact congr($(g.naturality f).app d v)

/-- A map from a slice to a diagram on `C` corresponds to a map to the coinduced diagram. -/
def toCoinduced (g : slice X.toFunctor p ⟶ Y) : X ⟶ coinduced p Y :=
  CovDiagram.ofComp (F := X) (G := coinduced p Y)
    (fun x ↦ MonoidalClosed.curry (sliceTranspose g x))
    (fun x y d f v ↦ ext_ap fun e a t ↦ by
      obtain ⟨f, s⟩ := f
      refine Eq.trans ?_ (coinduced_act_restrict a f s _ t).symm
      have hn (z : Prod C P) (w : (X.toFunctor.obj z).obj d) :
          (coinducedValue p Y z).map a ((MonoidalClosed.curry (sliceTranspose g z)).app d w) =
            (MonoidalClosed.curry (sliceTranspose g z)).app e ((X.toFunctor.obj z).map a w) :=
        (congr($((MonoidalClosed.curry (sliceTranspose g z)).naturality a) w)).symm
      refine (congrArg (fun k ↦ ap k t) (hn y _)).trans ?_
      refine Eq.trans ?_ (congrArg (fun k ↦ (Y.map f).app e (ap k _)) (hn x v)).symm
      rw [ap_curry]
      refine Eq.trans ?_ (congrArg ((Y.map f).app e) (ap_curry (sliceTranspose g x) _ _)).symm
      change (g.app (show C from y.1)).app e (X.act (Prod.arrow (𝟙 (show C from y.1)) t)
        ((X.toFunctor.obj y).map a (X.act (f, s) v))) =
        (Y.map f).app e ((g.app (show C from x.1)).app e
          (X.act (Prod.arrow (𝟙 (show C from x.1)) (smul (((show P from x.2) ⟶[SSet.{u}]
            (show P from y.2)).map a s) t)) ((X.toFunctor.obj x).map a v)))
      refine Eq.trans ?_ (app_act g
        (show (show C from x.1) ⟶ (show C from y.1) from f) _)
      refine congrArg ((g.app (show C from y.1)).app e) ?_
      refine (congrArg (X.act _) (X.act_naturality a _ v)).trans ?_
      refine (X.act_smul _ _ _).symm.trans (Eq.trans ?_ (X.act_smul _ _ _))
      refine congrArg (fun k ↦ X.act k ((X.toFunctor.obj x).map a v)) ?_
      refine (congrArg (fun k ↦ smul k _) (hom_restrict x y a f s)).trans ?_
      refine Prod.ext ?_ ?_
      · exact (Category.comp_id f).trans (Category.id_comp f).symm
      · exact (smul_one _).symm)

/-- Coinduction is functorial. -/
def coinducedMap {Z : C ⥤ SSet.{u}} (p : P) (q : Y ⟶ Z) :
    coinduced p Y ⟶ coinduced p Z :=
  CovDiagram.ofComp (F := coinduced p Y) (G := coinduced p Z)
    (fun x ↦ (ihom _).map (q.app (show C from x.1)))
    (fun x y d f v ↦ ext_ap fun e a t ↦ by
      obtain ⟨f, s⟩ := f
      have hn (z : Prod C P) (w : (coinducedValue p Y z).obj d) :
          (coinducedValue p Z z).map a (((ihom _).map (q.app (show C from z.1))).app d w) =
            ((ihom _).map (q.app (show C from z.1))).app e ((coinducedValue p Y z).map a w) :=
        (congr($(((ihom _).map (q.app (show C from z.1))).naturality a) w)).symm
      refine Eq.trans ?_ (coinduced_act_restrict a f s _ t).symm
      refine (congrArg (fun k ↦ ap k t) (hn y _)).trans ?_
      refine Eq.trans ?_ (congrArg (fun k ↦ (Z.map f).app e (ap k _)) (hn x v)).symm
      rw [ap_map]
      refine Eq.trans ?_ (congrArg ((Z.map f).app e)
        (ap_map (q.app (show C from x.1)) _ _)).symm
      refine (congrArg ((q.app (show C from y.1)).app e)
        (coinduced_act_restrict a f s v t)).trans ?_
      exact congr($(q.naturality f).app e _))

/-- The value at the identity of `p` of a component of a map to the coinduced diagram. -/
def fromCoinducedValue (l : X ⟶ coinduced p Y) (c : C) {d : SimplexCategoryᵒᵖ}
    (v : (X.toFunctor.obj (Prod.mk c p)).obj d) : (Y.obj c).obj d :=
  ap (K := EnrichedCategory.Hom (V := SSet.{u}) p p) (Y := Y.obj c)
    ((CovDiagram.comp l (Prod.mk c p)).app d v) (one p d)

private theorem fromCoinducedValue_restrict (l : X ⟶ coinduced p Y) (c : C)
    {d e : SimplexCategoryᵒᵖ} (a : d ⟶ e) (v : (X.toFunctor.obj (Prod.mk c p)).obj d) :
    fromCoinducedValue l c ((X.toFunctor.obj (Prod.mk c p)).map a v) =
      (Y.obj c).map a (fromCoinducedValue l c v) := by
  refine Eq.trans ?_ (ap_naturality (K := EnrichedCategory.Hom (V := SSet.{u}) p p)
    (Y := Y.obj c) _ (one p d) a).symm
  refine Eq.trans ?_ (congrArg (ap _) (one_naturality p a)).symm
  exact congrArg (fun k ↦ ap k (one p e))
    (congr($((CovDiagram.comp l (Prod.mk c p)).naturality a) v))

private theorem fromCoinducedValue_act (l : X ⟶ coinduced p Y) {c c' : C} (f : c ⟶ c')
    {d : SimplexCategoryᵒᵖ} (v : (X.toFunctor.obj (Prod.mk c p)).obj d) :
    fromCoinducedValue l c' (X.act (y := Prod.mk c' p) (Prod.arrow f (one p d)) v) =
      (Y.map f).app d (fromCoinducedValue l c v) := by
  have h := CovDiagram.comp_act l (x := Prod.mk c p) (y := Prod.mk c' p)
    (Prod.arrow f (one p d)) v
  have h' := coinduced_act_ap (p := p) (Y := Y) (x := Prod.mk c p) (y := Prod.mk c' p) f
    (one p d) ((CovDiagram.comp l (Prod.mk c p)).app d v) (one p d)
  have h'' := congrArg (fun k ↦ (Y.map f).app d
    (ap (K := EnrichedCategory.Hom (V := SSet.{u}) p p) (Y := Y.obj c)
      ((CovDiagram.comp l (Prod.mk c p)).app d v) k)) (one_smul (one p d))
  exact (congrArg (fun k ↦ ap (K := EnrichedCategory.Hom (V := SSet.{u}) p p)
    (Y := Y.obj c') k (one p d)) h).trans (h'.trans h'')

/-- Evaluate a map to the coinduced diagram at the identity of `p`. -/
def fromCoinduced (l : X ⟶ coinduced p Y) : slice X.toFunctor p ⟶ Y where
  app c :=
    { app := fun d ↦ ↾fun v ↦ fromCoinducedValue l c v
      naturality := fun d e a ↦ by
        apply ConcreteCategory.hom_ext
        exact fromCoinducedValue_restrict l c a }
  naturality c c' f := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro v
    exact (congrArg (fromCoinducedValue l c') (slice_map_app X p f v)).trans
      (fromCoinducedValue_act l f v)

end Coinduced

/-- The lifting property of a projectively cofibrant diagram on an ordinary category. -/
def IsCofDiagram (F : C ⥤ SSet.{u}) : Prop :=
  ∀ ⦃Y Z : C ⥤ SSet.{u}⦄ (q : Y ⟶ Z),
    (∀ c, (MorphismProperty.monomorphisms SSet.{u}).rlp (q.app c)) →
      ∀ g : F ⟶ Z, ∃ l : F ⟶ Y, l ≫ q = g

/-- The slices of a projectively cofibrant diagram of two variables are projectively
cofibrant. -/
theorem CovDiagram.IsCof.slice {X : CovDiagram (Prod C P)} (hX : X.IsCof) (p : P) :
    IsCofDiagram (slice X.toFunctor p) := by
  intro Y Z q hq g
  have hq' : projectiveTrivialFibrations (O (Prod C P)) (coinducedMap p q) := by
    intro x
    have h : component (coinducedMap p q) x =
        (ihom _).map (q.app (show C from x.unop.1)) := CovDiagram.comp_ofComp _ _ x.unop
    rw [h]
    intro K L i hi
    have : Mono i := hi
    have hA (A : SSet.{u}) : Mono (A ◁ i) :=
      ⟨fun g h e ↦ CartesianMonoidalCategory.hom_ext _ _
        (by simpa only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst]
          using congrArg (· ≫ fst A L) e)
        ((cancel_mono i).1 (by simpa only [Category.assoc,
          CartesianMonoidalCategory.whiskerLeft_snd] using congrArg (· ≫ snd A L) e))⟩
    refine ((ihom.adjunction _).hasLiftingProperty_iff i _).1 (hq _ _ ?_)
    exact hA _
  obtain ⟨l, hl⟩ := hX (coinducedMap p q) hq' (toCoinduced g)
  refine ⟨fromCoinduced l, ?_⟩
  apply NatTrans.ext
  funext c
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro v
  have hl' := congr((CovDiagram.comp $hl (Prod.mk c p)).app d v)
  have h₁ : CovDiagram.comp (l ≫ coinducedMap p q) (Prod.mk c p) =
      CovDiagram.comp l (Prod.mk c p) ≫ (ihom _).map (q.app c) :=
    (component_comp _ _ _).trans (congrArg _ (CovDiagram.comp_ofComp _ _ (Prod.mk c p)))
  have h₂ : CovDiagram.comp (toCoinduced g) (Prod.mk c p) =
      MonoidalClosed.curry (sliceTranspose g (Prod.mk c p)) := CovDiagram.comp_ofComp _ _ _
  rw [h₁, h₂] at hl'
  have h₃ := congrArg (fun k ↦ ap k (one p d)) hl'
  refine (ap_map (q.app c) _ (one p d)).symm.trans (h₃.trans ((ap_curry _ _ _).trans ?_))
  change (g.app c).app d (X.act (Prod.arrow (𝟙 c) (one p d)) v) = _
  exact congrArg ((g.app c).app d) (X.act_one v)

end

end HigherToposTheory.StrictDiagram
