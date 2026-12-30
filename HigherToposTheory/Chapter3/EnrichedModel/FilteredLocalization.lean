module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedLocalization

/-!
# Filtered enriched categories and their localizations

[HTT Definition A.3.5.7 and Remark A.3.5.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=912),
April 2017, printed p. 894.

An `A`-filtration of an enriched category `C`, for a partially ordered set `A`, is a map
`r` from the objects of `C` to `A` such that the enriched Hom object from `c` to `d` is
initial whenever `r c ≤ r d` fails. The full subcategories `C≤a` form a diagram
`A ⥤ Cat_S`, and `C` is its colimit. For a family `ψ : W → ([1] ⟶ C)`, the localizations
`C≤a[W_a⁻¹]`, where `W_a` consists of the members of the family lying in `C≤a`, form a
diagram `χ_W` with colimit `C[W⁻¹]`.

The colimit statement for the localizations requires each member of the family to lie in
the stage of its target. This holds as soon as there is no map from the unit to the initial
object (`rank_source_le_rank_target`). Without it the statement can fail: if every object
of `V` is initial, a member of the family joining two objects of incomparable ranks lies in
no stage, but `C[W⁻¹]` still contains the copy of `E` attached along it.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w u

attribute [local instance] enrichedCategory

section General

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]

/-- Equal enriched functors have the same maps on Hom objects, up to the transport along
the equalities of their values on objects. -/
theorem EnrichedFunctor.map_eqToHom_of_eq {X Y : EnrichedCat.{w,u,w} V} {F G : X ⟶ Y}
    (h : F = G) (x y : X) :
    F.map x y ≫ eqToHom (by rw [h]) = G.map x y := by
  subst h
  simp

/-- Transport of enriched composition along equalities of objects. -/
theorem eComp_eqToHom {Y : Type*} [EnrichedCategory V Y] {x y z x' y' z' : Y}
    (hx : x = x') (hy : y = y') (hz : z = z') :
    (eqToHom (by rw [hx, hy]) ⊗ₘ eqToHom (by rw [hy, hz])) ≫ eComp V x' y' z' =
      eComp V x y z ≫ eqToHom (by rw [hx, hz]) := by
  subst hx hy hz
  simp

/-- Transport of enriched identities along an equality of objects. -/
theorem eId_eqToHom {Y : Type*} [EnrichedCategory V Y] {x x' : Y} (hx : x = x') :
    eId V x ≫ eqToHom (by rw [hx]) = eId V x' := by
  subst hx
  simp

end General

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]

/-- HTT Definition A.3.5.7. An `A`-filtration of the enriched category `C` is a map from
its objects to the partially ordered set `A` such that the Hom object from `c` to `d` is an
initial object of `V` unless `r c ≤ r d`. -/
structure EnrichedFiltration (A : Type w) [PartialOrder A] (C : EnrichedCat.{w,u,w} V) where
  /-- The map `r : Ob(C) → A`. -/
  rank : C → A
  /-- Hom objects against the order are initial. -/
  isInitial_hom : ∀ c d : C, ¬ rank c ≤ rank d → Nonempty (IsInitial (c ⟶[V] d))

namespace EnrichedFiltration

variable {A : Type w} [PartialOrder A] {C : EnrichedCat.{w,u,w} V} (F : EnrichedFiltration A C)

/-- The objects of the full subcategory `C≤a`. -/
def StageObj (a : A) : Type w := {c : C // F.rank c ≤ a}

instance (a : A) : EnrichedCategory V (F.StageObj a) where
  Hom x y := x.1 ⟶[V] y.1
  id x := eId V x.1
  comp x y z := eComp V x.1 y.1 z.1
  id_comp x y := e_id_comp V x.1 y.1
  comp_id x y := e_comp_id V x.1 y.1
  assoc x y z t := e_assoc V x.1 y.1 z.1 t.1

/-- HTT Definition A.3.5.7: the full subcategory `C≤a` on the objects of rank at most `a`. -/
def stage (a : A) : EnrichedCat.{w,u,w} V := EnrichedCat.of V (F.StageObj a)

/-- An object of `C` of rank at most `a`, as an object of `C≤a`. -/
def stageMk {a : A} (c : C) (h : F.rank c ≤ a) : F.stage a := (⟨c, h⟩ : F.StageObj a)

/-- The underlying object of `C`. -/
def stageVal {a : A} (x : F.stage a) : C := (show F.StageObj a from x).1

theorem rank_stageVal_le {a : A} (x : F.stage a) : F.rank (F.stageVal x) ≤ a :=
  (show F.StageObj a from x).2

@[simp] theorem stageVal_stageMk {a : A} (c : C) (h : F.rank c ≤ a) :
    F.stageVal (F.stageMk c h) = c := rfl

/-- The inclusion `C≤a ⟶ C≤b` for `a ≤ b`. -/
def stageInclusion {a b : A} (h : a ≤ b) : F.stage a ⟶ F.stage b :=
  show EnrichedFunctor V (F.StageObj a) (F.StageObj b) from
  { obj x := ⟨x.1, x.2.trans h⟩
    map _ _ := 𝟙 _
    map_id _ := Category.comp_id _
    map_comp _ _ _ := by rw [Category.comp_id, id_tensorHom_id, Category.id_comp]; rfl }

/-- The inclusion `C≤a ⟶ C`. -/
def stageι (a : A) : F.stage a ⟶ C :=
  show EnrichedFunctor V (F.StageObj a) C from
  { obj x := x.1
    map _ _ := 𝟙 _
    map_id _ := Category.comp_id _
    map_comp _ _ _ := by rw [Category.comp_id, id_tensorHom_id, Category.id_comp]; rfl }

@[simp] theorem stageι_obj (a : A) (x : F.stage a) : (F.stageι a).obj x = F.stageVal x := rfl

@[simp] theorem stageι_map (a : A) (x y : F.stage a) : (F.stageι a).map x y = 𝟙 _ := rfl

@[simp] theorem stageInclusion_obj {a b : A} (h : a ≤ b) (x : F.stage a) :
    (F.stageInclusion h).obj x = F.stageMk (F.stageVal x) ((F.rank_stageVal_le x).trans h) :=
  rfl

@[simp] theorem stageInclusion_map {a b : A} (h : a ≤ b) (x y : F.stage a) :
    (F.stageInclusion h).map x y = 𝟙 _ := rfl

/-- HTT Remark A.3.5.8: the diagram `a ↦ C≤a`. -/
def stageFunctor : A ⥤ EnrichedCat.{w,u,w} V where
  obj := F.stage
  map f := F.stageInclusion f.le
  map_id _ := EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ Category.comp_id _
  map_comp _ _ := EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦
    (Category.comp_id _).trans (Category.comp_id _).symm

@[reassoc (attr := simp)]
theorem stageInclusion_stageι {a b : A} (h : a ≤ b) :
    F.stageInclusion h ≫ F.stageι b = F.stageι a :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦
    (Category.comp_id _).trans (Category.comp_id _)

@[simp] theorem stageFunctor_map {a b : A} (f : a ⟶ b) :
    F.stageFunctor.map f = F.stageInclusion f.le := rfl

theorem stageInclusion_comp_map {a b : A} (h : a ≤ b) {Y : EnrichedCat.{w,u,w} V}
    (G : F.stage b ⟶ Y) (x y : F.stage a) :
    (F.stageInclusion h ≫ G).map x y =
      G.map ((F.stageInclusion h).obj x) ((F.stageInclusion h).obj y) :=
  Category.id_comp _

theorem stageι_comp_map (a : A) {Y : EnrichedCat.{w,u,w} V} (G : C ⟶ Y) (x y : F.stage a) :
    (F.stageι a ≫ G).map x y = G.map (F.stageVal x) (F.stageVal y) :=
  Category.id_comp _

section Lift

/-- A functor whose values all have rank at most `a` factors through `C≤a`. -/
def stageLift {X : EnrichedCat.{w,u,w} V} {a : A} (G : X ⟶ C) (hG : ∀ x, F.rank (G.obj x) ≤ a) :
    X ⟶ F.stage a :=
  show EnrichedFunctor V X (F.StageObj a) from
  { obj x := ⟨G.obj x, hG x⟩
    map x y := G.map x y
    map_id x := G.map_id x
    map_comp x y z := G.map_comp x y z }

@[reassoc (attr := simp)]
theorem stageLift_stageι {X : EnrichedCat.{w,u,w} V} {a : A} (G : X ⟶ C)
    (hG : ∀ x, F.rank (G.obj x) ≤ a) : F.stageLift G hG ≫ F.stageι a = G :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ (Category.comp_id _).trans (Category.comp_id _)

@[reassoc (attr := simp)]
theorem stageLift_stageInclusion {X : EnrichedCat.{w,u,w} V} {a b : A} (G : X ⟶ C)
    (hG : ∀ x, F.rank (G.obj x) ≤ a) (h : a ≤ b) :
    F.stageLift G hG ≫ F.stageInclusion h = F.stageLift G fun x ↦ (hG x).trans h :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ (Category.comp_id _).trans (Category.comp_id _)

theorem stageInclusion_refl (a : A) : F.stageInclusion (le_refl a) = 𝟙 _ :=
  F.stageFunctor.map_id a

@[reassoc]
theorem stageInclusion_trans {a b c : A} (h : a ≤ b) (h' : b ≤ c) :
    F.stageInclusion (h.trans h') = F.stageInclusion h ≫ F.stageInclusion h' :=
  F.stageFunctor.map_comp (homOfLE h) (homOfLE h')

end Lift

/-- The cocone of the inclusions `C≤a ⟶ C`. -/
def stageCocone : Cocone F.stageFunctor where
  pt := C
  ι := { app := F.stageι
         naturality _ _ f := (F.stageInclusion_stageι f.le).trans (Category.comp_id _).symm }

section Colimit

/-- A Hom object against the order. -/
def homIsInitial {c d : C} (h : ¬ F.rank c ≤ F.rank d) : IsInitial (c ⟶[V] d) :=
  (F.isInitial_hom c d h).some

variable {F} (s : Cocone F.stageFunctor)

/-- The value of the descended functor on an object. -/
def descObj (c : C) : s.pt := (s.ι.app (F.rank c)).obj (F.stageMk c le_rfl)

theorem descObj_eq {a : A} (x : F.stage a) :
    (s.ι.app a).obj x = descObj s (F.stageVal x) := by
  have h := s.w (homOfLE (F.rank_stageVal_le x))
  have h' := congrArg (fun G : F.stage (F.rank (F.stageVal x)) ⟶ s.pt ↦
    G.obj (F.stageMk (F.stageVal x) le_rfl)) h
  exact h'

/-- The value of the descended functor on a Hom object whose ends are in `C≤a`. -/
def descMapAt {a : A} (x y : F.stage a) :
    (F.stageVal x ⟶[V] F.stageVal y) ⟶ (descObj s (F.stageVal x) ⟶[V] descObj s (F.stageVal y)) :=
  (s.ι.app a).map x y ≫ eqToHom (by rw [descObj_eq, descObj_eq])

theorem descMapAt_mono {a b : A} (h : a ≤ b) (x y : F.stage a) :
    descMapAt s x y = descMapAt s ((F.stageInclusion h).obj x) ((F.stageInclusion h).obj y) := by
  have e := EnrichedFunctor.map_eqToHom_of_eq (s.w (homOfLE h)) x y
  erw [descMapAt, descMapAt, ← e, Category.assoc, eqToHom_trans]
  exact congrArg (· ≫ eqToHom _) (F.stageInclusion_comp_map h (s.ι.app b) x y)

open Classical in
/-- The value of the descended functor on Hom objects. -/
def descMap (c d : C) : (c ⟶[V] d) ⟶ (descObj s c ⟶[V] descObj s d) :=
  if h : F.rank c ≤ F.rank d then
    descMapAt s (F.stageMk c h) (F.stageMk d le_rfl)
  else (F.homIsInitial h).to _

theorem descMap_of_le {c d : C} (h : F.rank c ≤ F.rank d) :
    descMap s c d = descMapAt s (F.stageMk c h) (F.stageMk d le_rfl) :=
  dite_eq_left h

theorem descMapAt_eq {a : A} (x y : F.stage a) :
    descMapAt s x y = descMap s (F.stageVal x) (F.stageVal y) := by
  by_cases h : F.rank (F.stageVal x) ≤ F.rank (F.stageVal y)
  · exact (descMapAt_mono s (F.rank_stageVal_le y) (F.stageMk (F.stageVal x) h)
      (F.stageMk (F.stageVal y) le_rfl)).symm.trans (descMap_of_le s h).symm
  · exact (F.homIsInitial h).hom_ext _ _

theorem descMapAt_stageMk {a : A} (c d : C) (hc : F.rank c ≤ a) (hd : F.rank d ≤ a) :
    descMapAt s (F.stageMk c hc) (F.stageMk d hd) = descMap s c d :=
  descMapAt_eq s _ _

variable [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]

/-- The functor `C ⟶ s.pt` out of the colimit. -/
def desc : C ⟶ s.pt :=
  show EnrichedFunctor V C s.pt from
  { obj := descObj s
    map := descMap s
    map_id c := by
      rw [← descMapAt_stageMk s c c (le_refl (F.rank c)) le_rfl, descMapAt]
      have h1 := (s.ι.app (F.rank c)).map_id (F.stageMk c le_rfl)
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ eqToHom _) h1).trans (eId_eqToHom (descObj_eq s (F.stageMk c le_rfl))))
    map_comp c d e := by
      by_cases hcd : F.rank c ≤ F.rank d
      · by_cases hde : F.rank d ≤ F.rank e
        · let a := F.rank e
          let x : F.stage a := F.stageMk c (hcd.trans hde)
          let y : F.stage a := F.stageMk d hde
          let z : F.stage a := F.stageMk e le_rfl
          rw [← descMapAt_stageMk s c d (hcd.trans hde) hde, ← descMapAt_stageMk s d e hde le_rfl,
            ← descMapAt_stageMk s c e (hcd.trans hde) le_rfl, descMapAt, descMapAt, descMapAt]
          have hm := (s.ι.app a).map_comp x y z
          erw [← tensorHom_comp_tensorHom, Category.assoc,
            eComp_eqToHom (descObj_eq s x) (descObj_eq s y) (descObj_eq s z),
            ← Category.assoc, ← Category.assoc]
          exact congrArg (· ≫ eqToHom _) hm
        · exact (IsInitial.isInitialObj (tensorLeft _) _ (F.homIsInitial hde)).hom_ext _ _
      · exact (IsInitial.isInitialObj (tensorRight _) _ (F.homIsInitial hcd)).hom_ext _ _ }

theorem desc_obj (c : C) : (desc s).obj c = descObj s c := rfl

theorem desc_map (c d : C) : (desc s).map c d = descMap s c d := rfl

theorem stageι_desc (a : A) : F.stageι a ≫ desc s = s.ι.app a := by
  symm
  refine EnrichedFunctor.ext _ (fun x ↦ descObj_eq s x) fun x y ↦ ?_
  erw [stageι_comp_map, desc_map, ← descMapAt_eq]
  rfl

theorem desc_uniq (m : C ⟶ s.pt) (hm : ∀ a, F.stageι a ≫ m = s.ι.app a) : m = desc s := by
  have hobj (c : C) : m.obj c = descObj s c := by
    have := congrArg (fun G : F.stage (F.rank c) ⟶ s.pt ↦ G.obj (F.stageMk c le_rfl))
      (hm (F.rank c))
    exact this
  refine EnrichedFunctor.ext _ hobj fun c d ↦ ?_
  rw [desc_map]
  by_cases h : F.rank c ≤ F.rank d
  · have e := EnrichedFunctor.map_eqToHom_of_eq (hm (F.rank d)) (F.stageMk c h)
      (F.stageMk d le_rfl)
    refine Eq.trans ?_ (descMap_of_le s h).symm
    erw [descMapAt, ← e, Category.assoc, eqToHom_trans, stageι_comp_map]
    rfl
  · exact (F.homIsInitial h).hom_ext _ _

end Colimit

variable [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]

/-- HTT Remark A.3.5.8 for the empty family: `C` is the colimit of the diagram
`a ↦ C≤a`. -/
def isColimitStageCocone : IsColimit F.stageCocone where
  desc s := desc s
  fac s a := stageι_desc s a
  uniq s m hm := desc_uniq s m hm

section Localization

variable [HasInitial V] {E : EnrichedCat.{w,u,w} V} (i : walkingArrow (𝟙_ V) ⟶ E)
  {W : Type w} (ψ : W → (walkingArrow (𝟙_ V) ⟶ C))

/-- The source object of the walking arrow. -/
abbrev arrowSource : walkingArrow.{w} (𝟙_ V) := (WalkingArrow.Obj.source : WalkingArrow.Obj (𝟙_ V))

/-- The target object of the walking arrow. -/
abbrev arrowTarget : walkingArrow.{w} (𝟙_ V) := (WalkingArrow.Obj.target : WalkingArrow.Obj (𝟙_ V))

/-- HTT Remark A.3.5.8: the morphism `ψ w` belongs to `C≤a`. -/
def MemStage (a : A) (w : W) : Prop := ∀ x, F.rank ((ψ w).obj x) ≤ a

variable {F ψ} in
theorem MemStage.mono {a b : A} (h : a ≤ b) {w : W} (hw : F.MemStage ψ a w) :
    F.MemStage ψ b w := fun x ↦ (hw x).trans h

/-- If no map from the unit to an initial object exists, the source of every arrow
`[1] ⟶ C` has rank at most the rank of its target. -/
theorem rank_source_le_rank_target (hUnit : ∀ X : V, IsInitial X → IsEmpty (𝟙_ V ⟶ X))
    (G : walkingArrow (𝟙_ V) ⟶ C) :
    F.rank (G.obj arrowSource) ≤ F.rank (G.obj arrowTarget) := by
  by_contra h
  exact (hUnit _ (F.homIsInitial h)).false (G.map arrowSource arrowTarget)

variable {F ψ} in
/-- If the source of `ψ w` has rank at most the rank of its target, then `ψ w` lies in the
stage of its target. -/
theorem memStage_rank_target
    (hψ : ∀ w, F.rank ((ψ w).obj arrowSource) ≤ F.rank ((ψ w).obj arrowTarget)) (w : W) :
    F.MemStage ψ (F.rank ((ψ w).obj arrowTarget)) w := by
  intro x
  change WalkingArrow.Obj (𝟙_ V) at x
  cases x
  exacts [hψ w, le_rfl]

/-- HTT Remark A.3.5.8: the family `W_a ⊆ W` of members lying in `C≤a`, as a family of
morphisms of `C≤a`. -/
def stageFamily (a : A) (w : {w : W // F.MemStage ψ a w}) : walkingArrow (𝟙_ V) ⟶ F.stage a :=
  F.stageLift (ψ w.1) w.2

@[reassoc (attr := simp)]
theorem stageFamily_stageι (a : A) (w : {w : W // F.MemStage ψ a w}) :
    F.stageFamily ψ a w ≫ F.stageι a = ψ w.1 :=
  F.stageLift_stageι _ _

@[reassoc (attr := simp)]
theorem stageFamily_stageInclusion {a b : A} (h : a ≤ b) (w : {w : W // F.MemStage ψ a w}) :
    F.stageFamily ψ a w ≫ F.stageInclusion h = F.stageFamily ψ b ⟨w.1, w.2.mono h⟩ :=
  F.stageLift_stageInclusion _ _ h

variable [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] [HasPushouts (EnrichedCat.{w,u,w} V)]

/-- HTT Remark A.3.5.8: the enriched category `χ_W(a) = C≤a[W_a⁻¹]`. -/
abbrev localizedStage (a : A) : EnrichedCat.{w,u,w} V :=
  enrichedLocalization i (F.stageFamily ψ a)

/-- The transition functor `C≤a[W_a⁻¹] ⟶ C≤b[W_b⁻¹]`. -/
def localizedStageMap {a b : A} (h : a ≤ b) : F.localizedStage i ψ a ⟶ F.localizedStage i ψ b :=
  enrichedLocalizationDesc (F.stageInclusion h ≫ toEnrichedLocalization i _)
    (fun w ↦ enrichedLocalizationCell i (F.stageFamily ψ b) ⟨w.1, w.2.mono h⟩) fun w ↦ by
      rw [enrichedLocalizationCell_condition, stageFamily_stageInclusion_assoc]

omit [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] in
@[reassoc (attr := simp)]
theorem toEnrichedLocalization_localizedStageMap {a b : A} (h : a ≤ b) :
    toEnrichedLocalization i _ ≫ F.localizedStageMap i ψ h =
      F.stageInclusion h ≫ toEnrichedLocalization i _ :=
  toEnrichedLocalization_desc _ _ _

omit [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] in
@[reassoc (attr := simp)]
theorem enrichedLocalizationCell_localizedStageMap {a b : A} (h : a ≤ b)
    (w : {w : W // F.MemStage ψ a w}) :
    enrichedLocalizationCell i _ w ≫ F.localizedStageMap i ψ h =
      enrichedLocalizationCell i (F.stageFamily ψ b) ⟨w.1, w.2.mono h⟩ :=
  enrichedLocalizationCell_desc _ _ _ w

/-- HTT Remark A.3.5.8: the diagram `χ_W : A ⥤ Cat_S`, `a ↦ C≤a[W_a⁻¹]`. -/
def localizedStageFunctor : A ⥤ EnrichedCat.{w,u,w} V where
  obj := F.localizedStage i ψ
  map f := F.localizedStageMap i ψ f.le
  map_id a := enrichedLocalization_hom_ext
    (by rw [toEnrichedLocalization_localizedStageMap, stageInclusion_refl, Category.id_comp,
      Category.comp_id])
    fun w ↦ by rw [enrichedLocalizationCell_localizedStageMap, Category.comp_id]
  map_comp f g := enrichedLocalization_hom_ext
    (by rw [toEnrichedLocalization_localizedStageMap, toEnrichedLocalization_localizedStageMap_assoc,
      toEnrichedLocalization_localizedStageMap, stageInclusion_trans_assoc])
    fun w ↦ by
      rw [enrichedLocalizationCell_localizedStageMap,
        enrichedLocalizationCell_localizedStageMap_assoc, enrichedLocalizationCell_localizedStageMap]

omit [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] in
@[simp] theorem localizedStageFunctor_map {a b : A} (f : a ⟶ b) :
    (F.localizedStageFunctor i ψ).map f = F.localizedStageMap i ψ f.le := rfl

/-- The functor `C≤a[W_a⁻¹] ⟶ C[W⁻¹]`. -/
def localizedStageLeg (a : A) : F.localizedStage i ψ a ⟶ enrichedLocalization i ψ :=
  enrichedLocalizationDesc (F.stageι a ≫ toEnrichedLocalization i ψ)
    (fun w ↦ enrichedLocalizationCell i ψ w.1) fun w ↦ by
      rw [enrichedLocalizationCell_condition, stageFamily_stageι_assoc]

omit [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] in
@[reassoc (attr := simp)]
theorem toEnrichedLocalization_localizedStageLeg (a : A) :
    toEnrichedLocalization i _ ≫ F.localizedStageLeg i ψ a =
      F.stageι a ≫ toEnrichedLocalization i ψ :=
  toEnrichedLocalization_desc _ _ _

omit [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] in
@[reassoc (attr := simp)]
theorem enrichedLocalizationCell_localizedStageLeg (a : A) (w : {w : W // F.MemStage ψ a w}) :
    enrichedLocalizationCell i _ w ≫ F.localizedStageLeg i ψ a =
      enrichedLocalizationCell i ψ w.1 :=
  enrichedLocalizationCell_desc _ _ _ w

/-- HTT Remark A.3.5.8: the cocone `χ_W ⟶ C[W⁻¹]`. -/
def localizedCocone : Cocone (F.localizedStageFunctor i ψ) where
  pt := enrichedLocalization i ψ
  ι := { app := F.localizedStageLeg i ψ
         naturality a b f := by
          erw [Category.comp_id]
          refine enrichedLocalization_hom_ext ?_ fun w ↦ ?_
          · erw [localizedStageFunctor_map,
              toEnrichedLocalization_localizedStageMap_assoc,
              toEnrichedLocalization_localizedStageLeg, stageInclusion_stageι_assoc,
              toEnrichedLocalization_localizedStageLeg]
          · erw [localizedStageFunctor_map,
              enrichedLocalizationCell_localizedStageMap_assoc,
              enrichedLocalizationCell_localizedStageLeg,
              enrichedLocalizationCell_localizedStageLeg] }

variable {F i ψ} (s : Cocone (F.localizedStageFunctor i ψ))

/-- The cocone on the stages of `C` induced by a cocone on the localized stages. -/
def stageCoconeOfLocalized : Cocone F.stageFunctor where
  pt := s.pt
  ι := { app a := toEnrichedLocalization i _ ≫ s.ι.app a
         naturality a b f := by
          erw [Category.comp_id]
          erw [stageFunctor_map,
            ← toEnrichedLocalization_localizedStageMap_assoc, ← localizedStageFunctor_map (f := f),
            s.w f]
          rfl }

variable (hψ : ∀ w, F.rank ((ψ w).obj arrowSource) ≤ F.rank ((ψ w).obj arrowTarget))

/-- The functor `C[W⁻¹] ⟶ s.pt` out of the colimit. -/
def localizedDesc : enrichedLocalization i ψ ⟶ s.pt :=
  enrichedLocalizationDesc (desc (stageCoconeOfLocalized s))
    (fun w ↦ enrichedLocalizationCell i (F.stageFamily ψ _) ⟨w, memStage_rank_target hψ w⟩ ≫
      s.ι.app _) fun w ↦ by
      erw [enrichedLocalizationCell_condition_assoc, ← stageFamily_stageι_assoc F ψ _
        ⟨w, memStage_rank_target hψ w⟩, stageι_desc]
      rfl

omit [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] in
theorem toEnrichedLocalization_localizedDesc :
    toEnrichedLocalization i ψ ≫ localizedDesc s hψ = desc (stageCoconeOfLocalized s) :=
  toEnrichedLocalization_desc _ _ _

omit [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] in
theorem enrichedLocalizationCell_localizedDesc (w : W) :
    enrichedLocalizationCell i ψ w ≫ localizedDesc s hψ =
      enrichedLocalizationCell i (F.stageFamily ψ _) ⟨w, memStage_rank_target hψ w⟩ ≫
        s.ι.app _ :=
  enrichedLocalizationCell_desc _ _ _ w

variable (F i ψ) in
/-- HTT Remark A.3.5.8: `C[W⁻¹]` is the colimit of the diagram `χ_W`, provided every member
of the family lies in the stage of its target. -/
def isColimitLocalizedCocone : IsColimit (F.localizedCocone i ψ) where
  desc s := localizedDesc s hψ
  fac s a := by
    refine enrichedLocalization_hom_ext ?_ fun w ↦ ?_
    · change toEnrichedLocalization i _ ≫ F.localizedStageLeg i ψ a ≫ _ = _
      erw [toEnrichedLocalization_localizedStageLeg_assoc, toEnrichedLocalization_localizedDesc,
        stageι_desc]
      rfl
    · change enrichedLocalizationCell i _ w ≫ F.localizedStageLeg i ψ a ≫ _ = _
      have hle : F.rank ((ψ w.1).obj arrowTarget) ≤ a := w.2 _
      erw [enrichedLocalizationCell_localizedStageLeg_assoc,
        enrichedLocalizationCell_localizedDesc, ← s.w (homOfLE hle), localizedStageFunctor_map,
        enrichedLocalizationCell_localizedStageMap_assoc]
  uniq s m hm := by
    refine enrichedLocalization_hom_ext ?_ fun w ↦ ?_
    · erw [toEnrichedLocalization_localizedDesc]
      refine desc_uniq (stageCoconeOfLocalized s) _ fun a ↦ ?_
      change F.stageι a ≫ toEnrichedLocalization i ψ ≫ m = toEnrichedLocalization i _ ≫ s.ι.app a
      erw [← hm a, ← toEnrichedLocalization_localizedStageLeg_assoc]
      rfl
    · erw [enrichedLocalizationCell_localizedDesc, ← hm,
        ← enrichedLocalizationCell_localizedStageLeg_assoc (F := F) (i := i) (ψ := ψ)
          (w := ⟨w, memStage_rank_target hψ w⟩)]
      rfl

variable (F i ψ) in
/-- HTT Remark A.3.5.8 when the unit of `V` admits no map to an initial object: `C[W⁻¹]` is the
colimit of the diagram `χ_W`, for every family. -/
def isColimitLocalizedCoconeOfUnit (hUnit : ∀ X : V, IsInitial X → IsEmpty (𝟙_ V ⟶ X)) :
    IsColimit (F.localizedCocone i ψ) :=
  F.isColimitLocalizedCocone i ψ fun w ↦ F.rank_source_le_rank_target hUnit (ψ w)

end Localization

end EnrichedFiltration

end

end HigherToposTheory.EnrichedModel
