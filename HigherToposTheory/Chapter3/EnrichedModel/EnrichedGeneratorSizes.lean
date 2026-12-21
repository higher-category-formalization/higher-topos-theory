module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedColimitUniversal
public import Mathlib.Logic.Equiv.Option

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open HigherToposTheory.EnrichedModel.FilteredRepresentatives HigherToposTheory.EnrichedModel.FilteredEnrichedColimits
open HigherToposTheory.EnrichedModel.WalkingArrow (Obj)

namespace HigherToposTheory.EnrichedModel

noncomputable section
universe w u
attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {J : Type w} [SmallCategory J] [IsFiltered J]
  (F : J ⥤ EnrichedCat.{w,u,w} V) [HasColimitsOfSize.{w,w} V]

def pairTail {j : J} {x y : FilteredEnrichedColimits.Obj F} {a b : F.obj j}
    (ha : objι F j a = x) (hb : objι F j b = y) : Under j ⥤ V :=
  tail (pairRep F j a b ha hb) ⋙ homStages F (pair x y) ⟨false⟩ ⟨true⟩

def pairTailCocone {j : J} {x y : FilteredEnrichedColimits.Obj F} {a b : F.obj j}
    (ha : objι F j a = x) (hb : objι F j b = y) : Cocone (pairTail F ha hb) :=
  (colimit.cocone _).whisker (tail (pairRep F j a b ha hb))

def isColimitPairTail {j : J} {x y : FilteredEnrichedColimits.Obj F} {a b : F.obj j}
    (ha : objι F j a = x) (hb : objι F j b = y) : IsColimit (pairTailCocone F ha hb) := by
  have := tail_final (pairRep F j a b ha hb)
  exact (Functor.Final.isColimitWhiskerEquiv (tail (pairRep F j a b ha hb)) _).2 (colimit.isColimit _)

set_option backward.isDefEq.respectTransparency false in
omit [IsFiltered J] in
theorem pairTailLeg {j : J} {x y : FilteredEnrichedColimits.Obj F} {a b : F.obj j}
    (ha : objι F j a = x) (hb : objι F j b = y) (k : Under j) :
    (pairTailCocone F ha hb).ι.app k =
      homι F k.right ((F.map k.hom).obj a) ((F.map k.hom).obj b)
        ((leg_map (objDiagram F) k.hom a).trans ha) ((leg_map (objDiagram F) k.hom b).trans hb) := by
  have he : (tail (pairRep F j a b ha hb)).obj k =
      pairRep F k.right ((F.map k.hom).obj a) ((F.map k.hom).obj b)
        ((leg_map (objDiagram F) k.hom a).trans ha) ((leg_map (objDiagram F) k.hom b).trans hb) := by
    refine Functor.Elements.ext ((tail (pairRep F j a b ha hb)).obj k)
      (pairRep F k.right ((F.map k.hom).obj a) ((F.map k.hom).obj b) _ _) rfl ?_
    change (tupleFiber (objDiagram F) (pair x y)).map (𝟙 k.right) _ = _
    rw [CategoryTheory.Functor.map_id]
    apply Subtype.ext
    funext t
    rcases t with ⟨_ | _⟩ <;> rfl
  have h := colimit.w (homStages F (pair x y) ⟨false⟩ ⟨true⟩) (eqToHom he)
  rw [eqToHom_map] at h
  change 𝟙 _ ≫ homι F k.right _ _ _ _ = (pairTailCocone F ha hb).ι.app k at h
  exact h.symm.trans (Category.id_comp _)

omit [IsFiltered J] [HasColimitsOfSize.{w,w} V] in
theorem pairTail_map {j : J} {x y : FilteredEnrichedColimits.Obj F} {a b : F.obj j}
    (ha : objι F j a = x) (hb : objι F j b = y) {k l : Under j} (f : k ⟶ l)
    (ea : (F.map f.right).obj ((F.map k.hom).obj a) = (F.map l.hom).obj a)
    (eb : (F.map f.right).obj ((F.map k.hom).obj b) = (F.map l.hom).obj b) :
    (pairTail F ha hb).map f = mapHom (F.map f.right) ea eb := rfl

variable [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorLeft v)]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorRight v)]

omit [HasColimitsOfSize.{w,w} V]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorLeft v)]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorRight v)] in
theorem point_ext' {C : EnrichedCat.{w,u,w} V} {f g : point V ⟶ C}
    (h : f.obj PUnit.unit = g.obj PUnit.unit) : f = g := by
  refine EnrichedFunctor.ext V (fun ⟨⟩ ↦ h) ?_
  rintro ⟨⟩ ⟨⟩
  have hf := f.map_id PUnit.unit
  have hg := g.map_id PUnit.unit
  change 𝟙 _ ≫ f.map _ _ = _ at hf
  change 𝟙 _ ≫ g.map _ _ = _ at hg
  simp only [Category.id_comp] at hf hg
  rw [hf, hg]
  have he {x y : C} (e : x = y) : eId V x ≫ castHom e e = eId V y := by
    subst y
    exact Category.comp_id _
  exact he h

set_option backward.isDefEq.respectTransparency false in
def pointColimit :
    IsColimit ((coyoneda.obj (op (point V))).mapCocone (enrichedCocone F)) := by
  apply Types.FilteredColimit.isColimitOf'
  · intro f
    obtain ⟨j, a, e⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit (objDiagram F))
      (f.obj PUnit.unit)
    exact ⟨j, selectObject V a, point_ext' e.symm⟩
  · intro j f g h
    have he : objι F j (f.obj PUnit.unit) = objι F j (g.obj PUnit.unit) :=
      congrArg (fun k : point V ⟶ enrichedColimit F ↦ k.obj PUnit.unit) h
    obtain ⟨k, r, hr⟩ := (Types.FilteredColimit.isColimit_eq_iff'
      (colimit.isColimit (objDiagram F)) _ _).mp he
    exact ⟨k, r, point_ext' hr⟩

theorem point_isCardinalPresentable (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    IsCardinalPresentable (point.{w,w,u} V) κ where
  preservesColimitOfShape K _ _ := by
    have := isFiltered_of_isCardinalFiltered K κ
    exact ⟨fun {D} ↦ preservesColimit_of_preserves_colimit_cocone (enrichedIsColimit D)
      (pointColimit D)⟩

variable [HasInitial V]
  [∀ v : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft v)]
  [∀ v : V, PreservesColimit (Functor.empty.{0} V) (tensorRight v)]

set_option backward.isDefEq.respectTransparency false in
theorem walking_factors (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalFiltered J κ]
    (K : V) [IsCardinalPresentable K κ] (g : walkingArrow K ⟶ enrichedColimit F) :
    ∃ (j : J) (f : walkingArrow K ⟶ F.obj j), f ≫ stageLeg F j = g := by
  let x := g.obj Obj.source
  let y := g.obj Obj.target
  obtain ⟨j, v, hv⟩ := exists_tuple (objDiagram F) (pair x y)
  let a := v ⟨false⟩
  let b := v ⟨true⟩
  have ha : objι F j a = x := hv ⟨false⟩
  have hb : objι F j b = y := hv ⟨true⟩
  let t : K ⟶ hom F x y := g.map Obj.source Obj.target
  obtain ⟨l, f, hf⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ
    (isColimitPairTail F ha hb) t
  let p := (F.map l.hom).obj a
  let q := (F.map l.hom).obj b
  have hp := (leg_map (objDiagram F) l.hom a).trans ha
  have hq := (leg_map (objDiagram F) l.hom b).trans hb
  refine ⟨l.right, WalkingArrow.desc K p q f, WalkingArrow.ext K hp hq ?_⟩
  change (f ≫ homι F l.right p q rfl rfl) ≫ eqToHom _ = g.map Obj.source Obj.target
  change f ≫ (pairTailCocone F ha hb).ι.app l = _ at hf
  exact (Category.assoc _ _ _).trans ((congrArg (f ≫ ·)
    ((homι_transport F rfl rfl hp hq).trans (pairTailLeg F ha hb l).symm)).trans hf)

set_option backward.isDefEq.respectTransparency false in
private theorem walking_eventually_equal (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalFiltered J κ] (K : V) [IsCardinalPresentable K κ]
    {j : J} (f g : walkingArrow K ⟶ F.obj j) (e : f ≫ stageLeg F j = g ≫ stageLeg F j) :
    ∃ (l : J) (r : j ⟶ l), f ≫ F.map r = g ≫ F.map r := by
  let A := walkingArrow K
  let a (t : ULift.{w} Bool) : F.obj j := pair (f.obj Obj.source) (f.obj Obj.target) t
  let b (t : ULift.{w} Bool) : F.obj j := pair (g.obj Obj.source) (g.obj Obj.target) t
  have eobj (t : ULift.{w} Bool) : objι F j (a t) = objι F j (b t) := by
    rcases t with ⟨_ | _⟩
    · exact congrArg (fun h : A ⟶ enrichedColimit F ↦ h.obj Obj.source) e
    · exact congrArg (fun h : A ⟶ enrichedColimit F ↦ h.obj Obj.target) e
  obtain ⟨l, r, s, hs⟩ := joint_refinement (objDiagram F) a b eobj
  let k := IsFiltered.coeq r s
  let q := IsFiltered.coeqHom r s
  let R := r ≫ q
  have ep (t : ULift.{w} Bool) : (F.map R).obj (a t) = (F.map R).obj (b t) := by
    have h := congrArg (fun c ↦ (F.map q).obj c) (hs t)
    change (F.map q).obj ((F.map r).obj (a t)) = (F.map q).obj ((F.map s).obj (b t)) at h
    change (F.map (r ≫ q)).obj (a t) = (F.map (r ≫ q)).obj (b t)
    nth_rw 2 [IsFiltered.coeq_condition r s]
    rw [F.map_comp, F.map_comp]
    exact h
  let f' := f ≫ F.map R
  let g' := g ≫ F.map R
  let p := f'.obj Obj.source
  let q' := f'.obj Obj.target
  have es : g'.obj Obj.source = p := (ep ⟨false⟩).symm
  have et : g'.obj Obj.target = q' := (ep ⟨true⟩).symm
  have ee : f' ≫ stageLeg F k = g' ≫ stageLeg F k := by
    change (f ≫ F.map R) ≫ (enrichedCocone F).ι.app k =
      (g ≫ F.map R) ≫ (enrichedCocone F).ι.app k
    rwa [Category.assoc, Category.assoc, (enrichedCocone F).w R]
  let start : Under k := Under.mk (𝟙 k)
  let B := pairTailCocone F (a := p) (b := q') rfl rfl
  have hp : p = (F.map start.hom).obj p :=
    (congrArg (fun h : F.obj k ⟶ F.obj k ↦ h.obj p) (F.map_id k)).symm
  have hq : q' = (F.map start.hom).obj q' :=
    (congrArg (fun h : F.obj k ⟶ F.obj k ↦ h.obj q') (F.map_id k)).symm
  let h₁ : K ⟶ (pairTail F (a := p) (b := q') rfl rfl).obj start := mapHom f' hp hq
  let h₂ : K ⟶ (pairTail F (a := p) (b := q') rfl rfl).obj start :=
    mapHom g' (es.trans hp) (et.trans hq)
  have hh : h₁ ≫ B.ι.app start = h₂ ≫ B.ι.app start := by
    have ep' : (stageLeg F k).obj ((F.map start.hom).obj p) = objι F k p :=
      leg_map (objDiagram F) start.hom p
    have eq' : (stageLeg F k).obj ((F.map start.hom).obj q') = objι F k q' :=
      leg_map (objDiagram F) start.hom q'
    change h₁ ≫ (pairTailCocone F (a := p) (b := q') rfl rfl).ι.app start =
      h₂ ≫ (pairTailCocone F (a := p) (b := q') rfl rfl).ι.app start
    rw [pairTailLeg]
    have heq : homι F k ((F.map start.hom).obj p) ((F.map start.hom).obj q') ep' eq' =
        mapHom (stageLeg F k) ep' eq' :=
      (homι_transport F rfl rfl ep' eq').symm
    change h₁ ≫ homι F k ((F.map start.hom).obj p) ((F.map start.hom).obj q') ep' eq' =
      h₂ ≫ homι F k ((F.map start.hom).obj p) ((F.map start.hom).obj q') ep' eq'
    rw [heq]
    exact (mapHom_comp ee hp hq ep' eq'
      (congrArg (fun h : A ⟶ enrichedColimit F ↦ h.obj Obj.source) ee).symm
      (congrArg (fun h : A ⟶ enrichedColimit F ↦ h.obj Obj.target) ee).symm).trans
      ((mapHom_comp (rfl : g' ≫ stageLeg F k = _) (es.trans hp) (et.trans hq) ep' eq' _ _).symm)
  obtain ⟨m, t, ht⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ
    (isColimitPairTail F (a := p) (b := q') rfl rfl) h₁ h₂ hh
  have c (z : F.obj k) : (F.map t.right).obj ((F.map start.hom).obj z) = (F.map m.hom).obj z :=
    congrArg (fun h : F.obj k ⟶ F.obj m.right ↦ h.obj z)
      ((F.map_comp start.hom t.right).symm.trans (congrArg F.map (Under.w t)))
  rw [pairTail_map F rfl rfl t (c p) (c q')] at ht
  have em : f' ≫ F.map t.right = g' ≫ F.map t.right := by
    have hx : (f' ≫ F.map t.right).obj Obj.source = (g' ≫ F.map t.right).obj Obj.source :=
      congrArg (F.map t.right).obj es.symm
    have hy : (f' ≫ F.map t.right).obj Obj.target = (g' ≫ F.map t.right).obj Obj.target :=
      congrArg (F.map t.right).obj et.symm
    have epm : (g' ≫ F.map t.right).obj Obj.source = (F.map m.hom).obj p :=
      (congrArg (F.map t.right).obj (es.trans hp)).trans (c p)
    have eqm : (g' ≫ F.map t.right).obj Obj.target = (F.map m.hom).obj q' :=
      (congrArg (F.map t.right).obj (et.trans hq)).trans (c q')
    apply WalkingArrow.ext K hx hy
    have : IsIso (castHom epm eqm) := by
      unfold castHom
      infer_instance
    apply (cancel_mono (castHom epm eqm)).1
    change mapHom (f' ≫ F.map t.right) hx hy ≫ _ = _
    rw [mapHom_transport]
    have hf := mapHom_comp (rfl : f' ≫ F.map t.right = _) hp hq (c p) (c q')
      (hx.trans epm) (hy.trans eqm)
    have hg := mapHom_comp (rfl : g' ≫ F.map t.right = _) (es.trans hp) (et.trans hq) (c p) (c q') epm eqm
    exact hf.symm.trans (ht.trans hg)
  refine ⟨m.right, R ≫ t.right, ?_⟩
  rw [F.map_comp, ← Category.assoc, ← Category.assoc]
  exact em

set_option backward.isDefEq.respectTransparency false in
theorem walking_isCardinalPresentable (κ : Cardinal.{w}) [Fact κ.IsRegular] (K : V)
    [IsCardinalPresentable K κ] : IsCardinalPresentable (walkingArrow.{w,w,u} K) κ where
  preservesColimitOfShape L _ _ := by
    have := isFiltered_of_isCardinalFiltered L κ
    refine ⟨fun {D} ↦ preservesColimit_of_preserves_colimit_cocone (enrichedIsColimit D) ?_⟩
    apply Types.FilteredColimit.isColimitOf'
    · intro g
      obtain ⟨j, f, e⟩ := walking_factors D κ K g
      exact ⟨j, f, e.symm⟩
    · exact fun _ f g e ↦ walking_eventually_equal D κ K f g e

/-- Under the source tensor hypotheses, cocompleteness is the remaining input
for local presentability of the actual category of small enriched categories. -/
theorem isLocallyPresentable_enriched_iff_hasColimits [IsLocallyPresentable.{w} V] :
    IsLocallyPresentable.{w} (EnrichedCat.{w,u,w} V) ↔
      HasColimitsOfSize.{w,w} (EnrichedCat.{w,u,w} V) := by
  refine ⟨fun _ ↦ inferInstance, fun hc ↦ ?_⟩
  obtain ⟨κ, hκ, hV⟩ := IsLocallyPresentable.exists_cardinal.{w} V
  refine ⟨κ, hκ, (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator _ _).2 ?_⟩
  obtain ⟨P, hsmall, hstrong, hpresentable⟩ :=
    (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator V κ).1 hV
  have : Small.{w} (Option (Subtype P)) :=
    small_of_injective ((equivShrink.{w} (Subtype P)).optionCongr).injective
  refine ⟨ObjectProperty.ofObj (generatorFamily P), inferInstance,
    generatorFamily_isStrongGenerator hstrong, ?_⟩
  rintro _ ⟨_ | K⟩
  · exact point_isCardinalPresentable κ
  · have : IsCardinalPresentable K.val κ := hpresentable _ K.property
    exact walking_isCardinalPresentable κ K.val

end

end HigherToposTheory.EnrichedModel
