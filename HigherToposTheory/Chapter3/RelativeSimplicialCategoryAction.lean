module

public import HigherToposTheory.Chapter1.SimplicialCategoryDegreewise

public section

open CategoryTheory CategoryTheory.EnrichedCategory CartesianMonoidalCategory MonoidalCategory
  Opposite SSet
open scoped Simplicial MonoidalCategory

universe u v w

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

@[instance_reducible] private def enrichedDegreeCategory (C : Type v) [EnrichedCategory SSet.{u} C]
    (d : SimplexCategoryᵒᵖ) : Category.{u} C where
  Hom x y := (x ⟶[SSet.{u}] y).obj d
  id x := (eId SSet.{u} x).app d PUnit.unit
  comp {x y z} f g := (eComp SSet.{u} x y z).app d (f, g)
  id_comp {x y} f := congr($(e_id_comp SSet.{u} x y).app d f)
  comp_id {x y} f := congr($(e_comp_id SSet.{u} x y).app d f)
  assoc {w x y z} f g h := congr($(e_assoc SSet.{u} w x y z).app d ⟨f, g, h⟩)

private theorem degreeRestriction_comp {C : Type v} [EnrichedCategory SSet.{u} C]
    {d e : SimplexCategoryᵒᵖ} (k : d ⟶ e) {x y z : C}
    (f : (x ⟶[SSet.{u}] y).obj d) (g : (y ⟶[SSet.{u}] z).obj d) :
    let := enrichedDegreeCategory C d
    let a : x ⟶ z := f ≫ g
    let := enrichedDegreeCategory C e
    let f' : x ⟶ y := (x ⟶[SSet.{u}] y).map k f
    let g' : y ⟶ z := (y ⟶[SSet.{u}] z).map k g
    (x ⟶[SSet.{u}] z).map k a = f' ≫ g' :=
  ((eComp SSet.{u} x y z).naturality_apply k ⟨f, g⟩).symm

private theorem degreeMap_comp {C : Type v} {D : Type w}
    [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D] (F : EnrichedFunctor SSet.{u} C D)
    (d : SimplexCategoryᵒᵖ) {x y z : C}
    (f : (x ⟶[SSet.{u}] y).obj d) (g : (y ⟶[SSet.{u}] z).obj d) :
    let := enrichedDegreeCategory C d
    let a : x ⟶ z := f ≫ g
    let := enrichedDegreeCategory D d
    let f' : F.obj x ⟶ F.obj y := (F.map x y).app d f
    let g' : F.obj y ⟶ F.obj z := (F.map y z).app d g
    (F.map x z).app d a = f' ≫ g' :=
  congr($(F.map_comp x y z).app d ⟨f, g⟩)

variable {C : Type v} {D : Type w} [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]
  (F : EnrichedFunctor SSet.{u} C D) (P : C → D)
  (p : ∀ x, 𝟙_ SSet.{u} ⟶ (P x ⟶[SSet.{u}] F.obj x))

private def liftedHomInDegree (x y : C) (d : SimplexCategoryᵒᵖ) : Type u :=
  letI := enrichedDegreeCategory D d
  {a : (x ⟶[SSet.{u}] y).obj d × (P x ⟶[SSet.{u}] P y).obj d //
    let px : P x ⟶ F.obj x := (p x).app d PUnit.unit
    let py : P y ⟶ F.obj y := (p y).app d PUnit.unit
    let f : F.obj x ⟶ F.obj y := (F.map x y).app d a.1
    let g : P x ⟶ P y := a.2
    px ≫ f = g ≫ py}

/-- An original label Hom together with compatible lifted actions. -/
def relativeActionHom (x y : C) : SSet.{u} where
  obj := liftedHomInDegree F P p x y
  map {d e} k := ↾fun a ↦ ⟨⟨(x ⟶[SSet.{u}] y).map k a.val.1, (P x ⟶[SSet.{u}] P y).map k a.val.2⟩, by
    have h := congrArg (fun z ↦ ((P x ⟶[SSet.{u}] F.obj y).map k) z) a.property
    rw [degreeRestriction_comp, degreeRestriction_comp] at h
    have hx := (p x).naturality_apply k PUnit.unit
    have hy := (p y).naturality_apply k PUnit.unit
    have hf := (F.map x y).naturality_apply k a.val.1
    rw [← hx, ← hy, ← hf] at h
    exact h⟩
  map_id d := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    exact Prod.ext ((x ⟶[SSet.{u}] y).map_id_apply d a.val.1)
      ((P x ⟶[SSet.{u}] P y).map_id_apply d a.val.2)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    exact Prod.ext ((x ⟶[SSet.{u}] y).map_comp_apply f g a.val.1)
      ((P x ⟶[SSet.{u}] P y).map_comp_apply f g a.val.2)

/-- The original indexing objects with enriched arrows equipped with a lift
of their action through the prescribed maps of values. -/
@[expose] def RelativeSimplicialAction (_F : EnrichedFunctor SSet.{u} C D) (_P : C → D)
    (_p : ∀ x, 𝟙_ SSet.{u} ⟶ (_P x ⟶[SSet.{u}] _F.obj x)) := C

/-- The identity square at a chosen value. -/
def relativeActionId (x : C) : 𝟙_ SSet.{u} ⟶ relativeActionHom F P p x x where
  app d := ↾fun _ ↦
    letI := enrichedDegreeCategory D d
    ⟨⟨(eId SSet.{u} x).app d PUnit.unit, 𝟙 (P x)⟩, by
      have h : (F.map x x).app d ((eId SSet.{u} x).app d PUnit.unit) = 𝟙 (F.obj x) :=
        congrArg (fun z ↦ z.app d PUnit.unit) (F.map_id x)
      let px : P x ⟶ F.obj x := (p x).app d PUnit.unit
      change px ≫ (F.map x x).app d ((eId SSet.{u} x).app d PUnit.unit) = 𝟙 (P x) ≫ px
      rw [h, Category.id_comp, Category.comp_id]⟩
  naturality d e k := by
    apply ConcreteCategory.hom_ext
    rintro ⟨⟩
    apply Subtype.ext
    apply Prod.ext
    · change (eId SSet.{u} x).app e PUnit.unit = (x ⟶[SSet.{u}] x).map k ((eId SSet.{u} x).app d PUnit.unit)
      exact ((eId SSet.{u} x).naturality_apply k PUnit.unit)
    · change (eId SSet.{u} (P x)).app e PUnit.unit =
        (P x ⟶[SSet.{u}] P x).map k ((eId SSet.{u} (P x)).app d PUnit.unit)
      exact ((eId SSet.{u} (P x)).naturality_apply k PUnit.unit)

/-- Composition of compatible lifted actions. -/
def relativeActionComp (x y z : C) :
    relativeActionHom F P p x y ⊗ relativeActionHom F P p y z ⟶ relativeActionHom F P p x z where
  app d := ↾fun a ↦
    letI := enrichedDegreeCategory D d
    letI := enrichedDegreeCategory C d
    let s₁ : x ⟶ y := a.1.val.1
    let s₂ : y ⟶ z := a.2.val.1
    let t₁ : P x ⟶ P y := a.1.val.2
    let t₂ : P y ⟶ P z := a.2.val.2
    ⟨⟨s₁ ≫ s₂, t₁ ≫ t₂⟩, by
      let px : P x ⟶ F.obj x := (p x).app d PUnit.unit
      let py : P y ⟶ F.obj y := (p y).app d PUnit.unit
      let pz : P z ⟶ F.obj z := (p z).app d PUnit.unit
      let f₁ : F.obj x ⟶ F.obj y := (F.map x y).app d s₁
      let f₂ : F.obj y ⟶ F.obj z := (F.map y z).app d s₂
      have h : (F.map x z).app d (s₁ ≫ s₂) = f₁ ≫ f₂ := degreeMap_comp F d s₁ s₂
      have h₁ : px ≫ f₁ = t₁ ≫ py := a.1.property
      have h₂ : py ≫ f₂ = t₂ ≫ pz := a.2.property
      change px ≫ (F.map x z).app d (s₁ ≫ s₂) = (t₁ ≫ t₂) ≫ pz
      rw [h, ← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]⟩
  naturality d e k := by
    apply ConcreteCategory.hom_ext
    rintro ⟨a, b⟩
    apply Subtype.ext
    exact Prod.ext (degreeRestriction_comp k a.val.1 b.val.1).symm
      (degreeRestriction_comp k a.val.2 b.val.2).symm

/-- The enrichment with the actual lifted arrows and their componentwise
composition. -/
instance : EnrichedCategory SSet.{u} (RelativeSimplicialAction F P p) := by
  exact {
    Hom := fun x y ↦ relativeActionHom F P p x y
    id x := relativeActionId F P p x
    comp x y z := relativeActionComp F P p x y z
    id_comp x y := by
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      intro a
      apply Subtype.ext
      exact Prod.ext (@Category.id_comp C (enrichedDegreeCategory C d) x y a.val.1)
        (@Category.id_comp D (enrichedDegreeCategory D d) (P x) (P y) a.val.2)
    comp_id x y := by
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      intro a
      apply Subtype.ext
      exact Prod.ext (@Category.comp_id C (enrichedDegreeCategory C d) x y a.val.1)
        (@Category.comp_id D (enrichedDegreeCategory D d) (P x) (P y) a.val.2)
    assoc x y z w := by
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      rintro ⟨a, b, c⟩
      apply Subtype.ext
      exact Prod.ext (@Category.assoc C (enrichedDegreeCategory C d) x y z w a.val.1 b.val.1 c.val.1)
        (@Category.assoc D (enrichedDegreeCategory D d) (P x) (P y) (P z) (P w)
          a.val.2 b.val.2 c.val.2) }

/-- The arrow of the original labels underlying a lifted Hom. -/
def relativeActionHomLabel (x y : C) : relativeActionHom F P p x y ⟶ (x ⟶[SSet.{u}] y) where
  app _ := ↾fun a ↦ a.val.1
  naturality _ _ _ := rfl

/-- The lift on values underlying a lifted Hom. -/
def relativeActionHomValue (x y : C) :
    relativeActionHom F P p x y ⟶ (P x ⟶[SSet.{u}] P y) where
  app _ := ↾fun a ↦ a.val.2
  naturality _ _ _ := rfl

/-- Forget the lift of the action and retain the original arrow of labels. -/
@[expose] def relativeSimplicialActionProjection : EnrichedFunctor SSet.{u} (RelativeSimplicialAction F P p) C where
  obj x := x
  map x y := by
    exact relativeActionHomLabel F P p x y
  map_id _ := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro a
    with_unfolding_all rfl
  map_comp _ _ _ := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨a, b⟩
    with_unfolding_all rfl

/-- Retain the actual lifted action on the chosen values. -/
@[expose] def relativeSimplicialActionFunctor : EnrichedFunctor SSet.{u} (RelativeSimplicialAction F P p) D where
  obj x := P x
  map x y := by
    exact relativeActionHomValue F P p x y
  map_id _ := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro a
    with_unfolding_all rfl
  map_comp _ _ _ := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨a, b⟩
    with_unfolding_all rfl


/-- Precomposition with a specified point of an enriched Hom. -/
def enrichedPrecomposePoint {x y z : D} (q : 𝟙_ SSet.{u} ⟶ (x ⟶[SSet.{u}] y)) :
    (y ⟶[SSet.{u}] z) ⟶ (x ⟶[SSet.{u}] z) :=
  (λ_ _).inv ≫ q ▷ _ ≫ eComp SSet.{u} x y z

/-- Postcomposition with a specified point of an enriched Hom. -/
def enrichedPostcomposePoint {x y z : D} (q : 𝟙_ SSet.{u} ⟶ (y ⟶[SSet.{u}] z)) :
    (x ⟶[SSet.{u}] y) ⟶ (x ⟶[SSet.{u}] z) :=
  (ρ_ _).inv ≫ _ ◁ q ≫ eComp SSet.{u} x y z


open Limits in
/-- The relative Hom is the actual pullback that prescribes the arrow of
labels and imposes commutation of the lifted arrow with the specified
maps of values. -/
theorem isPullback_relativeActionHom (x y : C) :
    IsPullback (relativeActionHomLabel F P p x y) (relativeActionHomValue F P p x y)
      (F.map x y ≫ enrichedPrecomposePoint (p x)) (enrichedPostcomposePoint (p y)) := by
  let f := F.map x y ≫ enrichedPrecomposePoint (p x)
  let g := enrichedPostcomposePoint (p y) (x := P x)
  let a := relativeActionHomLabel F P p x y
  let b := relativeActionHomValue F P p x y
  change IsPullback a b f g
  have w : a ≫ f = b ≫ g := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro t
    exact t.property
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk _ (fun t ↦ ?_) ?_ ?_ ?_⟩⟩
  · exact {
      app d := ↾fun v ↦ ⟨⟨t.fst.app d v, t.snd.app d v⟩,
        ConcreteCategory.congr_hom (NatTrans.congr_app t.condition d) v⟩
      naturality d e k := by
        apply ConcreteCategory.hom_ext
        intro v
        apply Subtype.ext
        apply Prod.ext
        · change t.fst.app e (t.pt.map k v) = (x ⟶[SSet.{u}] y).map k (t.fst.app d v)
          exact t.fst.naturality_apply k v
        · change t.snd.app e (t.pt.map k v) = (P x ⟶[SSet.{u}] P y).map k (t.snd.app d v)
          exact t.snd.naturality_apply k v }
  · intro t
    rfl
  · intro t
    rfl
  · intro t l hl hr
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro v
    apply Subtype.ext
    apply Prod.ext
    · change (l ≫ a).app d v = t.fst.app d v
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hl d) v
    · change (l ≫ b).app d v = t.snd.app d v
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hr d) v

end

end HigherToposTheory
