module

public import HigherToposTheory.Chapter1.CellTreeSaturation

/-!
# Colimit comparison for a refinement of cell-tree dependencies

The comparison step of [HTT A.1.5.7, part (4)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=819)
(April 2017, printed pp. 801–802). A thinner order keeps the vertices and
may remove relations. When the comparison at every vertex is a pushout
from the refined to the original latching colimit, it induces an isomorphism
on the actual colimits over each original lower set.
-/

public section

open CategoryTheory Limits

universe w v u

namespace HigherToposTheory.CellTree

variable {A R : Type w} [PartialOrder A] [PartialOrder R]
  {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w,w} C]
  (e : R ↪ A) (he : Monotone e) (F : A ⥤ C) (G : R ⥤ C)
  (η : G ⟶ he.functor ⋙ F)

/-- The actual colimit comparison induced by the vertex comparison on a restriction. -/
noncomputable abbrev refinementCocone {U : Set R} {V : Set A}
    (h : ∀ r ∈ U, e r ∈ V) : Cocone (restrict G U) where
  pt := colimit (restrict F V)
  ι :=
    { app := fun r ↦ η.app r.val ≫ colimit.ι (restrict F V) ⟨e r.val, h r.val r.property⟩
      naturality := by
        intro r s f
        change G.map (homOfLE (leOfHom f)) ≫
            η.app s.val ≫ colimit.ι (restrict F V) ⟨e s.val, h s.val s.property⟩ =
          (η.app r.val ≫ colimit.ι (restrict F V) ⟨e r.val, h r.val r.property⟩) ≫ 𝟙 _
        rw [Category.comp_id, ← Category.assoc, η.naturality, Category.assoc]
        exact congrArg (η.app r.val ≫ ·)
          (colimit.w (restrict F V) (homOfLE (he (leOfHom f)) :
            (⟨e r.val, h r.val r.property⟩ : V) ⟶ ⟨e s.val, h s.val s.property⟩)) }

/-- The map induced by the actual comparison on the two strict predecessor sets. -/
noncomputable def refinementLatchingMap (r : R) :
    colimit (restrict G (Set.Iio r)) ⟶ colimit (restrict F (Set.Iio (e r))) :=
  colimit.desc _ (refinementCocone e he F G η (fun _ (hs : _ ∈ Set.Iio r) ↦
    lt_of_le_of_ne (he hs.le) (fun h ↦ hs.ne (e.injective h))))

/-- The latching comparison acts on each colimit leg by the given vertex comparison. -/
@[reassoc (attr := simp)]
theorem ι_refinementLatchingMap (r : R) (b : Set.Iio r) :
    colimit.ι (restrict G (Set.Iio r)) b ≫ refinementLatchingMap e he F G η r =
      η.app b.val ≫ colimit.ι (restrict F (Set.Iio (e r)))
        ⟨e b.val, lt_of_le_of_ne (he b.property.le) (fun h ↦ b.property.ne (e.injective h))⟩ := by
  unfold refinementLatchingMap
  exact colimit.ι_desc _ _

private structure Legs {B : Set A} (s : Cocone (restrict G (e ⁻¹' B)))
    (D : Set A) (hD : D ⊆ B) where
  app (a : A) (ha : a ∈ D) : F.obj a ⟶ s.pt
  naturality {a b : A} (hab : a ≤ b) (ha : a ∈ D) (hb : b ∈ D) :
    F.map (homOfLE hab) ≫ app b hb = app a ha
  agrees (r : R) (hr : e r ∈ D) :
    η.app r ≫ app (e r) hr = s.ι.app ⟨r, hD hr⟩

private def Legs.shrink {B D E : Set A} {hD : D ⊆ B} {hE : E ⊆ B}
    {s : Cocone (restrict G (e ⁻¹' B))}
    (l : Legs e he F G η s E hE) (hDE : D ⊆ E) : Legs e he F G η s D hD where
  app a ha := l.app a (hDE ha)
  naturality h ha hb := l.naturality h (hDE ha) (hDE hb)
  agrees r hr := l.agrees r (hDE hr)

private abbrev Legs.cocone {B D : Set A} {hD : D ⊆ B}
    {s : Cocone (restrict G (e ⁻¹' B))} (l : Legs e he F G η s D hD) :
    Cocone (restrict F D) where
  pt := s.pt
  ι :=
    { app := fun a ↦ l.app a.val a.property
      naturality := fun a b f ↦ by
        change F.map (homOfLE (leOfHom f)) ≫ l.app b.val b.property =
          l.app a.val a.property ≫ 𝟙 _
        simpa only [Category.comp_id] using l.naturality (leOfHom f) a.property b.property }

variable
  (hP : ∀ r, IsPushout (latchingMap G r) (refinementLatchingMap e he F G η r)
    (η.app r) (latchingMap F (e r)))

include hP in
private theorem Legs.app_eq [WellFoundedLT A] {B D : Set A} {hD : D ⊆ B}
    (hLower : IsLowerSet D) (hRange : D ⊆ Set.range e) {s : Cocone (restrict G (e ⁻¹' B))}
    (l l' : Legs e he F G η s D hD) (a : A) (ha : a ∈ D) :
    l.app a ha = l'.app a ha := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    obtain ⟨r, rfl⟩ := hRange ha
    apply (hP r).hom_ext
    · exact (l.agrees r ha).trans (l'.agrees r ha).symm
    · apply colimit.hom_ext
      intro b
      rw [ι_latchingMap_assoc, ι_latchingMap_assoc,
        l.naturality b.property.le (hLower b.property.le ha) ha,
        l'.naturality b.property.le (hLower b.property.le ha) ha]
      exact ih b.val b.property (hLower b.property.le ha)

/-- Extend compatible test cocone legs across one maximal vertex. -/
private noncomputable def Legs.adjoin {B : Set A}
    (hB : IsLowerSet B) {s : Cocone (restrict G (e ⁻¹' B))}
    (r : R) (ha : e r ∈ B)
    (l : Legs e he F G η s (Set.Iio (e r)) (fun _ hb ↦ hB hb.le ha)) :
    Legs e he F G η s (Set.Iic (e r)) (fun _ hb ↦ hB hb ha) := by
  classical
  let d : colimit (restrict F (Set.Iio (e r))) ⟶ s.pt := colimit.desc _ l.cocone
  let t := s.ι.app ⟨r, ha⟩
  have comm : latchingMap G r ≫ t = refinementLatchingMap e he F G η r ≫ d := by
    apply colimit.hom_ext
    intro b
    have hb : e b.val < e r :=
      lt_of_le_of_ne (he b.property.le) (fun h ↦ b.property.ne (e.injective h))
    rw [ι_latchingMap_assoc, ← Category.assoc]
    change G.map (homOfLE b.property.le) ≫ t =
      (colimit.ι _ b ≫ refinementLatchingMap e he F G η r) ≫ d
    rw [ι_refinementLatchingMap, Category.assoc]
    dsimp only [d]
    rw [colimit.ι_desc]
    change G.map (homOfLE b.property.le) ≫ t =
      η.app b.val ≫ l.app (e b.val) hb
    rw [l.agrees]
    exact s.w (homOfLE b.property.le :
      (⟨b.val, hB hb.le ha⟩ : e ⁻¹' B) ⟶ ⟨r, ha⟩)
  let z := (hP r).desc t d comm
  have hzRight : η.app r ≫ z = t := (hP r).inl_desc _ _ _
  have hzLeft : latchingMap F (e r) ≫ z = d := (hP r).inr_desc _ _ _
  let app (a : A) (h : a ≤ e r) : F.obj a ⟶ s.pt :=
    if eq : a = e r then eqToHom (congrArg F.obj eq) ≫ z
    else l.app a (lt_of_le_of_ne h eq)
  have app_top : app (e r) le_rfl = z := by simp [app]
  have app_lt (a : A) (h : a < e r) : app a h.le = l.app a h := by
    simp [app, h.ne]
  refine ⟨app, ?_, ?_⟩
  · intro a b hab ha hb
    rcases eq_or_lt_of_le hb with h | h
    · subst b
      rw [app_top]
      rcases eq_or_lt_of_le hab with h | h
      · subst a
        rw [app_top]
        simp
      · rw [app_lt _ h, ← ι_latchingMap F (e r) ⟨a, h⟩, Category.assoc, hzLeft]
        dsimp only [d]
        rw [colimit.ι_desc]
    · rw [app_lt _ h, app_lt _ (lt_of_le_of_lt hab h)]
      exact l.naturality hab _ _
  · intro b hb
    rcases eq_or_lt_of_le hb with h | h
    · have : b = r := e.injective h
      subst b
      rw [app_top]
      exact hzRight
    · rw [app_lt _ h]
      exact l.agrees b h

private noncomputable def Legs.glue [WellFoundedLT A] {B D : Set A} {hD : D ⊆ B}
    (hLower : IsLowerSet D) (hRange : D ⊆ Set.range e) {s : Cocone (restrict G (e ⁻¹' B))}
    (l : ∀ (a : A) (ha : a ∈ D), Legs e he F G η s (Set.Iic a) (fun _ h ↦ hD (hLower h ha))) :
    Legs e he F G η s D hD where
  app a ha := (l a ha).app a le_rfl
  naturality := by
    intro a b hab ha hb
    rw [(l b hb).naturality hab hab le_rfl]
    exact Legs.app_eq e he F G η hP (IsLowerSet.Iic a)
      (fun _ h ↦ hRange (hLower h ha))
      ((l b hb).shrink _ _ _ _ _ (fun x (h : x ∈ Set.Iic a) ↦ h.trans hab)) (l a ha) a le_rfl
  agrees r hr := (l (e r) hr).agrees r le_rfl

include hP in
private theorem Legs.exists_for_lower [WellFoundedLT A] {B : Set A}
    (hB : IsLowerSet B) (hRange : B ⊆ Set.range e) (s : Cocone (restrict G (e ⁻¹' B))) :
    Nonempty (Legs e he F G η s B Set.Subset.rfl) := by
  have principal (a : A) (ha : a ∈ B) :
      Nonempty (Legs e he F G η s (Set.Iic a) (fun _ h ↦ hB h ha)) := by
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      obtain ⟨r, rfl⟩ := hRange ha
      let l : Legs e he F G η s (Set.Iio (e r)) (fun _ h ↦ hB h.le ha) :=
        Legs.glue e he F G η hP (IsLowerSet.Iio (e r))
          (fun _ h ↦ hRange (hB h.le ha)) fun b hb ↦
          (ih b hb (hB hb.le ha)).some
      exact ⟨Legs.adjoin e he F G η hP hB r ha l⟩
  exact ⟨Legs.glue e he F G η hP hB hRange (fun a ha ↦ (principal a ha).some)⟩

/-- Pushout comparisons on the actual latching squares induce a colimit
isomorphism over every original lower set of a well-founded order. -/
noncomputable def isColimit_refinementCocone [WellFoundedLT A] {B : Set A}
    (hB : IsLowerSet B) (hRange : B ⊆ Set.range e) :
    IsColimit (refinementCocone e he F G η
      (fun r (hr : r ∈ e ⁻¹' B) ↦ show e r ∈ B from hr)) := by
  classical
  let chooseLegs (s : Cocone (restrict G (e ⁻¹' B))) :=
    (Legs.exists_for_lower e he F G η hP hB hRange s).some
  refine IsColimit.mk (fun s ↦ colimit.desc _ (chooseLegs s).cocone) ?_ ?_
  · intro s r
    change (η.app r.val ≫ colimit.ι (restrict F B) ⟨e r.val, r.property⟩) ≫ _ = _
    rw [Category.assoc, colimit.ι_desc]
    exact (chooseLegs s).agrees r.val r.property
  · intro s f hf
    apply colimit.hom_ext
    intro a
    rw [colimit.ι_desc]
    let l : Legs e he F G η s B Set.Subset.rfl :=
      { app := fun b hb ↦ colimit.ι (restrict F B) ⟨b, hb⟩ ≫ f
        naturality := fun hab ha hb ↦ by
          exact colimit.w_assoc (restrict F B)
            (homOfLE hab : (⟨_, ha⟩ : B) ⟶ ⟨_, hb⟩) f
        agrees := fun r hr ↦ by
          rw [← Category.assoc]
          exact hf ⟨r, hr⟩ }
    exact Legs.app_eq e he F G η hP hB hRange l (chooseLegs s) a.val a.property

/-- The isomorphism over a lower set has the actual comparison as its forward map. -/
noncomputable def refinementColimitIso [WellFoundedLT A] {B : Set A} (hB : IsLowerSet B) (hRange : B ⊆ Set.range e) :
    colimit (restrict G (e ⁻¹' B)) ≅ colimit (restrict F B) :=
  (colimit.isColimit _).coconePointUniqueUpToIso (isColimit_refinementCocone e he F G η hP hB hRange)

/-- The forward isomorphism is the colimit map of the specified comparison. -/
theorem refinementColimitIso_hom [WellFoundedLT A] {B : Set A} (hB : IsLowerSet B) (hRange : B ⊆ Set.range e) :
    (refinementColimitIso e he F G η hP hB hRange).hom =
      colimit.desc _ (refinementCocone e he F G η
        (fun r (hr : r ∈ e ⁻¹' B) ↦ show e r ∈ B from hr)) := by
  unfold refinementColimitIso
  rfl


section Equiv

variable {A R : Type w} [PartialOrder A] [PartialOrder R]
  {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w,w} C]
  (e : R ≃ A) (he : Monotone e) (F : A ⥤ C) (G : R ⥤ C)
  (η : G ⟶ he.functor ⋙ F)

/-- The actual colimit comparison for a refinement on the same vertices. -/
noncomputable abbrev thinningCocone {U : Set R} {V : Set A}
    (h : ∀ r ∈ U, e r ∈ V) : Cocone (restrict G U) :=
  refinementCocone e.toEmbedding he F G η h

/-- The actual latching comparison for a refinement on the same vertices. -/
noncomputable abbrev thinningLatchingMap (r : R) :=
  refinementLatchingMap e.toEmbedding he F G η r

/-- The latching comparison acts on each leg by the vertex comparison. -/
@[reassoc (attr := simp)]
theorem ι_thinningLatchingMap (r : R) (b : Set.Iio r) :
    colimit.ι (restrict G (Set.Iio r)) b ≫ thinningLatchingMap e he F G η r =
      η.app b.val ≫ colimit.ι (restrict F (Set.Iio (e r)))
        ⟨e b.val, lt_of_le_of_ne (he b.property.le) (fun h ↦ b.property.ne (e.injective h))⟩ :=
  ι_refinementLatchingMap e.toEmbedding he F G η r b

variable
  (hP : ∀ r, IsPushout (latchingMap G r) (thinningLatchingMap e he F G η r)
    (η.app r) (latchingMap F (e r)))

/-- The actual comparison cocone over an original lower set is colimiting. -/
noncomputable abbrev isColimit_thinningCocone [WellFoundedLT A] {B : Set A}
    (hB : IsLowerSet B) :=
  isColimit_refinementCocone e.toEmbedding he F G η hP hB (fun a _ ↦ e.surjective a)

/-- The canonical colimit isomorphism over an original lower set. -/
noncomputable abbrev thinningColimitIso [WellFoundedLT A] {B : Set A} (hB : IsLowerSet B) :=
  refinementColimitIso e.toEmbedding he F G η hP hB (fun a _ ↦ e.surjective a)

/-- The forward isomorphism is the colimit map of the specified comparison. -/
theorem thinningColimitIso_hom [WellFoundedLT A] {B : Set A} (hB : IsLowerSet B) :
    (thinningColimitIso e he F G η hP hB).hom =
      colimit.desc _ (thinningCocone e he F G η
        (fun r (hr : r ∈ e ⁻¹' B) ↦ show e r ∈ B from hr)) :=
  refinementColimitIso_hom e.toEmbedding he F G η hP hB (fun a _ ↦ e.surjective a)

end Equiv

end HigherToposTheory.CellTree
