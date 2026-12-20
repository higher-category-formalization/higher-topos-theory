module

public import Mathlib.CategoryTheory.Idempotents.FunctorCategories
public import Mathlib.CategoryTheory.Limits.IsLimit
public import Mathlib.CategoryTheory.Retract

/-!
# Colimits and comparison arrows of split idempotents

In the last step of [HTT Proposition A.1.5.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=827),
the stage idempotents form a natural idempotent in the undercategory of the root. A splitting
on the diagram and a splitting on its given colimit determine a colimit cocone on the images.
For each strict prefix the same construction makes its actual comparison to the split vertex
a retract of the original comparison, as used in HTT A.1.5.10.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace HigherToposTheory.SplitIdempotentColimits

variable {J K C : Type*} [Category* J] [Category* K] [Category* C]
variable {F G : J ⥤ C}

/-- In an idempotent-complete category a natural idempotent splits in the diagram category. -/
theorem exists_diagram_retract [IsIdempotentComplete C] (e : F ⟶ F) (he : e ≫ e = e) :
    ∃ (G : J ⥤ C) (d : Retract G F), d.r ≫ d.i = e := by
  obtain ⟨G, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split F e he
  exact ⟨G, ⟨i, r, hir⟩, hri⟩

/-- The endomorphism induced by `e` on the point of a specified colimit cocone. -/
def colimitEndomorphism {c : Cocone F} (hc : IsColimit c) (e : F ⟶ F) : c.pt ⟶ c.pt :=
  hc.desc ((Cocone.precompose e).obj c)

/-- The induced endomorphism acts on each original leg by the corresponding component. -/
@[reassoc]
theorem ι_colimitEndomorphism {c : Cocone F} (hc : IsColimit c) (e : F ⟶ F) (j : J) :
    c.ι.app j ≫ colimitEndomorphism hc e = e.app j ≫ c.ι.app j :=
  hc.fac ((Cocone.precompose e).obj c) j

/-- A natural idempotent induces an idempotent on the specified colimit. -/
theorem colimitEndomorphism_idempotent {c : Cocone F} (hc : IsColimit c)
    (e : F ⟶ F) (he : e ≫ e = e) :
    colimitEndomorphism hc e ≫ colimitEndomorphism hc e = colimitEndomorphism hc e := by
  apply hc.hom_ext
  intro j
  have hej : e.app j ≫ e.app j = e.app j := NatTrans.congr_app he j
  rw [← Category.assoc, ι_colimitEndomorphism, Category.assoc, ι_colimitEndomorphism,
    reassoc_of% hej]

/-- Substitute the retract diagram and the retract point in a cocone. -/
@[implicit_reducible]
def splitCocone (c : Cocone F) (d : Retract G F) {Y : C} (t : Retract Y c.pt) : Cocone G :=
  ((Cocone.precompose d.i).obj c).extend t.r

/-- The new legs are the original legs composed with the section and the retraction. -/
@[reassoc]
theorem splitCocone_ι_app (c : Cocone F) (d : Retract G F) {Y : C} (t : Retract Y c.pt) (j : J) :
    (splitCocone c d t).ι.app j = d.i.app j ≫ c.ι.app j ≫ t.r := by
  exact Category.assoc _ _ _

/-- The chosen splitting of the colimit idempotent is a colimit of the split diagram. -/
def isColimit_splitCocone {c : Cocone F} (hc : IsColimit c) (d : Retract G F)
    {Y : C} (t : Retract Y c.pt) (ht : t.r ≫ t.i = colimitEndomorphism hc (d.r ≫ d.i)) :
    IsColimit (splitCocone c d t) := by
  have hleg (j : J) : c.ι.app j ≫ t.r ≫ t.i = d.r.app j ≫ d.i.app j ≫ c.ι.app j := by
    rw [ht, ι_colimitEndomorphism, NatTrans.comp_app, Category.assoc]
  have hdesc (s : Cocone G) (j : J) :
      c.ι.app j ≫ hc.desc ((Cocone.precompose d.r).obj s) = d.r.app j ≫ s.ι.app j :=
    hc.fac _ j
  refine ⟨fun s ↦ t.i ≫ hc.desc ((Cocone.precompose d.r).obj s), ?_, ?_⟩
  · intro s j
    simp only [splitCocone_ι_app, Category.assoc, reassoc_of% (hleg j),
      Retract.retract_app_assoc, hdesc]
  · intro s m hm
    have h : t.r ≫ m = hc.desc ((Cocone.precompose d.r).obj s) := by
      apply hc.hom_ext
      intro j
      rw [hdesc, ← hm j]
      simp only [splitCocone_ι_app, Category.assoc, ← reassoc_of% (hleg j), t.retract_assoc]
    rw [← h, t.retract_assoc]

section Comparison

variable {c : Cocone F} (hc : IsColimit c) (s : Cocone F) (d : Retract G F)
variable {Y Z : C} (a : Retract Y c.pt) (b : Retract Z s.pt)

/-- Equivariance on the given cocone legs implies equivariance of the canonical comparison. -/
@[reassoc]
theorem comparison_equivariant
    (ha : a.r ≫ a.i = colimitEndomorphism hc (d.r ≫ d.i))
    (hb : ∀ j, (d.r ≫ d.i).app j ≫ s.ι.app j = s.ι.app j ≫ b.r ≫ b.i) :
    a.r ≫ a.i ≫ hc.desc s = hc.desc s ≫ b.r ≫ b.i := by
  apply hc.hom_ext
  intro j
  rw [← Category.assoc a.r, ha, ι_colimitEndomorphism_assoc, hc.fac, hc.fac_assoc, hb j]

variable (ha : a.r ≫ a.i = colimitEndomorphism hc (d.r ≫ d.i))
variable (s' : Cocone G) (b' : Retract s'.pt s.pt)

/-- The canonical comparison of the split cocones uses the original comparison and the two
splitting maps. -/
@[reassoc]
theorem splitComparison_eq
    (hι : ∀ j, s'.ι.app j = d.i.app j ≫ s.ι.app j ≫ b'.r) :
    (isColimit_splitCocone hc d a ha).desc s' = a.i ≫ hc.desc s ≫ b'.r := by
  apply (isColimit_splitCocone hc d a ha).hom_ext
  intro j
  rw [(isColimit_splitCocone hc d a ha).fac s' j, hι j]
  simp only [splitCocone_ι_app, Category.assoc]
  rw [← Category.assoc a.r, ha, ι_colimitEndomorphism_assoc, hc.fac_assoc, NatTrans.comp_app]
  simp only [Category.assoc, Retract.retract_app_assoc]

/-- The canonical comparison from the split colimit is a retract of the original comparison,
with sections and retractions given by the supplied splittings at the endpoints. -/
@[simps! i_left i_right r_left r_right]
def comparisonRetract
    (hι : ∀ j, s'.ι.app j = d.i.app j ≫ s.ι.app j ≫ b'.r)
    (hb : ∀ j, (d.r ≫ d.i).app j ≫ s.ι.app j = s.ι.app j ≫ b'.r ≫ b'.i) :
    RetractArrow ((isColimit_splitCocone hc d a ha).desc s') (hc.desc s) where
  i := Arrow.homMk a.i b'.i (show a.i ≫ hc.desc s =
      (isColimit_splitCocone hc d a ha).desc s' ≫ b'.i by
    simp only [splitComparison_eq hc s d a ha s' b' hι, Category.assoc,
      ← comparison_equivariant hc s d a b' ha hb,
      a.retract_assoc])
  r := Arrow.homMk a.r b'.r (show a.r ≫
      (isColimit_splitCocone hc d a ha).desc s' = hc.desc s ≫ b'.r by
    rw [splitComparison_eq hc s d a ha s' b' hι, comparison_equivariant_assoc hc s d a b' ha hb,
      b'.retract, Category.comp_id])
  retract := Arrow.hom_ext _ _ a.retract b'.retract

end Comparison

section Restriction

variable {E : K ⥤ J} (k : Cocone E) (d : Retract G F)

/-- The vertex cocone on a restricted diagram is equivariant by naturality. -/
theorem mapCocone_equivariant (j : K) :
    ((d.map ((Functor.whiskeringLeft K J C).obj E)).r ≫
      (d.map ((Functor.whiskeringLeft K J C).obj E)).i).app j ≫ (F.mapCocone k).ι.app j =
        (F.mapCocone k).ι.app j ≫ (d.app k.pt).r ≫ (d.app k.pt).i := by
  change (d.r.app (E.obj j) ≫ d.i.app (E.obj j)) ≫ F.map (k.ι.app j) =
    F.map (k.ι.app j) ≫ d.r.app k.pt ≫ d.i.app k.pt
  have w : F.map (k.ι.app j) ≫ (d.r.app k.pt ≫ d.i.app k.pt) =
      (d.r.app (E.obj j) ≫ d.i.app (E.obj j)) ≫ F.map (k.ι.app j) :=
    (d.r ≫ d.i).naturality _
  exact w.symm

/-- The split functor takes each index leg to the substituted leg at the split vertex. -/
theorem mapCocone_split_leg (j : K) :
    (G.mapCocone k).ι.app j = (d.map ((Functor.whiskeringLeft K J C).obj E)).i.app j ≫
      (F.mapCocone k).ι.app j ≫ (d.app k.pt).r := by
  change G.map (k.ι.app j) = d.i.app (E.obj j) ≫ F.map (k.ι.app j) ≫ d.r.app k.pt
  have w : G.map (k.ι.app j) ≫ d.i.app k.pt = d.i.app (E.obj j) ≫ F.map (k.ι.app j) :=
    d.i.naturality _
  rw [← Category.assoc, ← w, Category.assoc, d.retract_app]
  exact (Category.comp_id (G.map (k.ι.app j))).symm

/-- For a restriction, including a strict prefix, the comparison to the vertex in the split
diagram is a retract of the comparison obtained from the same index cocone in the original
diagram. -/
@[simps! i_left i_right r_left r_right]
def vertexComparisonRetract {c : Cocone (E ⋙ F)} (hc : IsColimit c) {Y : C}
    (a : Retract Y c.pt)
    (ha : a.r ≫ a.i = colimitEndomorphism hc
      ((d.map ((Functor.whiskeringLeft K J C).obj E)).r ≫
        (d.map ((Functor.whiskeringLeft K J C).obj E)).i)) :
    RetractArrow
      ((isColimit_splitCocone hc (d.map ((Functor.whiskeringLeft K J C).obj E)) a ha).desc
        (G.mapCocone k))
      (hc.desc (F.mapCocone k)) :=
  comparisonRetract hc (F.mapCocone k) (d.map ((Functor.whiskeringLeft K J C).obj E)) a ha
    (G.mapCocone k) (d.app k.pt) (mapCocone_split_leg k d) (mapCocone_equivariant k d)

end Restriction

end HigherToposTheory.SplitIdempotentColimits
