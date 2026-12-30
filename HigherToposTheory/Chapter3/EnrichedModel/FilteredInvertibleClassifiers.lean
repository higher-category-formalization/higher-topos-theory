module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedIsoColimits
public import HigherToposTheory.Chapter3.EnrichedModel.DerivedInversion

/-! # A designated invertible classifier in a filtered colimit -/

@[expose] public section

open CategoryTheory Limits ConcreteCategory MonoidalCategory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.EnrichedModel

universe w u

noncomputable section

attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [ModelCategory V]
  [(weakEquivalences V).IsMonoidal]

section PointedTail

variable [HasColimitsOfSize.{w, w} V]
  [∀ X : V, PreservesColimitsOfSize.{w, w} (tensorLeft X)]
  [∀ X : V, PreservesColimitsOfSize.{w, w} (tensorRight X)]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [(localizedPoints (𝟙_ V)).IsCardinalAccessible κ]
  {J : Type w} [SmallCategory J] [IsCardinalFiltered J κ]
  {D : J ⥤ Enr (V := V)} {c : Cocone D}

include κ in
/-- A prescribed forward class and a colimit inverse witness with that
forward class can be realized together at a later stage of the pointed
tail. The image of the entire witness is the chosen colimit witness. -/
theorem exists_isoWitness_at_stage_with_forward (hc : IsColimit c)
    (j : J) (p : (pairs (V := V)).obj (D.obj j)) (s : Under j)
    (x : forwardPoints.obj ((pointedTail (D := D) p).obj s))
    (z : isoWitnesses.obj (pointedTailCocone c p).pt)
    (hz : z.val.1 = forwardPoints.map ((pointedTailCocone c p).ι.app s) x) :
    ∃ (t : Under j) (m : s ⟶ t) (y : isoWitnesses.obj ((pointedTail (D := D) p).obj t)),
      y.val.1 = forwardPoints.map ((pointedTail (D := D) p).map m) x ∧
      isoWitnesses.map ((pointedTailCocone c p).ι.app t) y = z := by
  let : CategoryTheory.IsFiltered J := isFiltered_of_isCardinalFiltered J κ
  let : IsCardinalFiltered (Under j) κ := inferInstance
  let : CategoryTheory.IsFiltered (Under j) := isFiltered_of_isCardinalFiltered (Under j) κ
  let T := localizedPoints (𝟙_ V)
  let : PreservesColimitsOfShape (Under j) T :=
    T.preservesColimitsOfShape_of_isCardinalAccessible κ (Under j)
  let q := pointedTailCocone c p
  have hForward : IsColimit (forwardPoints.mapCocone q) :=
    isColimitOfPreserves T (pairHoms_colimit hc j p.1 p.2)
  have hIso := isoWitnesses_colimit (κ := κ) hc j p
  obtain ⟨k, y, hy⟩ := Types.jointly_surjective_of_isColimit hIso z
  have hy' : forwardPoints.map (q.ι.app k) y.val.1 = forwardPoints.map (q.ι.app s) x :=
    (congrArg (fun z : isoWitnesses.obj q.pt ↦ z.val.1) hy).trans hz
  obtain ⟨t, u, m, h⟩ := (Types.FilteredColimit.isColimit_eq_iff _ hForward).1 hy'
  exact ⟨t, m, isoWitnesses.map ((pointedTail p).map u) y, h,
    (colimitLeg_map isoWitnesses u y).trans hy⟩

variable [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]

open WalkingArrow (Obj)

private abbrev classifierPair {C : Enr (V := V)} (f : walkingArrow (𝟙_ V) ⟶ C) :
    (pairs (V := V)).obj C := (f.obj Obj.source, f.obj Obj.target)

private abbrev classifierPoint {C : Enr (V := V)} (f : walkingArrow (𝟙_ V) ⟶ C) :
    forwardPoints.obj (pairs.elementsMk C (classifierPair f)) :=
  hoHomEquiv C (f.obj Obj.source) (f.obj Obj.target) (localizedClassifiedEdge f)

set_option backward.isDefEq.respectTransparency false in
omit [HasColimitsOfSize.{w, w} V]
  [∀ X : V, PreservesColimitsOfSize.{w, w} (tensorLeft X)]
  [∀ X : V, PreservesColimitsOfSize.{w, w} (tensorRight X)] in
private theorem forwardPoints_map_classifier {C E : Enr (V := V)}
    (f : walkingArrow (𝟙_ V) ⟶ C) (F : C ⟶ E) (g : walkingArrow (𝟙_ V) ⟶ E)
    (hg : f ≫ F = g)
    (m : pairs.elementsMk C (classifierPair f) ⟶ pairs.elementsMk E (classifierPair g))
    (hm : m.hom = F) :
    forwardPoints.map m (classifierPoint f) = classifierPoint g := by
  subst g
  have hpair : m = onPair F (classifierPair f) (classifierPair (f ≫ F)) rfl :=
    Functor.Elements.hom_ext hm
  conv_lhs => rw [hpair]
  change _ = hoHomEquiv E _ _ (localizedClassifiedEdge (f ≫ F))
  rw [localizedClassifiedEdge_comp]
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id]
    using forwardPoints_map F (f.obj Obj.source) (f.obj Obj.target)
      ((f ≫ F).obj Obj.source) ((f ≫ F).obj Obj.target) rfl rfl (localizedClassifiedEdge f)

set_option maxHeartbeats 500000 in
include κ in
/-- An isomorphism whose forward arrow is the image of a specified classifier
is realized at a single later stage. Its forward arrow is still the image
of the specified strict classifier, and its inverse maps to the chosen
inverse in the colimit homotopy category. -/
theorem exists_localizedClassifierIso_at_stage (hc : IsColimit c)
    (j : J) (f : walkingArrow (𝟙_ V) ⟶ D.obj j)
    (e : toHo c.pt ((f ≫ c.ι.app j).obj Obj.source) ≅
      toHo c.pt ((f ≫ c.ι.app j).obj Obj.target))
    (he : e.hom = localizedClassifiedEdge (f ≫ c.ι.app j)) :
    let p : (pairs (V := V)).obj (D.obj j) := (f.obj Obj.source, f.obj Obj.target)
    ∃ (t : Under j) (y : isoWitnesses.obj ((pointedTail (D := D) p).obj t)),
      (localizedIsoEquiv (D.obj t.right) ((f ≫ D.map t.hom).obj Obj.source)
        ((f ≫ D.map t.hom).obj Obj.target) y).hom = localizedClassifiedEdge (f ≫ D.map t.hom) ∧
      isoWitnesses.map ((pointedTailCocone c p).ι.app t) y =
        (localizedIsoEquiv c.pt ((f ≫ c.ι.app j).obj Obj.source)
          ((f ≫ c.ι.app j).obj Obj.target)).symm e := by
  let p := classifierPair f
  let q := pointedTailCocone c p
  let s : Under j := Under.mk (𝟙 j)
  let x := classifierPoint (f ≫ D.map s.hom)
  let z := (localizedIsoEquiv c.pt ((f ≫ c.ι.app j).obj Obj.source)
    ((f ≫ c.ι.app j).obj Obj.target)).symm e
  have hq : forwardPoints.map (q.ι.app s) x = classifierPoint (f ≫ c.ι.app j) :=
    forwardPoints_map_classifier (f ≫ D.map s.hom) (c.ι.app s.right) (f ≫ c.ι.app j)
      (by rw [Category.assoc, c.w s.hom]) (q.ι.app s) rfl
  have hz : z.val.1 = forwardPoints.map (q.ι.app s) x := by
    change hoHomEquiv c.pt _ _ e.hom = _
    rw [he, hq]
    rfl
  obtain ⟨t, m, y, hy, hz'⟩ := exists_isoWitness_at_stage_with_forward (κ := κ) hc j p s x z hz
  have hy' : y.val.1 = classifierPoint (f ≫ D.map t.hom) :=
    hy.trans (forwardPoints_map_classifier (f ≫ D.map s.hom) (D.map m.right) (f ≫ D.map t.hom)
      (by rw [Category.assoc, ← D.map_comp, Under.w m]) ((pointedTail p).map m) rfl)
  refine ⟨t, y, ?_, hz'⟩
  change (hoHomEquiv (D.obj t.right) _ _).symm y.val.1 = localizedClassifiedEdge (f ≫ D.map t.hom)
  rw [hy']
  exact (hoHomEquiv (D.obj t.right) ((f ≫ D.map t.hom).obj Obj.source)
    ((f ≫ D.map t.hom).obj Obj.target)).symm_apply_apply (localizedClassifiedEdge (f ≫ D.map t.hom))

include κ in
/-- Invertibility of a designated classifier in the colimit is detected
after advancing along the original pointed tail. -/
theorem exists_invertibleClassifier_at_stage (hc : IsColimit c)
    (j : J) (f : walkingArrow (𝟙_ V) ⟶ D.obj j)
    [IsIso (localizedClassifiedEdge (f ≫ c.ι.app j))] :
    ∃ (k : J) (u : j ⟶ k), IsIso (localizedClassifiedEdge (f ≫ D.map u)) := by
  obtain ⟨t, y, hy, _⟩ := exists_localizedClassifierIso_at_stage (κ := κ) hc j f
    (asIso (localizedClassifiedEdge (f ≫ c.ι.app j))) rfl
  refine ⟨t.right, t.hom, ?_⟩
  rw [← hy]
  infer_instance

end PointedTail

end

end HigherToposTheory.EnrichedModel
