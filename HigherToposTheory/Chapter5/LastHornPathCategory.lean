module

public import HigherToposTheory.Chapter1.CoherentBoundaryPaths

/-!
# Ordinal path subcategory for the last horn

The converse proof of
[HTT Proposition 5.3.1.15, April 9, 2017, printed p. 385](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=403)
uses two restricted homs in the ordinal thickening. The hom from the first
to the penultimate vertex has a fixed earlier coordinate. The hom from
the first to the last vertex also admits omission of the penultimate vertex.

The construction of an enrichment from hom subcomplexes uses the
[Apache-2.0 horn thickening pattern of Tau Ceti](https://github.com/TauCetiProject/TauCeti/blob/38562b7210f11a7569af0bf99309755482b1108c/TauCeti/AlgebraicTopology/SimplicialNerve/HornThickening/Basic.lean)
from the pinned Shared library. The two exceptional homs and their
composition conditions are different for the last horn.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet
open scoped Classical Simplicial

universe u

namespace HigherToposTheory.LastHornPathCategory

noncomputable section

/-- The vertices of the ambient simplex of dimension `m+2`. -/
abbrev Vertex (m : ℕ) := ULift.{u} (Fin (m + 3))

/-- The final interior vertex of the ambient simplex. -/
abbrev penultimate (m : ℕ) : Vertex.{u} m := ULift.up (Fin.last (m + 1)).castSucc

private theorem penultimate_lt_top (m : ℕ) : penultimate.{u} m < ⊤ :=
  Fin.castSucc_lt_last _

private theorem bot_lt_penultimate (m : ℕ) : (⊥ : Vertex.{u} m) < penultimate m := by
  change 0 < m + 1
  omega

/-- The actual hom simplicial set in the ambient ordinal thickening. -/
abbrev ambientHom {m : ℕ} (x y : Vertex.{u} m) :=
  (SimplicialThickening.mk x ⟶[SSet.{u}] SimplicialThickening.mk y)

private def extremeHom (m : ℕ) : (ambientHom (⊥ : Vertex.{u} m) ⊤).Subcomplex where
  obj _ := {s | (∃ k, (⊥ : Vertex.{u} m) < k ∧ k < penultimate m ∧
      (k ∉ (s.obj (Fin.last _)).I ∨ k ∈ (s.obj 0).I)) ∨
    penultimate m ∉ (s.obj (Fin.last _)).I}
  map _ s hs := by
    rcases hs with ⟨k, hl, hu, hn | hh⟩ | hlast
    · exact Or.inl ⟨k, hl, hu, Or.inl fun h ↦
        hn (SimplicialThickening.monotone_chain s (Fin.le_last _) h)⟩
    · exact Or.inl ⟨k, hl, hu, Or.inr
        (SimplicialThickening.monotone_chain s (Fin.zero_le _) hh)⟩
    · exact Or.inr fun h ↦ hlast (SimplicialThickening.monotone_chain s (Fin.le_last _) h)

/-- The simplicial hom subcomplexes of the last-horn ordinal path subcategory. -/
def pathHom {m : ℕ} (x y : Vertex.{u} m) : (ambientHom x y).Subcomplex :=
  if x = ⊥ ∧ y = penultimate m then
    TauCeti.hornPaths x y ⊥
  else if h' : x = ⊥ ∧ y = ⊤ then
    h'.1.symm ▸ h'.2.symm ▸ extremeHom m
  else ⊤

/-- At the first and penultimate vertices, a path chain has some earlier
interior coordinate fixed throughout. -/
theorem mem_pathHom_penultimate_iff (m : ℕ) {q : SimplexCategoryᵒᵖ}
    (s : (ambientHom (⊥ : Vertex.{u} m) (penultimate m)).obj q) :
    s ∈ (pathHom ⊥ (penultimate m)).obj q ↔
      ∃ k, (⊥ : Vertex.{u} m) < k ∧ k < penultimate m ∧
        (k ∉ (s.obj (Fin.last _)).I ∨ k ∈ (s.obj 0).I) := by
  rw [pathHom, ite_eq_left ⟨rfl, rfl⟩, TauCeti.mem_hornPaths_iff]
  constructor
  · rintro (⟨k, hl, hu, _, hn⟩ | ⟨k, hl, hu, hh⟩)
    · exact ⟨k, hl, hu, Or.inl hn⟩
    · exact ⟨k, hl, hu, Or.inr hh⟩
  · rintro ⟨k, hl, hu, hn | hh⟩
    · exact Or.inl ⟨k, hl, hu, hl.ne', hn⟩
    · exact Or.inr ⟨k, hl, hu, hh⟩

/-- At the extreme vertices, a chain either has an earlier fixed coordinate
or omits the penultimate vertex. -/
theorem mem_pathHom_extreme_iff (m : ℕ) {q : SimplexCategoryᵒᵖ}
    (s : (ambientHom (⊥ : Vertex.{u} m) ⊤).obj q) :
    s ∈ (pathHom (⊥ : Vertex.{u} m) ⊤).obj q ↔
      (∃ k, (⊥ : Vertex.{u} m) < k ∧ k < penultimate m ∧
        (k ∉ (s.obj (Fin.last _)).I ∨ k ∈ (s.obj 0).I)) ∨
      penultimate m ∉ (s.obj (Fin.last _)).I := by
  rw [pathHom, ite_eq_right (fun h ↦ (penultimate_lt_top m).ne h.2.symm), dite_eq_left ⟨rfl, rfl⟩]
  rfl

/-- All other homs of the ordinal path subcategory are unrestricted. -/
theorem pathHom_eq_top {m : ℕ} {x y : Vertex.{u} m}
    (h : ¬(x = ⊥ ∧ y = penultimate m)) (h' : ¬(x = ⊥ ∧ y = ⊤)) :
    pathHom x y = ⊤ := by rw [pathHom, ite_eq_right h, dite_eq_right h']

private abbrev compose {m : ℕ} {x y z : Vertex.{u} m} {q : SimplexCategoryᵒᵖ}
    (s : (ambientHom x y).obj q) (t : (ambientHom y z).obj q) :=
  (eComp SSet.{u} (SimplicialThickening.mk x) (.mk y) (.mk z)).app q (s, t)

private theorem endpoints_le {m : ℕ} {x y : Vertex.{u} m} {q : SimplexCategoryᵒᵖ}
    (s : (ambientHom x y).obj q) : x ≤ y :=
  (s.obj 0).left_le _ (s.obj 0).right

private theorem compose_self_left {m : ℕ} {x y : Vertex.{u} m} {q : SimplexCategoryᵒᵖ}
    (s : (ambientHom x x).obj q) (t : (ambientHom x y).obj q) : compose s t = t := by
  refine ComposableArrows.ext (fun i ↦ SimplicialThickening.Path.ext ?_) (by intros; rfl)
  change (s.obj i).I ∪ (t.obj i).I = (t.obj i).I
  apply Set.union_eq_right.mpr
  intro k hk
  have e : k = x := le_antisymm ((s.obj i).le_right _ hk) ((s.obj i).left_le _ hk)
  exact e.symm ▸ (t.obj i).left

private theorem compose_self_right {m : ℕ} {x y : Vertex.{u} m} {q : SimplexCategoryᵒᵖ}
    (s : (ambientHom x y).obj q) (t : (ambientHom y y).obj q) : compose s t = s := by
  refine ComposableArrows.ext (fun i ↦ SimplicialThickening.Path.ext ?_) (by intros; rfl)
  change (s.obj i).I ∪ (t.obj i).I = (s.obj i).I
  apply Set.union_eq_left.mpr
  intro k hk
  have e : k = y := le_antisymm ((t.obj i).le_right _ hk) ((t.obj i).left_le _ hk)
  exact e.symm ▸ (s.obj i).right

private theorem lt_penultimate_of_lt_top {m : ℕ} {y : Vertex.{u} m}
    (ht : y < ⊤) (hp : y ≠ penultimate m) : y < penultimate m := by
  change y.down.val < m + 2 at ht
  have hn : y.down.val ≠ m + 1 := fun he ↦ hp (ULift.ext (Fin.ext he))
  change y.down.val < m + 1
  omega

/-- A genuine composite from the first vertex to the apex has an earlier fixed coordinate.
A composite through the penultimate vertex inherits that coordinate from the incoming
boundary path. -/
theorem extreme_comp_earlier (m : ℕ) {y : Vertex.{u} m} {q : SimplexCategoryᵒᵖ}
    (hy₀ : ⊥ < y) (hy₁ : y < ⊤)
    (s : (pathHom ⊥ y).toSSet.obj q) (t : (pathHom y ⊤).toSSet.obj q) :
    let w := (eComp SSet.{u} (SimplicialThickening.mk (⊥ : Vertex.{u} m)) (.mk y) (.mk ⊤)).app
      q (s.val, t.val)
    ∃ k, (⊥ : Vertex.{u} m) < k ∧ k < penultimate m ∧
      (k ∉ (w.obj (Fin.last _)).I ∨ k ∈ (w.obj 0).I) := by
  dsimp only
  by_cases hy : y = penultimate m
  · subst y
    rcases (mem_pathHom_penultimate_iff m s.val).1 s.prop with ⟨k, h₁, h₂, hn | hp⟩
    · refine ⟨k, h₁, h₂, Or.inl ?_⟩
      rintro (hk | hk)
      · exact hn hk
      · exact (not_le_of_gt h₂) ((t.val.obj _).left_le k hk)
    · exact ⟨k, h₁, h₂, Or.inr (Or.inl hp)⟩
  · exact ⟨y, hy₀, lt_penultimate_of_lt_top hy₁ hy, Or.inr (Or.inl (s.val.obj 0).right)⟩

/-- The ambient composition preserves the two restricted path homs. -/
theorem range_comp_le_pathHom {m : ℕ} (x y z : Vertex.{u} m) :
    Subcomplex.range (((pathHom x y).ι ⊗ₘ (pathHom y z).ι) ≫
      eComp SSet.{u} (SimplicialThickening.mk x) (.mk y) (.mk z)) ≤ pathHom x z := by
  rintro q _ ⟨⟨⟨s, hs⟩, ⟨t, ht⟩⟩, rfl⟩
  change compose s t ∈ (pathHom x z).obj q
  by_cases hxy : x = y
  · subst y
    rw [compose_self_left]
    exact ht
  by_cases hyz : y = z
  · subst z
    rw [compose_self_right]
    exact hs
  by_cases hx : x = ⊥
  swap
  · rw [pathHom_eq_top (fun h ↦ hx h.1) (fun h ↦ hx h.1)]
    trivial
  subst x
  have hlow : (⊥ : Vertex.{u} m) < y := lt_of_le_of_ne (endpoints_le s) hxy
  have hupp : y < z := lt_of_le_of_ne (endpoints_le t) hyz
  by_cases hz : z = penultimate m
  · subst z
    apply (mem_pathHom_penultimate_iff m _).2
    exact ⟨y, hlow, hupp, Or.inr (Or.inl (s.obj 0).right)⟩
  by_cases hz' : z = ⊤
  swap
  · rw [pathHom_eq_top (fun h ↦ hz h.2) (fun h ↦ hz' h.2)]
    trivial
  subst z
  exact (mem_pathHom_extreme_iff m _).2 <|
    Or.inl (extreme_comp_earlier m hlow hupp ⟨s, hs⟩ ⟨t, ht⟩)

/-- The identity of an ambient object is admitted by the restricted hom. -/
theorem range_id_le_pathHom {m : ℕ} (x : Vertex.{u} m) :
    Subcomplex.range (eId SSet.{u} (SimplicialThickening.mk x)) ≤ pathHom x x := by
  rw [pathHom_eq_top
    (fun h ↦ (bot_lt_penultimate m).ne (h.1.symm.trans h.2))
    (fun h ↦ (bot_lt_top : (⊥ : Vertex.{u} m) < ⊤).ne (h.1.symm.trans h.2))]
  exact le_top

/-- The objects of the restricted path model are the original ordinal labels. -/
structure PathModel (m : ℕ) where
  /-- The original ordinal label. -/
  label : Vertex.{u} m

instance (m : ℕ) : EnrichedCategory SSet.{u} (PathModel.{u} m) where
  Hom x y := pathHom x.label y.label
  id x := Subcomplex.lift _ (range_id_le_pathHom x.label)
  comp x y z := Subcomplex.lift _ (range_comp_le_pathHom x.label y.label z.label)
  id_comp x y := by
    rw [← cancel_mono (pathHom x.label y.label).ι]
    simp [whiskerRight_comp_tensorHom_assoc, leftUnitor_inv_comp_tensorHom_assoc]
  comp_id x y := by
    rw [← cancel_mono (pathHom x.label y.label).ι]
    simp [whiskerLeft_comp_tensorHom_assoc, rightUnitor_inv_comp_tensorHom_assoc]
  assoc w x y z := by
    rw [← cancel_mono (pathHom w.label z.label).ι]
    simp [whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc,
      ← tensorHom_comp_whiskerRight, ← tensorHom_comp_whiskerLeft, e_assoc]

/-- The actual inclusion of the restricted path model into the ambient ordinal simplex. -/
@[expose]
def inclusion (m : ℕ) :
    EnrichedFunctor SSet.{u} (PathModel.{u} m) (cosimplicialThickening.{u}.obj ⦋m + 2⦌) where
  obj x := ⟨x.label⟩
  map x y := (pathHom x.label y.label).ι
  map_id x := Subcomplex.lift_ι _ (range_id_le_pathHom x.label)
  map_comp x y z := Subcomplex.lift_ι _ (range_comp_le_pathHom x.label y.label z.label)

/-- The inclusion maps each restricted hom by its actual subcomplex inclusion. -/
theorem inclusion_map_eq (m : ℕ) (x y : PathModel.{u} m) :
    (inclusion m).map x y = (pathHom x.label y.label).ι := by rfl

end

end HigherToposTheory.LastHornPathCategory
