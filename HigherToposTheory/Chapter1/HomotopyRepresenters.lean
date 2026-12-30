module

public import HigherToposTheory.Chapter1.WeakHomotopyEquivalences
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.CategoryTheory.Yoneda

/-!
# Natural weak comparisons and uniqueness of homotopy representers

[HTT Remark 1.2.13.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=65).
The test morphisms can be taken *before* passage to the path-component
category: the quotient needs to be full but need not be faithful. Both
representers are in its image, so objects outside that image play no role.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped Topology
universe u v w w'

namespace HigherToposTheory.HomotopyRepresenters

/-- Actual path components, acting by the given continuous map. -/
def components : TopCat.{u} ⥤ Type u where
  obj X := ZerothHomotopy X
  map f := ↾(zerothHomotopyMap f.hom)
  map_id _ := by ext p; exact zerothHomotopyMap_id p
  map_comp _ _ := by ext p; induction p with | mk _ => rfl

/-- Sending the points of a discrete space to their components gives a natural isomorphism. -/
def discreteComponents : 𝟭 (Type u) ≅ TopCat.discrete ⋙ components :=
  NatIso.ofComponents (fun X => (Equiv.ofBijective (ZerothHomotopy.mk (X := TopCat.discrete.obj X))
    ⟨fun x y h => by
      obtain ⟨p⟩ := Quotient.exact h
      have := p.continuous.isConst_of_preconnectedSpace 0 1
      simpa only [p.source, p.target] using this, ZerothHomotopy.mk_surjective⟩).toIso)
    (fun _ => rfl)

variable {I : Type w} [Category.{v} I]

/-- The individual weak equivalences must be the components of one natural transformation. -/
def NaturalWeak (F G : I ⥤ TopCat.{u}) : Prop :=
  ∃ a : F ⟶ G, ∀ i, IsWeakHomotopyEquivalence (a.app i).hom

/-- A finite zigzag of natural objectwise weak equivalences. -/
abbrev WeakZigzag (F G : I ⥤ TopCat.{u}) := Relation.EqvGen NaturalWeak F G

theorem components_iso_of_zigzag {F G : I ⥤ TopCat.{u}} (h : WeakZigzag F G) :
    Nonempty (F ⋙ components ≅ G ⋙ components) := by
  induction h with
  | rel F G h =>
    obtain ⟨a, ha⟩ := h
    let α := Functor.whiskerRight a components
    have (i : I) : IsIso (α.app i) := (isIso_iff_bijective _).2 (ha i).1
    exact ⟨NatIso.ofComponents (fun i ↦ asIso (α.app i)) (fun k ↦ α.naturality k)⟩
  | refl => exact ⟨Iso.refl _⟩
  | symm _ _ _ ih => exact ⟨ih.some.symm⟩
  | trans _ _ _ _ _ h₁ h₂ => exact ⟨h₁.some ≪≫ h₂.some⟩

variable {H : Type w'} [Category.{u} H] (Q : I ⥤ H) [Q.Full]

/-- Yoneda on the given probes, before identifying homotopic test morphisms. -/
abbrev probes (x : I) : Iᵒᵖ ⥤ Type u := Q.op ⋙ yoneda.obj (Q.obj x)

/-- The action on every input arrow is forced by the value at the original identity. -/
theorem app_eq_comp_id {x y z : I} (a : probes Q x ⟶ probes Q y)
    (f : Q.obj z ⟶ Q.obj x) :
    a.app (op z) f = f ≫ a.app (op x) (𝟙 _) := by
  obtain ⟨k, rfl⟩ := Q.map_surjective f
  have h := ConcreteCategory.congr_hom (a.naturality k.op) (𝟙 (Q.obj x))
  change a.app (op z) (Q.map k ≫ 𝟙 _) = Q.map k ≫ a.app (op x) (𝟙 _) at h
  simpa only [Category.comp_id] using h

/-- Extract an actual comparison in H, including its inverse, without full
faithfulness of Q or an a priori comparison between the unknown representers. -/
def isoOfProbeIso {x y : I} (a : probes Q x ≅ probes Q y) : Q.obj x ≅ Q.obj y where
  hom := a.hom.app (op x) (𝟙 _)
  inv := a.inv.app (op y) (𝟙 _)
  hom_inv_id := by
    rw [← app_eq_comp_id Q a.inv]
    exact congrArg (fun k : (probes Q x).obj (op x) ⟶ (probes Q x).obj (op x) => k (𝟙 (Q.obj x))) (a.hom_inv_id_app (op x))
  inv_hom_id := by
    rw [← app_eq_comp_id Q a.hom]
    exact congrArg (fun k : (probes Q y).obj (op y) ⟶ (probes Q y).obj (op y) => k (𝟙 (Q.obj y))) (a.inv_hom_id_app (op y))

/-- Classical uniqueness in the path-component category for the
contravariant mapping-space test. F and G may both compare to a third
diagram by zigzags, so neither arrow is required to be strictly invertible. -/
theorem limit_representers_iso {x y : I} {F G : Iᵒᵖ ⥤ TopCat.{u}}
    (e : probes Q x ≅ F ⋙ components) (e' : probes Q y ≅ G ⋙ components)
    (h : WeakZigzag F G) : Nonempty (Q.obj x ≅ Q.obj y) :=
  ⟨isoOfProbeIso Q (e ≪≫ (components_iso_of_zigzag h).some ≪≫ e'.symm)⟩

/-- The covariant test for colimits is the contravariant result in the opposite category. -/
theorem colimit_representers_iso {x y : I} {F G : I ⥤ TopCat.{u}}
    (e : Q ⋙ coyoneda.obj (op (Q.obj x)) ≅ F ⋙ components)
    (e' : Q ⋙ coyoneda.obj (op (Q.obj y)) ≅ G ⋙ components)
    (h : WeakZigzag F G) : Nonempty (Q.obj x ≅ Q.obj y) := by
  let a := e ≪≫ (components_iso_of_zigzag h).some ≪≫ e'.symm
  -- Evaluation at x gives a map y → x and evaluation at y a map x → y.
  let f := a.hom.app x (𝟙 (Q.obj x))
  let g := a.inv.app y (𝟙 (Q.obj y))
  have act {x' y' z' : I} (t : Q ⋙ coyoneda.obj (op (Q.obj x')) ⟶ Q ⋙ coyoneda.obj (op (Q.obj y')))
      (k : Q.obj x' ⟶ Q.obj z') : t.app z' k = t.app x' (𝟙 _) ≫ k := by
    obtain ⟨l, rfl⟩ := Q.map_surjective k
    have ht := ConcreteCategory.congr_hom (t.naturality l) (𝟙 (Q.obj x'))
    change t.app z' (𝟙 _ ≫ Q.map l) = t.app x' (𝟙 _) ≫ Q.map l at ht
    simpa only [Category.id_comp] using ht
  refine ⟨⟨g, f, ?_, ?_⟩⟩
  · change a.inv.app y (𝟙 _) ≫ f = _
    rw [← act a.inv f]
    exact congrArg (fun k : (Q ⋙ coyoneda.obj (op (Q.obj x))).obj x ⟶ (Q ⋙ coyoneda.obj (op (Q.obj x))).obj x => k (𝟙 (Q.obj x))) (a.hom_inv_id_app x)
  · change a.hom.app x (𝟙 _) ≫ g = _
    rw [← act a.hom g]
    exact congrArg (fun k : (Q ⋙ coyoneda.obj (op (Q.obj y))).obj y ⟶ (Q ⋙ coyoneda.obj (op (Q.obj y))).obj y => k (𝟙 (Q.obj y))) (a.inv_hom_id_app y)

/- In a presentation of a topological category by its morphism spaces,
naturality need only be checked on actual test arrows in I. The quotient
identifies precisely the path-connected pairs of such arrows. -/
section MappingSpaces

variable [∀ a b : I, TopologicalSpace (a ⟶ b)]

/-- Mapping out of a variable test object and into the specified vertex.
Only continuity of precomposition by a fixed arrow is used. -/
def contravariantHoms (x : I)
    (c : ∀ {a b : I} (k : a ⟶ b), Continuous (fun f : b ⟶ x => k ≫ f)) :
    Iᵒᵖ ⥤ TopCat.{v} where
  obj z := TopCat.of (z.unop ⟶ x)
  map k := TopCat.ofHom ⟨fun f => k.unop ≫ f, c _⟩
  map_id _ := by ext f; exact Category.id_comp f
  map_comp _ _ := by ext f; exact Category.assoc _ _ _

/-- Mapping out of the specified vertex and into a variable test object. -/
def covariantHoms (x : I)
    (c : ∀ {a b : I} (k : a ⟶ b), Continuous (fun f : x ⟶ a => f ≫ k)) :
    I ⥤ TopCat.{v} where
  obj z := TopCat.of (x ⟶ z)
  map k := TopCat.ofHom ⟨fun f => f ≫ k, c _⟩
  map_id _ := by ext f; exact Category.comp_id f
  map_comp _ _ := by ext f; exact (Category.assoc _ _ _).symm

end MappingSpaces

section ComponentQuotient

variable {J : Type w} [Category.{u} J] {D : Type w'} [Category.{u} D]
  [∀ a b : J, TopologicalSpace (a ⟶ b)] (P : J ⥤ D) [P.Full]
  (paths : ∀ {a b : J} (f g : a ⟶ b), P.map f = P.map g ↔ Joined f g)
include paths

/-- The quotient hom-set is computed from the actual hom space. This is not
an assumed natural identification or an assumed equivalence of representers. -/
def homComponents (a b : J) : ZerothHomotopy (a ⟶ b) ≃ (P.obj a ⟶ P.obj b) :=
  Equiv.ofBijective (ZerothHomotopy.lift P.map (fun f g p => (paths f g).2 ⟨p⟩)) (by
    constructor
    · intro p q h
      obtain ⟨f, rfl⟩ := ZerothHomotopy.mk_surjective p
      obtain ⟨g, rfl⟩ := ZerothHomotopy.mk_surjective q
      exact Quotient.sound ((paths f g).1 h)
    · intro k
      obtain ⟨f, rfl⟩ := P.map_surjective k
      exact ⟨.mk f, rfl⟩)

/-- Path components of the contravariant diagram give the probe Yoneda
functor, naturally on *all* original test morphisms. -/
def limitComponentComparison (x : J)
    (c : ∀ {a b : J} (k : a ⟶ b), Continuous (fun f : b ⟶ x => k ≫ f)) :
    contravariantHoms x c ⋙ components ≅ probes P x :=
  NatIso.ofComponents (fun z => (homComponents P paths z.unop x).toIso) (fun k => by
    ext p
    obtain ⟨f, rfl⟩ := ZerothHomotopy.mk_surjective p
    exact P.map_comp k.unop f)

/-- The dual comparison retains postcomposition in the variable target. -/
def colimitComponentComparison (x : J)
    (c : ∀ {a b : J} (k : a ⟶ b), Continuous (fun f : x ⟶ a => f ≫ k)) :
    covariantHoms x c ⋙ components ≅ P ⋙ coyoneda.obj (op (P.obj x)) :=
  NatIso.ofComponents (fun z => (homComponents P paths x z).toIso) (fun k => by
    ext p
    obtain ⟨f, rfl⟩ := ZerothHomotopy.mk_surjective p
    exact P.map_comp f k)

/-- Two candidate limits carrying natural weak comparisons to the same
space-valued mapping-limit diagram agree in the path-component category. -/
theorem limit_iso_of_common_comparison (x y : J)
    (cx : ∀ {a b : J} (k : a ⟶ b), Continuous (fun f : b ⟶ x => k ≫ f))
    (cy : ∀ {a b : J} (k : a ⟶ b), Continuous (fun f : b ⟶ y => k ≫ f))
    (T : Jᵒᵖ ⥤ TopCat.{u})
    (hx : WeakZigzag (contravariantHoms x cx) T)
    (hy : WeakZigzag (contravariantHoms y cy) T) :
    Nonempty (P.obj x ≅ P.obj y) :=
  limit_representers_iso P (limitComponentComparison P paths x cx).symm
    (limitComponentComparison P paths y cy).symm
    (.trans _ _ _ hx (.symm _ _ hy))

/-- The dual test is also a homotopy **limit of mapping spaces**; it is
not a colimit of path components in the homotopy category. -/
theorem colimit_iso_of_common_comparison (x y : J)
    (cx : ∀ {a b : J} (k : a ⟶ b), Continuous (fun f : x ⟶ a => f ≫ k))
    (cy : ∀ {a b : J} (k : a ⟶ b), Continuous (fun f : y ⟶ a => f ≫ k))
    (T : J ⥤ TopCat.{u})
    (hx : WeakZigzag (covariantHoms x cx) T)
    (hy : WeakZigzag (covariantHoms y cy) T) :
    Nonempty (P.obj x ≅ P.obj y) :=
  colimit_representers_iso P (colimitComponentComparison P paths x cx).symm
    (colimitComponentComparison P paths y cy).symm
    (.trans _ _ _ hx (.symm _ _ hy))

end ComponentQuotient

end HigherToposTheory.HomotopyRepresenters
