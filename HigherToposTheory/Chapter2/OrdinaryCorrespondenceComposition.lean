module

public import HigherToposTheory.Chapter2.OrdinaryCorrespondences
public import Mathlib.CategoryTheory.Limits.Shapes.End
public import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin

/-!
# Composition of ordinary correspondences and categories over `[2]`

[HTT §2.3.1, April 9, 2017, printed p. 98 (PDF p. 116)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=116),
the paragraph after Proposition 2.3.1.5 beginning "To understand the issue, let us return to the
setting of ordinary categories".

* `Correspondence.comp F G` is the composite correspondence `(G ∘ F)(C, C'') = ∫^{C'} F(C, C') × G(C', C'')`.
  It is defined as an explicit quotient, and `compCowedgeIsColimit` shows that this quotient is a
  coend in the sense of Mathlib.
* `TripleCollage F G H α` is the category over `[2]` determined by three categories, three
  correspondences and a map `α : G ∘ F → H`. Its mixed composition law is `α`
  (`TripleCollage.homLeftMid_comp_homMidRight`).
* Conversely, a category `X` with a functor `p : X ⥤ Fin 3` has three fibers, three hom
  correspondences and a comparison `compositionMap p : G ∘ F → H` induced by composition in `X`.
  `tripleReconstructEquivalence` recovers `X` from these data by an equivalence over `[2]`.
* The fibers of `TripleCollage F G H α` and its three hom correspondences recover the original
  categories and correspondences. Its comparison map agrees with `α` on the generators `[m, n]`
  of the coend (`compositionMap_tripleProjection`); this is stated on generators, not as an
  equation of natural transformations transported along the fiber equivalences.

As for Fact 2.3.1.2, "equivalent to giving" is formalized by these two round trips; the
composition is defined on correspondences, not on maps between them.

Sizes. The middle category has its objects in the universe `u` of the hom sets, so that the coend
is a set of that universe; the outer categories have arbitrary object universes. The comparison
map of `p : X ⥤ Fin 3`, and hence `tripleReconstructEquivalence`, is stated for a small total
category (`X : Type u`), and `compositionMap_tripleProjection` for small `C`, `D`, `E`.
-/

@[expose] public section

open CategoryTheory Opposite Limits

universe u v w

namespace HigherToposTheory.OrdinaryCorrespondence

section Actions

variable {C : Type v} {D : Type w} [Category.{u} C] [Category.{u} D] (M : Correspondence C D)

theorem leftAction_id {x : C} {z : D} (m : M.obj (op x, z)) : leftAction M (𝟙 x) m = m := by
  change (M.map (𝟙 (op x, z))) m = m
  rw [M.map_id]
  rfl

theorem rightAction_id {x : C} {z : D} (m : M.obj (op x, z)) : rightAction M m (𝟙 z) = m := by
  change (M.map (𝟙 (op x, z))) m = m
  rw [M.map_id]
  rfl

theorem leftAction_comp {x y z : C} {d : D} (f : x ⟶ y) (g : y ⟶ z) (m : M.obj (op z, d)) :
    leftAction M (f ≫ g) m = leftAction M f (leftAction M g m) := by
  dsimp only [leftAction]
  rw [← types_comp_apply, ← M.map_comp]
  simp

theorem rightAction_comp {x : C} {d d' d'' : D} (m : M.obj (op x, d)) (g : d ⟶ d')
    (h : d' ⟶ d'') : rightAction M m (g ≫ h) = rightAction M (rightAction M m g) h := by
  dsimp only [rightAction]
  rw [← types_comp_apply, ← M.map_comp]
  simp

theorem rightAction_leftAction {x y : C} {d d' : D} (f : x ⟶ y) (m : M.obj (op y, d))
    (g : d ⟶ d') : rightAction M (leftAction M f m) g = leftAction M f (rightAction M m g) := by
  dsimp only [rightAction, leftAction]
  rw [← types_comp_apply, ← M.map_comp, ← types_comp_apply, ← M.map_comp]
  simp

theorem map_eq_leftAction_rightAction {x y : C} {d d' : D} (f : x ⟶ y) (g : d ⟶ d')
    (m : M.obj (op y, d)) :
    M.map (show (op y, d) ⟶ (op x, d') from (f.op, g)) m = leftAction M f (rightAction M m g) := by
  dsimp only [rightAction, leftAction]
  rw [← types_comp_apply, ← M.map_comp]
  simp

end Actions

section Composition

variable {C : Type v} {D : Type u} {E : Type w} [Category.{u} C] [Category.{u} D] [Category.{u} E]
variable (F : Correspondence C D) (G : Correspondence D E)

/-- A representative of an element of the coend `∫^{d} F(c, d) × G(d, e)`. -/
structure CompPre (c : C) (e : E) : Type u where
  /-- The middle object. -/
  mid : D
  /-- The element of the first correspondence. -/
  left : F.obj (op c, mid)
  /-- The element of the second correspondence. -/
  right : G.obj (op mid, e)

/-- The generating relation of the coend: an arrow of the middle category may be moved from the
first factor to the second. -/
inductive CompRel (c : C) (e : E) : CompPre F G c e → CompPre F G c e → Prop
  | balance {d d' : D} (m : F.obj (op c, d)) (g : d ⟶ d') (n : G.obj (op d', e)) :
      CompRel c e ⟨d', rightAction F m g, n⟩ ⟨d, m, leftAction G g n⟩

/-- The value `(G ∘ F)(c, e)` of the composite correspondence. -/
def CompObj (c : C) (e : E) : Type u := Quot (CompRel F G c e)

/-- The class of a pair `(m, n)` in the coend. -/
def compMk {c : C} {d : D} {e : E} (m : F.obj (op c, d)) (n : G.obj (op d, e)) : CompObj F G c e :=
  Quot.mk _ ⟨d, m, n⟩

theorem compMk_balance {c : C} {d d' : D} {e : E} (m : F.obj (op c, d)) (g : d ⟶ d')
    (n : G.obj (op d', e)) :
    compMk F G (rightAction F m g) n = compMk F G m (leftAction G g n) :=
  Quot.sound (CompRel.balance m g n)

@[elab_as_elim]
theorem compObj_induction {c : C} {e : E} {motive : CompObj F G c e → Prop}
    (h : ∀ (d : D) (m : F.obj (op c, d)) (n : G.obj (op d, e)), motive (compMk F G m n))
    (x : CompObj F G c e) : motive x := by
  induction x using Quot.ind with
  | _ a => exact h a.mid a.left a.right

/-- A balanced family of maps descends to the coend. -/
def compLift {c : C} {e : E} {T : Type*}
    (φ : ∀ d : D, F.obj (op c, d) → G.obj (op d, e) → T)
    (hφ : ∀ {d d' : D} (m : F.obj (op c, d)) (g : d ⟶ d') (n : G.obj (op d', e)),
      φ d' (rightAction F m g) n = φ d m (leftAction G g n)) : CompObj F G c e → T :=
  Quot.lift (fun a => φ a.mid a.left a.right) (by
    rintro _ _ ⟨m, g, n⟩
    exact hφ m g n)

@[simp]
theorem compLift_compMk {c : C} {e : E} {T : Type*}
    (φ : ∀ d : D, F.obj (op c, d) → G.obj (op d, e) → T)
    (hφ : ∀ {d d' : D} (m : F.obj (op c, d)) (g : d ⟶ d') (n : G.obj (op d', e)),
      φ d' (rightAction F m g) n = φ d m (leftAction G g n))
    {d : D} (m : F.obj (op c, d)) (n : G.obj (op d, e)) :
    compLift F G φ hφ (compMk F G m n) = φ d m n := rfl

/-- The action of a pair of arrows on the coend. -/
def compMap {c c' : C} {e e' : E} (f : c' ⟶ c) (h : e ⟶ e') : CompObj F G c e → CompObj F G c' e' :=
  compLift F G (fun _ m n => compMk F G (leftAction F f m) (rightAction G n h)) (by
    intro d d' m g n
    rw [← rightAction_leftAction, compMk_balance, rightAction_leftAction])

@[simp]
theorem compMap_compMk {c c' : C} {d : D} {e e' : E} (f : c' ⟶ c) (h : e ⟶ e')
    (m : F.obj (op c, d)) (n : G.obj (op d, e)) :
    compMap F G f h (compMk F G m n) = compMk F G (leftAction F f m) (rightAction G n h) := rfl

/-- The composite `G ∘ F` of two ordinary correspondences, given by the coend
`(G ∘ F)(c, e) = ∫^{d} F(c, d) × G(d, e)` of HTT §2.3.1. -/
def Correspondence.comp : Correspondence C E where
  obj x := CompObj F G x.1.unop x.2
  map f := TypeCat.ofHom (compMap F G f.1.unop f.2)
  map_id x := by
    ext a
    induction a using compObj_induction with
    | _ d m n =>
      change compMap F G (𝟙 _) (𝟙 _) (compMk F G m n) = compMk F G m n
      rw [compMap_compMk, leftAction_id, rightAction_id]
  map_comp f g := by
    ext a
    induction a using compObj_induction with
    | _ d m n =>
      change compMap F G (g.1.unop ≫ f.1.unop) (f.2 ≫ g.2) (compMk F G m n) =
        compMap F G g.1.unop g.2 (compMap F G f.1.unop f.2 (compMk F G m n))
      simp only [compMap_compMk, leftAction_comp, rightAction_comp]

/-- If the middle category has no objects, the composite correspondence is empty. -/
theorem isEmpty_compObj [IsEmpty D] (c : C) (e : E) : IsEmpty (CompObj F G c e) :=
  ⟨fun k => by
    induction k using compObj_induction with
    | _ d m n => exact isEmptyElim d⟩

section Coend

/-- The integrand `(d₁, d₂) ↦ F(c, d₂) × G(d₁, e)` of the coend. -/
def compIntegrand (c : C) (e : E) : Dᵒᵖ ⥤ D ⥤ Type u where
  obj d₁ :=
    { obj := fun d₂ => F.obj (op c, d₂) × G.obj (d₁, e)
      map := fun g => TypeCat.ofHom fun x => (rightAction F x.1 g, x.2)
      map_id := fun d₂ => by
        ext ⟨m, n⟩
        · exact rightAction_id F m
        · rfl
      map_comp := fun g h => by
        ext ⟨m, n⟩
        · exact rightAction_comp F m g h
        · rfl }
  map {d₁ d₁'} g :=
    { app := fun d₂ => TypeCat.ofHom fun x =>
        (x.1, leftAction G (show d₁'.unop ⟶ d₁.unop from g.unop) x.2)
      naturality := fun _ _ _ => rfl }
  map_id := fun d₁ => by
    ext d₂ ⟨m, n⟩
    · rfl
    · exact leftAction_id G n
  map_comp := fun g h => by
    ext d₂ ⟨m, n⟩
    · rfl
    · exact leftAction_comp G h.unop g.unop n

/-- The quotient `CompObj F G c e` as a cowedge under the integrand. -/
def compCowedge (c : C) (e : E) : Cowedge (compIntegrand F G c e) :=
  Cowedge.mk (CompObj F G c e) (fun d => TypeCat.ofHom fun x => compMk F G x.1 x.2) (by
    intro i j f
    ext x
    exact (compMk_balance F G x.1 f x.2).symm)

/-- The explicit quotient is a coend in the sense of Mathlib, so
`(G ∘ F)(c, e) = ∫^{d} F(c, d) × G(d, e)`. -/
def compCowedgeIsColimit (c : C) (e : E) : IsColimit (compCowedge F G c e) :=
  Multicofork.IsColimit.mk (K := compCowedge F G c e)
    (fun s => TypeCat.ofHom (compLift F G (fun d m n => s.π d (m, n)) (by
      intro d d' m g n
      exact (ConcreteCategory.congr_hom (Cowedge.condition s g)
        (show F.obj (op c, d) × G.obj (op d', e) from (m, n))).symm)))
    (fun s d => by
      ext x
      rfl)
    (fun s t ht => by
      ext x
      induction x using compObj_induction with
      | _ d m n =>
        exact ConcreteCategory.congr_hom (ht d) (show F.obj (op c, d) × G.obj (op d, e) from (m, n)))

end Coend

end Composition

section Triples

variable {C : Type v} {D : Type u} {E : Type w} [Category.{u} C] [Category.{u} D] [Category.{u} E]
variable (F : Correspondence C D) (G : Correspondence D E) (H : Correspondence C E)
variable (α : Correspondence.comp F G ⟶ H)

/-- The value of a comparison map on a generator of the coend. -/
def compApp {c : C} {d : D} {e : E} (m : F.obj (op c, d)) (n : G.obj (op d, e)) :
    H.obj (op c, e) :=
  α.app (op c, e) (compMk F G m n)

theorem compApp_balance {c : C} {d d' : D} {e : E} (m : F.obj (op c, d)) (g : d ⟶ d')
    (n : G.obj (op d', e)) :
    compApp F G H α (rightAction F m g) n = compApp F G H α m (leftAction G g n) := by
  unfold compApp
  rw [compMk_balance]

theorem compApp_leftAction {c c' : C} {d : D} {e : E} (f : c' ⟶ c) (m : F.obj (op c, d))
    (n : G.obj (op d, e)) :
    compApp F G H α (leftAction F f m) n = leftAction H f (compApp F G H α m n) := by
  have h := ConcreteCategory.congr_hom
    (α.naturality (show (op c, e) ⟶ (op c', e) from (f.op, 𝟙 e))) (compMk F G m n)
  change α.app (op c', e) (compMap F G f (𝟙 e) (compMk F G m n)) = _ at h
  rw [compMap_compMk, rightAction_id] at h
  exact h

theorem compApp_rightAction {c : C} {d : D} {e e' : E} (m : F.obj (op c, d))
    (n : G.obj (op d, e)) (h : e ⟶ e') :
    compApp F G H α m (rightAction G n h) = rightAction H (compApp F G H α m n) h := by
  have h' := ConcreteCategory.congr_hom
    (α.naturality (show (op c, e) ⟶ (op c, e') from (𝟙 (op c), h))) (compMk F G m n)
  change α.app (op c, e') (compMap F G (𝟙 c) h (compMk F G m n)) = _ at h'
  rw [compMap_compMk, leftAction_id] at h'
  exact h'

/-- The object part of the correspondence from `C` to the collage of `G` determined by `F`, `H`. -/
def bridgeObj (c : C) : Collage G → Type u
  | .inl d => F.obj (op c, d)
  | .inr e => H.obj (op c, e)

/-- Precomposition by an arrow of `C` on the bridge correspondence. -/
def bridgeLeft {c c' : C} (f : c' ⟶ c) : ∀ x : Collage G, bridgeObj F G H c x → bridgeObj F G H c' x
  | .inl _ => fun m => leftAction F f m
  | .inr _ => fun m => leftAction H f m

/-- Postcomposition by an arrow of the collage of `G` on the bridge correspondence. On a mixed
arrow `n ∈ G(d, e)` it is `m ↦ α [m, n]`. -/
def bridgeRight (c : C) : ∀ {x y : Collage G}, (x ⟶ y) → bridgeObj F G H c x → bridgeObj F G H c y
  | .inl _, .inl _ => fun g m => rightAction F m g
  | .inr _, .inr _ => fun g m => rightAction H m g
  | .inl _, .inr _ => fun n m => compApp F G H α m n
  | .inr _, .inl _ => fun g _ => PEmpty.elim g

theorem bridgeLeft_id (c : C) (x : Collage G) (m : bridgeObj F G H c x) :
    bridgeLeft F G H (𝟙 c) x m = m := by
  rcases x with d | e
  · exact leftAction_id F m
  · exact leftAction_id H m

theorem bridgeLeft_comp {c c' c'' : C} (f : c'' ⟶ c') (g : c' ⟶ c) (x : Collage G)
    (m : bridgeObj F G H c x) :
    bridgeLeft F G H (f ≫ g) x m = bridgeLeft F G H f x (bridgeLeft F G H g x m) := by
  rcases x with d | e
  · exact leftAction_comp F f g m
  · exact leftAction_comp H f g m

theorem bridgeRight_id (c : C) (x : Collage G) (m : bridgeObj F G H c x) :
    bridgeRight F G H α c (𝟙 x) m = m := by
  rcases x with d | e
  · exact rightAction_id F m
  · exact rightAction_id H m

theorem bridgeRight_comp (c : C) {x y z : Collage G} (g : x ⟶ y) (h : y ⟶ z)
    (m : bridgeObj F G H c x) :
    bridgeRight F G H α c (g ≫ h) m = bridgeRight F G H α c h (bridgeRight F G H α c g m) := by
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z
  all_goals try exact PEmpty.elim g
  all_goals try exact PEmpty.elim h
  · exact rightAction_comp F m g h
  · exact (compApp_balance F G H α m g h).symm
  · exact compApp_rightAction F G H α m g h
  · exact rightAction_comp H m g h

theorem bridgeRight_bridgeLeft {c c' : C} (f : c' ⟶ c) {x y : Collage G} (g : x ⟶ y)
    (m : bridgeObj F G H c x) :
    bridgeRight F G H α c' g (bridgeLeft F G H f x m) =
      bridgeLeft F G H f y (bridgeRight F G H α c g m) := by
  rcases x with x | x <;> rcases y with y | y
  · exact rightAction_leftAction F f m g
  · exact compApp_leftAction F G H α f m g
  · exact PEmpty.elim g
  · exact rightAction_leftAction H f m g

/-- The correspondence from `C` to the collage of `G` whose collage is the category over `[2]`
determined by `(F, G, H, α)`. -/
def bridge : Correspondence C (Collage G) where
  obj x := bridgeObj F G H x.1.unop x.2
  map {x y} f := TypeCat.ofHom fun m =>
    bridgeLeft F G H f.1.unop y.2 (bridgeRight F G H α x.1.unop f.2 m)
  map_id x := by
    ext m
    change bridgeLeft F G H (𝟙 _) x.2 (bridgeRight F G H α x.1.unop (𝟙 x.2) m) = m
    rw [bridgeRight_id, bridgeLeft_id]
  map_comp {x y z} f g := by
    ext m
    change bridgeLeft F G H (g.1.unop ≫ f.1.unop) z.2
        (bridgeRight F G H α x.1.unop (f.2 ≫ g.2) m) =
      bridgeLeft F G H g.1.unop z.2 (bridgeRight F G H α y.1.unop g.2
        (bridgeLeft F G H f.1.unop y.2 (bridgeRight F G H α x.1.unop f.2 m)))
    rw [bridgeRight_comp, bridgeLeft_comp, bridgeRight_bridgeLeft]

/-- The category over `[2]` determined by three categories, correspondences `F`, `G`, `H` and a
map `α : G ∘ F → H`. Its objects are those of `C`, `D` and `E`. -/
abbrev TripleCollage : Type (max v u w) := Collage (bridge F G H α)

namespace TripleCollage

variable {F G H α}

/-- An object of the first category, in the triple collage. -/
abbrev left (c : C) : TripleCollage F G H α := Sum.inl c

/-- An object of the middle category, in the triple collage. -/
abbrev mid (d : D) : TripleCollage F G H α := Sum.inr (Sum.inl d)

/-- An object of the last category, in the triple collage. -/
abbrev right (e : E) : TripleCollage F G H α := Sum.inr (Sum.inr e)

/-- An element of `F(c, d)` as an arrow from the first to the second layer. -/
def homLeftMid {c : C} {d : D} (m : F.obj (op c, d)) :
    (left c : TripleCollage F G H α) ⟶ mid d := m

/-- An element of `G(d, e)` as an arrow from the second to the third layer. -/
def homMidRight {d : D} {e : E} (n : G.obj (op d, e)) :
    (mid d : TripleCollage F G H α) ⟶ right e := n

/-- An element of `H(c, e)` as an arrow from the first to the third layer. -/
def homLeftRight {c : C} {e : E} (k : H.obj (op c, e)) :
    (left c : TripleCollage F G H α) ⟶ right e := k

/-- The composition law across the middle layer is the comparison map `α`. -/
theorem homLeftMid_comp_homMidRight {c : C} {d : D} {e : E} (m : F.obj (op c, d))
    (n : G.obj (op d, e)) :
    (homLeftMid m : (left c : TripleCollage F G H α) ⟶ mid d) ≫ homMidRight n =
      homLeftRight (compApp F G H α m n) := by
  change leftAction H (𝟙 c) (compApp F G H α m n) = compApp F G H α m n
  rw [leftAction_id]

end TripleCollage

/-- The vertex of `[2]` under an object of the triple collage. -/
def tripleIndex : C ⊕ (D ⊕ E) → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

/-- The projection of the triple collage to `[2]`. -/
def tripleProjection : TripleCollage F G H α ⥤ Fin 3 where
  obj := tripleIndex
  map := by
    rintro (a | a | a) (b | b | b) f
    · exact 𝟙 0
    · exact homOfLE (show (0 : Fin 3) ≤ 1 by decide)
    · exact homOfLE (show (0 : Fin 3) ≤ 2 by decide)
    · exact PEmpty.elim f
    · exact 𝟙 1
    · exact homOfLE (show (1 : Fin 3) ≤ 2 by decide)
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact 𝟙 2
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

end Triples

section HomCorrespondence

variable {X : Type v} [Category.{u} X]

/-- The correspondence between two full subcategories given by the homs of the ambient
category, with the actual precomposition and postcomposition. -/
def homCorrespondence (P Q : ObjectProperty X) :
    Correspondence P.FullSubcategory Q.FullSubcategory where
  obj xy := xy.1.unop.obj ⟶ xy.2.obj
  map f := TypeCat.ofHom fun m => f.1.unop.hom ≫ m ≫ f.2.hom
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp [Category.assoc]

theorem homCorrespondence_leftAction {P Q : ObjectProperty X} {x y : P.FullSubcategory}
    {z : Q.FullSubcategory} (f : x ⟶ y) (m : y.obj ⟶ z.obj) :
    leftAction (homCorrespondence P Q) f m = f.hom ≫ m := by
  change f.hom ≫ m ≫ 𝟙 z.obj = f.hom ≫ m
  rw [Category.comp_id]

theorem homCorrespondence_rightAction {P Q : ObjectProperty X} {x : P.FullSubcategory}
    {y z : Q.FullSubcategory} (m : x.obj ⟶ y.obj) (g : y ⟶ z) :
    rightAction (homCorrespondence P Q) m g = m ≫ g.hom := by
  change 𝟙 x.obj ≫ m ≫ g.hom = m ≫ g.hom
  rw [Category.id_comp]

/-- The objects over a vertex of `[2]`. -/
abbrev tripleFiberProp (p : X ⥤ Fin 3) (i : Fin 3) : ObjectProperty X := fun x => p.obj x = i

/-- The full fiber of a category over `[2]`. -/
abbrev TripleFiber (p : X ⥤ Fin 3) (i : Fin 3) := (tripleFiberProp p i).FullSubcategory

/-- The correspondence from the fiber over `i` to the fiber over `j` given by the homs of the
total category. -/
abbrev tripleHom (p : X ⥤ Fin 3) (i j : Fin 3) :
    Correspondence (TripleFiber p i) (TripleFiber p j) :=
  homCorrespondence (tripleFiberProp p i) (tripleFiberProp p j)

/-- An arrow of the total category cannot decrease the vertex of `[2]`. -/
theorem tripleFiber_le (p : X ⥤ Fin 3) {i j : Fin 3} (x : TripleFiber p i) (y : TripleFiber p j)
    (f : x.obj ⟶ y.obj) : i ≤ j := by
  have h := leOfHom (p.map f)
  rwa [x.property, y.property] at h

end HomCorrespondence

section Reconstruction

variable {X : Type u} [Category.{u} X]

/-- Composition in the ambient category on representatives of the coend. -/
def homComp (P Q R : ObjectProperty X) (x : P.FullSubcategory) (z : R.FullSubcategory) :
    CompObj (homCorrespondence P Q) (homCorrespondence Q R) x z → (x.obj ⟶ z.obj) :=
  compLift _ _ (fun d m n => (show x.obj ⟶ d.obj from m) ≫ (show d.obj ⟶ z.obj from n)) (by
    intro d d' m g n
    have h1 := homCorrespondence_rightAction (P := P) (Q := Q) (x := x) m g
    have h2 := homCorrespondence_leftAction (P := Q) (Q := R) (z := z) g n
    exact (congrArg (fun k : x.obj ⟶ d'.obj => k ≫ (show d'.obj ⟶ z.obj from n)) h1).trans
      ((Category.assoc _ _ _).trans
        (congrArg (fun k : d.obj ⟶ z.obj => (show x.obj ⟶ d.obj from m) ≫ k) h2.symm)))

theorem homComp_compMk (P Q R : ObjectProperty X) {x : P.FullSubcategory}
    {y : Q.FullSubcategory} {z : R.FullSubcategory} (m : x.obj ⟶ y.obj) (n : y.obj ⟶ z.obj) :
    homComp P Q R x z (compMk (homCorrespondence P Q) (homCorrespondence Q R) (d := y) m n) =
      m ≫ n := rfl

/-- Composition in the ambient category, as a map from the coend of two hom correspondences to
the third. -/
def homCompositionMap (P Q R : ObjectProperty X) :
    Correspondence.comp (homCorrespondence P Q) (homCorrespondence Q R) ⟶
      homCorrespondence P R where
  app x := TypeCat.ofHom (homComp P Q R x.1.unop x.2)
  naturality := fun x y f => by
    ext a
    induction a using compObj_induction with
    | _ d m n =>
      have h1 := homCorrespondence_leftAction (P := P) (Q := Q) (z := d) f.1.unop m
      have h2 := homCorrespondence_rightAction (P := Q) (Q := R) (x := d) n f.2
      change homComp P Q R y.1.unop y.2 (compMk _ _
          (leftAction (homCorrespondence P Q) f.1.unop m)
          (rightAction (homCorrespondence Q R) n f.2)) =
        f.1.unop.hom ≫ ((show x.1.unop.obj ⟶ d.obj from m) ≫ (show d.obj ⟶ x.2.obj from n)) ≫
          f.2.hom
      rw [h1, h2, homComp_compMk]
      exact (Category.assoc _ _ _).trans
        (congrArg (fun k => f.1.unop.hom ≫ k) (Category.assoc _ _ _).symm)

theorem compApp_homCompositionMap (P Q R : ObjectProperty X) {x : P.FullSubcategory}
    {y : Q.FullSubcategory} {z : R.FullSubcategory} (m : x.obj ⟶ y.obj) (n : y.obj ⟶ z.obj) :
    compApp _ _ _ (homCompositionMap P Q R) (c := x) (d := y) (e := z) m n = m ≫ n := rfl

variable (p : X ⥤ Fin 3)

/-- The map `α : G ∘ F → H` of a category over `[2]`, induced by composition. -/
abbrev compositionMap :
    Correspondence.comp (tripleHom p 0 1) (tripleHom p 1 2) ⟶ tripleHom p 0 2 :=
  homCompositionMap _ _ _

/-- The category over `[2]` rebuilt from the fibers, hom correspondences and comparison map of
`p`. -/
abbrev TripleOf : Type u :=
  TripleCollage (tripleHom p 0 1) (tripleHom p 1 2) (tripleHom p 0 2) (compositionMap p)

/-- The reconstruction sends an object to its original object and an arrow to its original
underlying arrow, in each of the six possible cases. -/
def tripleReconstruct : TripleOf p ⥤ X where
  obj := fun x => match x with
    | .inl a => a.obj
    | .inr (.inl a) => a.obj
    | .inr (.inr a) => a.obj
  map := by
    rintro (a | a | a) (b | b | b) f
    · exact f.hom
    · exact f
    · exact f
    · exact PEmpty.elim f
    · exact InducedCategory.Hom.hom f
    · exact f
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact InducedCategory.Hom.hom f
  map_id := by rintro (a | a | a) <;> rfl
  map_comp := by
    rintro (a | a | a) (b | b | b) (c | c | c) f g
    all_goals try exact PEmpty.elim f
    all_goals try exact PEmpty.elim g
    all_goals try rfl
    · change b.obj ⟶ c.obj at g
      change f.hom ≫ (𝟙 b.obj ≫ g ≫ 𝟙 c.obj) ≫ 𝟙 c.obj = f.hom ≫ g
      simp
    · change b.obj ⟶ c.obj at g
      change f.hom ≫ (𝟙 b.obj ≫ g ≫ 𝟙 c.obj) ≫ 𝟙 c.obj = f.hom ≫ g
      simp
    · change a.obj ⟶ b.obj at f
      change b ⟶ c at g
      change 𝟙 a.obj ≫ (𝟙 a.obj ≫ f ≫ g.hom) ≫ 𝟙 c.obj = f ≫ g.hom
      simp
    · change a.obj ⟶ b.obj at f
      change b.obj ⟶ c.obj at g
      change 𝟙 a.obj ≫ (f ≫ g) ≫ 𝟙 c.obj = f ≫ g
      simp
    · change a.obj ⟶ b.obj at f
      change b ⟶ c at g
      change 𝟙 a.obj ≫ (𝟙 a.obj ≫ f ≫ g.hom) ≫ 𝟙 c.obj = f ≫ g.hom
      simp
    · change a ⟶ b at f
      change b.obj ⟶ c.obj at g
      change f.hom ≫ g ≫ 𝟙 c.obj = f.hom ≫ g
      simp
    · change a.obj ⟶ b.obj at f
      change b ⟶ c at g
      change 𝟙 a.obj ≫ f ≫ g.hom = f ≫ g.hom
      simp

/-- The reconstruction is fully faithful on the actual homs. -/
def tripleReconstructFullyFaithful : (tripleReconstruct p).FullyFaithful where
  preimage := by
    rintro (a | a | a) (b | b | b) f
    · exact ObjectProperty.homMk f
    · exact f
    · exact f
    · exact absurd (tripleFiber_le p a b f) (by decide)
    · exact ObjectProperty.homMk f
    · exact f
    · exact absurd (tripleFiber_le p a b f) (by decide)
    · exact absurd (tripleFiber_le p a b f) (by decide)
    · exact ObjectProperty.homMk f
  map_preimage := by
    rintro (a | a | a) (b | b | b) f
    all_goals try rfl
    all_goals exact absurd (tripleFiber_le p a b f) (by decide)
  preimage_map := by
    rintro (a | a | a) (b | b | b) f
    all_goals try rfl
    all_goals exact PEmpty.elim f

/-- A category over `[2]` is equivalent to the triple collage of its fibers, its hom
correspondences and its comparison map `G ∘ F → H`. -/
noncomputable def tripleReconstructEquivalence : TripleOf p ≌ X := by
  letI := (tripleReconstructFullyFaithful p).full
  letI := (tripleReconstructFullyFaithful p).faithful
  letI : (tripleReconstruct p).EssSurj := ⟨fun x => by
    generalize h : p.obj x = i
    fin_cases i
    · exact ⟨Sum.inl ⟨x, h⟩, ⟨Iso.refl x⟩⟩
    · exact ⟨Sum.inr (Sum.inl ⟨x, h⟩), ⟨Iso.refl x⟩⟩
    · exact ⟨Sum.inr (Sum.inr ⟨x, h⟩), ⟨Iso.refl x⟩⟩⟩
  letI : (tripleReconstruct p).IsEquivalence := {}
  exact (tripleReconstruct p).asEquivalence

/-- The reconstruction equivalence lies over `[2]`. -/
noncomputable def tripleReconstructOver :
    (tripleReconstructEquivalence p).functor ⋙ p ≅
      tripleProjection (tripleHom p 0 1) (tripleHom p 1 2) (tripleHom p 0 2) (compositionMap p) :=
  NatIso.ofComponents (fun x => match x with
    | .inl a => eqToIso (show p.obj a.obj = (0 : Fin 3) from a.property)
    | .inr (.inl a) => eqToIso (show p.obj a.obj = (1 : Fin 3) from a.property)
    | .inr (.inr a) => eqToIso (show p.obj a.obj = (2 : Fin 3) from a.property))
    (fun _ => Subsingleton.elim _ _)

end Reconstruction

section Recovery

variable {C : Type v} {D : Type u} {E : Type w} [Category.{u} C] [Category.{u} D] [Category.{u} E]
variable (F : Correspondence C D) (G : Correspondence D E) (H : Correspondence C E)
variable (α : Correspondence.comp F G ⟶ H)

/-- The inclusion of the first category into the fiber over `0`. -/
def tripleLeftFiber : C ⥤ TripleFiber (tripleProjection F G H α) 0 where
  obj c := ⟨TripleCollage.left c, rfl⟩
  map f := ObjectProperty.homMk f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inclusion of the middle category into the fiber over `1`. -/
def tripleMidFiber : D ⥤ TripleFiber (tripleProjection F G H α) 1 where
  obj d := ⟨TripleCollage.mid d, rfl⟩
  map f := ObjectProperty.homMk f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inclusion of the last category into the fiber over `2`. -/
def tripleRightFiber : E ⥤ TripleFiber (tripleProjection F G H α) 2 where
  obj e := ⟨TripleCollage.right e, rfl⟩
  map f := ObjectProperty.homMk f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The fiber over `0` recovers the first category. -/
noncomputable def tripleLeftFiberEquivalence : C ≌ TripleFiber (tripleProjection F G H α) 0 := by
  let h : (tripleLeftFiber F G H α).FullyFaithful := { preimage := fun f => f.hom }
  letI := h.full
  letI := h.faithful
  letI : (tripleLeftFiber F G H α).EssSurj := ⟨by
    rintro ⟨a | a | a, h⟩
    · exact ⟨a, ⟨Iso.refl _⟩⟩
    · exact absurd h (by decide : (1 : Fin 3) ≠ 0)
    · exact absurd h (by decide : (2 : Fin 3) ≠ 0)⟩
  letI : (tripleLeftFiber F G H α).IsEquivalence := {}
  exact (tripleLeftFiber F G H α).asEquivalence

/-- The fiber over `1` recovers the middle category. -/
noncomputable def tripleMidFiberEquivalence : D ≌ TripleFiber (tripleProjection F G H α) 1 := by
  let h : (tripleMidFiber F G H α).FullyFaithful := { preimage := fun f => f.hom }
  letI := h.full
  letI := h.faithful
  letI : (tripleMidFiber F G H α).EssSurj := ⟨by
    rintro ⟨a | a | a, h⟩
    · exact absurd h (by decide : (0 : Fin 3) ≠ 1)
    · exact ⟨a, ⟨Iso.refl _⟩⟩
    · exact absurd h (by decide : (2 : Fin 3) ≠ 1)⟩
  letI : (tripleMidFiber F G H α).IsEquivalence := {}
  exact (tripleMidFiber F G H α).asEquivalence

/-- The fiber over `2` recovers the last category. -/
noncomputable def tripleRightFiberEquivalence : E ≌ TripleFiber (tripleProjection F G H α) 2 := by
  let h : (tripleRightFiber F G H α).FullyFaithful := { preimage := fun f => f.hom }
  letI := h.full
  letI := h.faithful
  letI : (tripleRightFiber F G H α).EssSurj := ⟨by
    rintro ⟨a | a | a, h⟩
    · exact absurd h (by decide : (0 : Fin 3) ≠ 2)
    · exact absurd h (by decide : (1 : Fin 3) ≠ 2)
    · exact ⟨a, ⟨Iso.refl _⟩⟩⟩
  letI : (tripleRightFiber F G H α).IsEquivalence := {}
  exact (tripleRightFiber F G H α).asEquivalence

/-- The homs from the fiber over `0` to the fiber over `1` recover `F`, with both actions. -/
noncomputable def tripleRecoverFirst :
    (tripleLeftFiberEquivalence F G H α).functor.op.prod (tripleMidFiberEquivalence F G H α).functor ⋙
      tripleHom (tripleProjection F G H α) 0 1 ≅ F :=
  NatIso.ofComponents (fun x => Iso.refl (F.obj x)) (by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨f, g⟩
    ext m
    change F.obj (a, b) at m
    change a ⟶ c at f
    change b ⟶ d at g
    change leftAction F f.unop (rightAction F (leftAction F (𝟙 _) (rightAction F m g)) (𝟙 _)) =
      F.map (f, g) m
    rw [leftAction_id, rightAction_id, ← map_eq_leftAction_rightAction]
    rfl)

/-- The homs from the fiber over `1` to the fiber over `2` recover `G`, with both actions. -/
noncomputable def tripleRecoverSecond :
    (tripleMidFiberEquivalence F G H α).functor.op.prod (tripleRightFiberEquivalence F G H α).functor ⋙
      tripleHom (tripleProjection F G H α) 1 2 ≅ G :=
  NatIso.ofComponents (fun x => Iso.refl (G.obj x)) (by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨f, g⟩
    ext m
    change G.obj (a, b) at m
    change a ⟶ c at f
    change b ⟶ d at g
    change leftAction G f.unop (rightAction G m g) = G.map (f, g) m
    rw [← map_eq_leftAction_rightAction]
    rfl)

/-- The homs from the fiber over `0` to the fiber over `2` recover `H`, with both actions. -/
noncomputable def tripleRecoverThird :
    (tripleLeftFiberEquivalence F G H α).functor.op.prod (tripleRightFiberEquivalence F G H α).functor ⋙
      tripleHom (tripleProjection F G H α) 0 2 ≅ H :=
  NatIso.ofComponents (fun x => Iso.refl (H.obj x)) (by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨f, g⟩
    ext m
    change H.obj (a, b) at m
    change a ⟶ c at f
    change b ⟶ d at g
    change leftAction H f.unop (rightAction H (leftAction H (𝟙 _) (rightAction H m g)) (𝟙 _)) =
      H.map (f, g) m
    rw [leftAction_id, rightAction_id, ← map_eq_leftAction_rightAction]
    rfl)

end Recovery

section RecoveryComparison

variable {C D E : Type u} [Category.{u} C] [Category.{u} D] [Category.{u} E]
variable (F : Correspondence C D) (G : Correspondence D E) (H : Correspondence C E)
variable (α : Correspondence.comp F G ⟶ H)

/-- The comparison map of the triple collage agrees with `α` on the generators `[m, n]` of the
coend with `m ∈ F(c, d)` and `n ∈ G(d, e)`. This restates the composition law
`TripleCollage.homLeftMid_comp_homMidRight` in terms of `compositionMap`. -/
theorem compositionMap_tripleProjection {c : C} {d : D} {e : E} (m : F.obj (op c, d))
    (n : G.obj (op d, e)) :
    compApp _ _ _ (compositionMap (tripleProjection F G H α))
        (c := (tripleLeftFiber F G H α).obj c) (d := (tripleMidFiber F G H α).obj d)
        (e := (tripleRightFiber F G H α).obj e)
        (TripleCollage.homLeftMid m) (TripleCollage.homMidRight n) =
      TripleCollage.homLeftRight (compApp F G H α m n) :=
  TripleCollage.homLeftMid_comp_homMidRight m n

end RecoveryComparison

end HigherToposTheory.OrdinaryCorrespondence
