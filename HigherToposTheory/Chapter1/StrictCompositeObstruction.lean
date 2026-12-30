module

public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-! # No functorial choice of strict composites, even in a contractible Kan complex

[HTT Remark 1.2.2.4, printed pp. 27–28](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=45)
does not choose a strict composition law on right mapping spaces. Already on
their 0-simplices (edges with specified endpoints) there is an automorphism
obstruction. This concerns actual edges, not homotopy classes or coherent composition.
-/

@[expose] public section
open CategoryTheory Opposite Simplicial MonoidalCategory
open scoped Simplicial
namespace HigherToposTheory.StrictCompositeObstruction

/-- A concrete product of the right adjoints to evaluation in degrees zero
and one. A map to this object freely specifies a color per vertex and a bit
per edge, including a bit on each degenerate edge. -/
def labels : SSet where
  obj n := ((⦋0⦌ ⟶ n.unop) → Fin 3) × ((⦋1⦌ ⟶ n.unop) → Bool)
  map f := ↾(fun t => (fun i => t.1 (i ≫ f.unop), fun e => t.2 (e ≫ f.unop)))
  map_id _ := by
    apply ConcreteCategory.hom_ext; intro t; apply Prod.ext <;> funext i
    · exact congrArg t.1 (Category.comp_id i)
    · exact congrArg t.2 (Category.comp_id i)
  map_comp _ _ := by apply ConcreteCategory.hom_ext; intro t; apply Prod.ext <;> funext _ <;> rfl

/-- Extend two independent label assignments to all simplicial degrees. -/
def realize {X : SSet} (v : X _⦋0⦌ → Fin 3) (b : X _⦋1⦌ → Bool) : X ⟶ labels where
  app _ := ↾(fun x => (fun i => v (X.map i.op x), fun e => b (X.map e.op x)))
  naturality {i j} k := by
    ext x
    apply Prod.ext <;> funext f
    · exact congrArg v (X.map_comp_apply k f.op x).symm
    · exact congrArg b (X.map_comp_apply k f.op x).symm

/-- A simplicial map into the cofree labels is determined by the two assignments. -/
theorem realize_data {X : SSet} (a : X ⟶ labels) :
    realize (fun t => (a.app _ t).1 (𝟙 _)) (fun t => (a.app _ t).2 (𝟙 _)) = a := by
  ext n t
  apply Prod.ext <;> funext i
  · have h := congrArg (fun z : labels _⦋0⦌ => z.1 (𝟙 _)) (a.naturality_apply i.op t)
    exact h.trans (congrArg (a.app n t).1 (Category.id_comp i))
  · have h := congrArg (fun z : labels _⦋1⦌ => z.2 (𝟙 _)) (a.naturality_apply i.op t)
    exact h.trans (congrArg (a.app n t).2 (Category.id_comp i))

/-- Extension against EVERY mono, stronger than horn filling. -/
theorem extend_of_mono {X Y : SSet} (j : X ⟶ Y) [Mono j] (a : X ⟶ labels) :
    ∃ g : Y ⟶ labels, j ≫ g = a := by
  classical
  let v := fun t : X _⦋0⦌ => (a.app _ t).1 (𝟙 _)
  let b := fun t : X _⦋1⦌ => (a.app _ t).2 (𝟙 _)
  let v' := Function.extend (j.app (op ⦋0⦌)) v (fun _ => 0)
  let b' := Function.extend (j.app (op ⦋1⦌)) b (fun _ => false)
  refine ⟨realize v' b', ?_⟩
  rw [← realize_data a]
  ext n t
  apply Prod.ext <;> funext i
  · change v' (Y.map i.op (j.app n t)) = v (X.map i.op t)
    rw [← j.naturality_apply i.op t]
    exact (injective_of_mono (j.app _)).extend_apply _ _ _
  · change b' (Y.map i.op (j.app n t)) = b (X.map i.op t)
    rw [← j.naturality_apply i.op t]
    exact (injective_of_mono (j.app _)).extend_apply _ _ _

/-- Every literal horn of every dimension fills in this simplicial set. -/
theorem all_horns (n : ℕ) (i : Fin (n+1)) (a : (Λ[n,i] : SSet) ⟶ labels) :
    ∃ g : Δ[n] ⟶ labels, Λ[n,i].ι ≫ g = a := extend_of_mono _ _

/-- Every literal boundary also fills (including dimension zero). -/
theorem all_boundaries (n : ℕ) (a : (∂Δ[n] : SSet) ⟶ labels) :
    ∃ g : Δ[n] ⟶ labels, ∂Δ[n].ι ≫ g = a := extend_of_mono _ _

/-- Retain every vertex and toggle the label precisely on edges whose colors run 0 to 2. -/
def flip : labels ⟶ labels where
  app n := ↾(fun t => (t.1, fun e =>
    if t.1 ((SimplexCategory.δ 1) ≫ e) = 0 ∧ t.1 ((SimplexCategory.δ 0) ≫ e) = 2
      then !(t.2 e) else t.2 e))
  naturality {n m} k := by
    ext t
    apply Prod.ext
    · rfl
    · funext e
      change (if t.1 ((SimplexCategory.δ 1 ≫ e) ≫ k.unop) = 0 ∧
          t.1 ((SimplexCategory.δ 0 ≫ e) ≫ k.unop) = 2 then _ else _) =
        (if t.1 (SimplexCategory.δ 1 ≫ e ≫ k.unop) = 0 ∧
          t.1 (SimplexCategory.δ 0 ≫ e ≫ k.unop) = 2 then _ else _)
      simp only [Category.assoc]
      rfl

theorem flip_flip : flip ≫ flip = 𝟙 labels := by
  ext n t
  apply Prod.ext
  · rfl
  · funext e
    let p := t.1 (SimplexCategory.δ 1 ≫ e) = 0 ∧ t.1 (SimplexCategory.δ 0 ≫ e) = 2
    change (if p then !(if p then !(t.2 e) else t.2 e) else if p then !(t.2 e) else t.2 e) = t.2 e
    by_cases h : p <;> simp [h]

def involution : labels ≅ labels := ⟨flip, flip, flip_flip, flip_flip⟩

/-- The chosen vertices carry false as their degenerate-edge bit. -/
def point (i : Fin 3) : labels _⦋0⦌ := (fun _ => i, fun _ => false)

/-- Parameterize the two adjacent edges by their endpoint colors. -/
def edge (i j : Fin 3) : labels _⦋1⦌ :=
  (fun k => if k.toOrderHom 0 = 0 then i else j, fun _ => false)

theorem source_edge (i j : Fin 3) : labels.δ 1 (edge i j) = point i := by
  apply Prod.ext
  · funext k
    have h : (k ≫ SimplexCategory.δ (1 : Fin 2)).toOrderHom 0 = 0 := by
      change (1 : Fin 2).succAbove (k.toOrderHom 0) = 0
      rw [Fin.eq_zero (k.toOrderHom 0)]
      rfl
    change (if (k ≫ SimplexCategory.δ (1 : Fin 2)).toOrderHom 0 = 0 then i else j) = i
    exact ite_eq_left_iff.mpr (fun hn => (hn h).elim)
  · rfl

theorem target_edge (i j : Fin 3) : labels.δ 0 (edge i j) = point j := by
  apply Prod.ext <;> funext _ <;> rfl

theorem flip_edge₀₁ : flip.app _ (edge 0 1) = edge 0 1 := by
  apply Prod.ext
  · rfl
  · funext e
    change (if _ ∧ (if _ then (0 : Fin 3) else 1) = 2 then _ else _) = _
    split <;> split_ifs at * <;> simp_all

theorem flip_edge₁₂ : flip.app _ (edge 1 2) = edge 1 2 := by
  apply Prod.ext
  · rfl
  · funext e
    change (if (if _ then (1 : Fin 3) else 2) = 0 ∧ _ then _ else _) = _
    split <;> split_ifs at * <;> simp_all

/-- No edge of the correct composite type is fixed, irrespective of whether
it was required to be a filled long side. -/
theorem no_fixed_long_edge (e : labels _⦋1⦌)
    (hs : labels.δ 1 e = point 0) (ht : labels.δ 0 e = point 2) : flip.app _ e ≠ e := by
  intro h
  have s := congrArg (fun v : labels _⦋0⦌ => v.1 (𝟙 _)) hs
  have t := congrArg (fun v : labels _⦋0⦌ => v.1 (𝟙 _)) ht
  change e.1 (𝟙 _ ≫ SimplexCategory.δ 1) = 0 at s
  change e.1 (𝟙 _ ≫ SimplexCategory.δ 0) = 2 at t
  have hh := congrArg (fun z : labels _⦋1⦌ => z.2 (𝟙 _)) h
  change (if e.1 (SimplexCategory.δ 1 ≫ 𝟙 _) = 0 ∧
    e.1 (SimplexCategory.δ 0 ≫ 𝟙 _) = 2 then !(e.2 (𝟙 _)) else e.2 (𝟙 _)) = e.2 (𝟙 _) at hh
  simp only [Category.id_comp] at s t
  simp [s, t] at hh

/-- The standard simplicial cylinder really contracts the example; this is
stronger evidence than the existence of two faces or horn fillers alone. -/
noncomputable def contraction : labels ⊗ Δ[1] ⟶ labels :=
  realize (fun z => if z.2 0 = 0 then z.1.1 (𝟙 _) else 0)
    (fun z => if z.2 1 = 0 then z.1.2 (𝟙 _) else false)

theorem contraction_zero : SSet.ι₀ ≫ contraction = 𝟙 labels := by
  ext n t
  apply Prod.ext <;> funext f
  · change (if (0 : Fin 2) = 0 then t.1 (𝟙 _ ≫ f) else 0) = t.1 f
    simp
  · change (if (0 : Fin 2) = 0 then t.2 (𝟙 _ ≫ f) else false) = t.2 f
    simp

theorem contraction_one : SSet.ι₁ ≫ contraction = SSet.const (point 0) := by
  ext n t
  apply Prod.ext <;> funext f <;> rfl

theorem flip_point (i : Fin 3) : flip.app _ (point i) = point i := by
  apply Prod.ext
  · rfl
  · funext e
    change (if i = 0 ∧ i = 2 then !false else false) = false
    by_cases h : i = 0 <;> simp [h]

/-- The action of the involution on an honest hom type of edges. -/
def onEdge {i j : Fin 3} (e : SSet.Edge (point i) (point j)) :
    SSet.Edge (point i) (point j) :=
  (e.map flip).ofEq (flip_point i) (flip_point j)

def coloredEdge (i j : Fin 3) : SSet.Edge (point i) (point j) :=
  SSet.Edge.mk (edge i j) (source_edge i j) (target_edge i j)

/-- Even if no identity, associativity or triangle-compatibility axiom is
imposed, a binary operation on these indicated hom types cannot commute with
this one automorphism. Thus a composition on actual edges natural in all
Kan complexes (or all quasicategories) is impossible. -/
theorem no_equivariant_composition
    (comp : SSet.Edge (point 0) (point 1) → SSet.Edge (point 1) (point 2) →
      SSet.Edge (point 0) (point 2)) :
    ¬ ∀ f g, onEdge (comp f g) = comp (onEdge f) (onEdge g) := by
  intro h
  let f := coloredEdge 0 1
  let g := coloredEdge 1 2
  have hf : onEdge f = f := SSet.Edge.ext flip_edge₀₁
  have hg : onEdge g = g := SSet.Edge.ext flip_edge₁₂
  have he := h f g
  rw [hf, hg] at he
  exact no_fixed_long_edge _ (comp f g).src_eq (comp f g).tgt_eq
    (congrArg SSet.Edge.edge he)

/-- A genuine triangle with the two fixed short edges, not a free-standing
choice of an unrelated long edge. -/
def triangle : labels _⦋2⦌ := (fun v => v.toOrderHom 0, fun _ => false)

theorem triangle_face (i : Fin 3) (j k : Fin 3)
    (h₀ : i.succAbove (0 : Fin 2) = j) (h₁ : i.succAbove (1 : Fin 2) = k) :
    labels.δ i triangle = edge j k := by
  apply Prod.ext
  · funext v
    change i.succAbove (v.toOrderHom 0) = if v.toOrderHom 0 = 0 then j else k
    generalize v.toOrderHom 0 = p
    fin_cases p <;> simpa only [Fin.isValue, ↓reduceIte] using (by first | exact h₀ | exact h₁)
  · rfl

def filledTriangle : SSet.Edge.CompStruct (coloredEdge 0 1) (coloredEdge 1 2) (coloredEdge 0 2) :=
  SSet.Edge.CompStruct.mk triangle (triangle_face 2 0 1 rfl rfl)
    (triangle_face 0 1 2 rfl rfl) (triangle_face 1 0 2 rfl rfl)

theorem two_different_filled_long_sides :
    ∃ x y : SSet.Edge (point 0) (point 2), x ≠ y ∧
      Nonempty (SSet.Edge.CompStruct (coloredEdge 0 1) (coloredEdge 1 2) x) ∧
      Nonempty (SSet.Edge.CompStruct (coloredEdge 0 1) (coloredEdge 1 2) y) := by
  let c := coloredEdge 0 2
  refine ⟨c, onEdge c, ?_, ⟨filledTriangle⟩, ?_⟩
  · intro eq
    exact no_fixed_long_edge _ c.src_eq c.tgt_eq (congrArg SSet.Edge.edge eq.symm)
  · exact ⟨SSet.Edge.CompStruct.mk (flip.app _ triangle)
      (by rw [← SSet.δ_naturality_apply, triangle_face 2 0 1 rfl rfl]; exact flip_edge₀₁)
      (by rw [← SSet.δ_naturality_apply, triangle_face 0 1 2 rfl rfl]; exact flip_edge₁₂)
      (by rw [← SSet.δ_naturality_apply, triangle_face 1 0 2 rfl rfl]; rfl)⟩

/-- The ambiguity disappears on passing to the genuine homotopy category. -/
theorem distinct_long_sides_same_homotopy_class :
    ∃ x y : SSet.Edge (point 0) (point 2), x ≠ y ∧
      SSet.HomotopyCategory.homMk x = SSet.HomotopyCategory.homMk y := by
  obtain ⟨x, y, hxy, ⟨hx⟩, ⟨hy⟩⟩ := two_different_filled_long_sides
  exact ⟨x, y, hxy, (SSet.HomotopyCategory.homMk_comp_homMk hx).symm.trans
    (SSet.HomotopyCategory.homMk_comp_homMk hy)⟩

/-- The ordinary all-horn Kan condition, stated in its nonzero dimensions. -/
def FillsHorns (X : SSet) : Prop :=
  ∀ (n : ℕ) (i : Fin (n+2)) (a : (Λ[n+1,i] : SSet) ⟶ X),
    ∃ g : Δ[n+1] ⟶ X, Λ[n+1,i].ι ≫ g = a

/-- A fortiori there is no family of binary edge operations on Kan complexes
invariant under isomorphisms: even vertex-fixing automorphisms suffice. No
associativity, unitality or filler axiom is assumed of the family. -/
theorem no_iso_natural_family :
    ¬ ∃ C : ∀ (X : SSet.{0}) (_ : FillsHorns X) (x y z : X _⦋0⦌),
        SSet.Edge x y → SSet.Edge y z → SSet.Edge x z,
      ∀ (X : SSet.{0}) (hX : FillsHorns X) (u : X ≅ X) (x y z : X _⦋0⦌)
        (hx : u.hom.app _ x = x) (hy : u.hom.app _ y = y) (hz : u.hom.app _ z = z)
        (f : SSet.Edge x y) (g : SSet.Edge y z),
        ((C X hX x y z f g).map u.hom).ofEq hx hz =
          C X hX x y z ((f.map u.hom).ofEq hx hy) ((g.map u.hom).ofEq hy hz) := by
  rintro ⟨C, H⟩
  have h : FillsHorns labels := fun n i a => all_horns (n+1) i a
  exact no_equivariant_composition (C labels h _ _ _)
    (H labels h involution _ _ _ (flip_point 0) (flip_point 1) (flip_point 2))

end HigherToposTheory.StrictCompositeObstruction
