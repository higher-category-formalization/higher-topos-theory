module

public import HigherToposTheory.Chapter7.WielandTowerPassage

/-!
# Incompatible choices of stage homotopies

An n-simplex labels each ordered pair of vertices by two bits.
Strict transitions forget the second bit. A cylinder can mark edges
crossing from time zero to time one without changing either endpoint.
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Limits Opposite
open scoped Simplicial

namespace HigherToposTheory.WielandTower.Control

abbrev Labels (k : SimplexCategoryᵒᵖ) :=
  Fin (k.unop.len + 1) → Fin (k.unop.len + 1) → Fin 2 × Bool

def stage : SSet.{0} where
  obj := Labels
  map a := ↾fun x i j => x (a.unop.toOrderHom i) (a.unop.toOrderHom j)
  map_id _ := rfl
  map_comp _ _ := rfl

def erase : stage ⟶ stage where
  app _ := ↾fun x i j => ((x i j).1, false)
  naturality _ _ _ := rfl

def tower : ℕᵒᵖ ⥤ SSet.{0} where
  obj _ := stage
  map {i j} _ := if i.unop = j.unop then 𝟙 stage else erase
  map_id _ := ite_eq_left rfl
  map_comp {i j k} a b := by
    have ha : j.unop ≤ i.unop := leOfHom a.unop
    have hb : k.unop ≤ j.unop := leOfHom b.unop
    split_ifs <;> first | rfl | omega

theorem finite (j k) : Finite ((tower.obj j).obj k) := by
  change Finite (Labels k)
  unfold Labels
  infer_instance

abbrev X : SSet.{0} := Δ[1]

def path (mark : Bool) : X ⊗ Δ[1] ⟶ stage where
  app _ := ↾fun x i j =>
    let t := (stdSimplex.objEquiv x.2).toOrderHom
    (t i, mark && decide (t i ≠ t j))
  naturality _ _ _ := rfl

def endpoint (b : Fin 2) : X ⟶ stage where
  app _ := ↾fun _ _ _ => (b, false)
  naturality _ _ _ := rfl

def ends (b : Fin 2) : Cone tower where
  pt := X
  π :=
    { app := fun _ => endpoint b
      naturality := by
        intro i j a
        change 𝟙 X ≫ endpoint b = endpoint b ≫ (if i.unop = j.unop then 𝟙 stage else erase)
        split <;> rfl }

noncomputable def point (b : Fin 2) : X ⟶ limit tower := limit.lift tower (ends b)

theorem project (b : Fin 2) (j : ℕᵒᵖ) : point b ≫ limit.π tower j = endpoint b :=
  limit.lift_π (ends b) j

theorem different : point 0 ≠ point 1 := by
  intro h
  have e := congrArg (fun p => p ≫ limit.π tower (op 0)) h
  simp only [project] at e
  have q := congrArg (fun p : X ⟶ stage =>
    (p.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) 0 1).1) e
  exact (by decide : (0 : Fin 2) ≠ 1) q

theorem choices : path true ≠ path false := by
  intro h
  let t : X _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  have q := congrArg (fun p : X ⊗ Δ[1] ⟶ stage => (p.app (op ⦋1⦌) (t, t) 0 1).2) h
  exact (by decide : true ≠ false) q

theorem incompatible {i j : ℕᵒᵖ} (a : i ⟶ j) (h : j.unop < i.unop) :
    path true ≫ tower.map a ≠ path true := by
  change path true ≫ (if i.unop = j.unop then 𝟙 stage else erase) ≠ _
  rw [ite_eq_right (ne_of_gt h)]
  exact choices.symm

theorem nonidentity {i j : ℕᵒᵖ} (a : i ⟶ j) (h : j.unop < i.unop) :
    tower.map a ≠ 𝟙 stage := by
  intro e
  exact incompatible a h (congrArg (fun p : stage ⟶ stage => path true ≫ p) e)

theorem witnesses (mark : Bool) (n : ℕ) :
    ι₀ ≫ path mark = point 0 ≫ limit.π tower (op n) ∧
    ι₁ ≫ path mark = point 1 ≫ limit.π tower (op n) ∧
    (⊥ : X.Subcomplex).ι ▷ _ ≫ path mark =
      fst _ _ ≫ (⊥ : X.Subcomplex).ι ≫ point 1 ≫ limit.π tower (op n) := by
  simp only [project]
  refine ⟨?_, ?_, ?_⟩
  · ext k x
    funext i j
    cases mark <;> rfl
  · ext k x
    funext i j
    cases mark <;> rfl
  · ext k x
    exact False.elim x.1.property

/-- The two faces of the edge traced by the marked cylinder are distinct. -/
theorem moving : ∃ e : stage _⦋1⦌, stage.δ 0 e ≠ stage.δ 1 e := by
  let t : X _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  refine ⟨(path true).app _ (t, t), ?_⟩
  intro h
  exact (by decide : (1 : Fin 2) ≠ 0) (congrArg (fun x : Labels (op ⦋0⦌) => (x 0 0).1) h)

/-- Even the first two marked cylinders cannot be projections of one cylinder. -/
theorem no_lift : ¬ ∃ H : X ⊗ Δ[1] ⟶ limit tower,
    ∀ n : ℕ, H ≫ limit.π tower (op n) = path true := by
  rintro ⟨H, h⟩
  let a : op (1 : ℕ) ⟶ op 0 := (homOfLE (Nat.zero_le 1)).op
  apply incompatible a (by decide)
  exact (congrArg (fun p : X ⊗ Δ[1] ⟶ stage => p ≫ tower.map a) (h 1).symm).trans
    ((Category.assoc H (limit.π tower (op 1)) (tower.map a)).trans
      ((congrArg (fun p => H ≫ p) (limit.w tower a)).trans (h 0)))

/-- Use the marked choices at every stage, despite their incompatibility. -/
theorem at_limit : Rel ⊥ (point 0) (point 1) := by
  apply rel_of_stages (limit.isLimit tower) finite
  intro n
  exact ⟨path true, witnesses true n⟩

end HigherToposTheory.WielandTower.Control
