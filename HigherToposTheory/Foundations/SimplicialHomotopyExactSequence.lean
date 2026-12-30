module

public import HigherToposTheory.Foundations.SimplicialHomotopyFibration

/-!
# The boundary map of a Kan fibration

Let `p : E ⟶ B` be a Kan fibration, `b` a vertex of `B` and `e` a vertex of `E` over `b`.
A pointed `(n+1)`-simplex `β` of `B` lifts to an `(n+1)`-simplex of `E` whose faces
`d_1, …, d_{n+1}` are at `e` (lift against the horn `Λ[n+1, 0]`); its face `d_0` then lies in
the fiber `p⁻¹(b)` and is a pointed `n`-simplex there (`BoundaryLift`, `BoundaryLift.face`).
Its class does not depend on the lift or on the homotopy class of `β`
(`BoundaryLift.mk_face_eq`), which defines the boundary map
`∂ : π_{n+1}(B, b) → π_n(p⁻¹(b), e)` (`boundaryMap`). It is a group homomorphism for
`n ≥ 1` (`boundaryMap_mul`, `boundaryMonoidHom`).

For `B` a Kan complex this completes the long exact sequence
`⋯ → π_{n+1}(E) → π_{n+1}(B) → π_n(p⁻¹(b)) → π_n(E) → π_n(B) → ⋯ → π₀(p⁻¹(b)) → π₀(E) → π₀(B)`:
* exactness at `π_n(E, e)` for all `n ≥ 0` (`exists_map_fiber_iff'`; the case `n ≥ 1` is also
  `exists_map_fiber_iff`);
* exactness at `π_n(p⁻¹(b), e)` for all `n ≥ 0` (`map_fiber_ι_eq_one_iff`);
* exactness at `π_{n+1}(B, b)` (`boundaryMap_eq_one_iff`).
In degree `0` the terms are pointed sets and exactness means "preimage of the base point = image".

Auxiliary results for a Kan complex `X`: a single `RelStruct` at the last index witnesses equality
of classes in every degree, including `π₀` (`nonempty_relStruct_of_mk_eq`), and a null-homotopic
pointed simplex is the face `d_0` of a simplex with all other faces at the basepoint
(`exists_δ_zero_of_mk_eq_one`). The total space of a Kan fibration over a Kan complex is Kan
(`kanComplex_of_fibration`). References: May, *Simplicial objects in algebraic topology*, §7;
Goerss–Jardine, *Simplicial homotopy theory*, Lemma I.7.3.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial SSet HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherToposTheory

namespace SimplicialHomotopyGroup

variable {E B : SSet.{u}} {p : E ⟶ B} {b : B _⦋0⦌}

/-- The total space of a Kan fibration over a Kan complex is a Kan complex. -/
lemma kanComplex_of_fibration (p : E ⟶ B) [Fibration p] [KanComplex B] : KanComplex E := by
  rw [KanComplex.iff]
  intro n i f hf
  have hf' : horn.IsCompatible (fun j hj ↦ f j hj ≫ p) := by
    rcases n with _ | n
    · trivial
    · rw [horn.isCompatible_iff] at hf ⊢
      intro j k hj hk hjk
      rw [← Category.assoc, ← Category.assoc, hf j k hj hk hjk]
  obtain ⟨φ, hφ, -⟩ := hf.exists_lift p hf'.liftOfKanComplex
    (fun j hj ↦ (hf'.δ_liftOfKanComplex j hj).symm)
  exact ⟨φ, hφ⟩

lemma δ_comp_δ_zero_comp {X : SSet.{u}} {N : ℕ} (Ω : Δ[N + 2] ⟶ X) (k : Fin (N + 2)) :
    stdSimplex.δ k ≫ stdSimplex.δ 0 ≫ Ω = stdSimplex.δ 0 ≫ stdSimplex.δ k.succ ≫ Ω := by
  rw [← Category.assoc, ← Category.assoc, stdSimplex.δ_comp_δ (Fin.zero_le k)]
  rfl

section KanRelations

variable {X : SSet.{u}} {x : X _⦋0⦌}

/-- A pointed simplex given by an `(n+1)`-simplex all of whose faces are at the basepoint. -/
def ptSimplexOfδ {n : ℕ} (f : Δ[n + 1] ⟶ X) (hf : ∀ j, stdSimplex.δ j ≫ f = const x) :
    X.PtSimplex (n + 1) x where
  map := f
  comm := by
    ext j : 1
    simp only [boundary.ι_ι_assoc]
    rw [hf j]
    rfl

@[simp]
lemma ptSimplexOfδ_map {n : ℕ} (f : Δ[n + 1] ⟶ X) (hf : ∀ j, stdSimplex.δ j ≫ f = const x) :
    (ptSimplexOfδ f hf).map = f := rfl

lemma nonempty_relStruct₀_iff (p q : X.PtSimplex 0 x) :
    Nonempty (p.RelStruct q (Fin.last 0)) ↔
      Realizes (fun t : Fin 2 ↦ if t = 0 then p.map else q.map) := by
  constructor
  · rintro ⟨h⟩
    refine ⟨h.map, fun t ↦ ?_⟩
    fin_cases t
    · exact h.δ_castSucc_map
    · exact h.δ_succ_map
  · rintro ⟨σ, hσ⟩
    exact ⟨{
      map := σ
      δ_castSucc_map := hσ 0
      δ_succ_map := hσ 1
      δ_map_of_lt j hj := by
        rw [Fin.lt_def] at hj
        simp at hj
      δ_map_of_gt j hj := by
        rw [Fin.lt_def] at hj
        have := j.isLt
        simp at hj
        omega }⟩

variable [KanComplex X]

lemma nonempty_relStruct₀_symm {p q : X.PtSimplex 0 x} (h : Nonempty (p.RelStruct q (Fin.last 0))) :
    Nonempty (q.RelStruct p (Fin.last 0)) := by
  let g : ℕ → (Δ[0] ⟶ X) := fun s ↦ if s = 2 then q.map else p.map
  rw [nonempty_relStruct₀_iff] at h ⊢
  have := Realizes.of_table (fun j k : Fin 3 ↦ g (j.val + k.val))
    (fun j k ↦ by rw [Nat.add_comm]) 2 (fun j hj ↦ by
      fin_cases j
      · exact h.congr (fun t ↦ by fin_cases t <;> rfl)
      · exact ((nonempty_relStruct₀_iff p p).1 ⟨PtSimplex.RelStruct.refl p _⟩).congr
          (fun t ↦ by fin_cases t <;> rfl)
      · exact absurd rfl hj)
  exact this.congr (fun t ↦ by fin_cases t <;> rfl)

lemma nonempty_relStruct₀_trans {p q r : X.PtSimplex 0 x}
    (h : Nonempty (p.RelStruct q (Fin.last 0)))
    (h' : Nonempty (q.RelStruct r (Fin.last 0))) :
    Nonempty (p.RelStruct r (Fin.last 0)) := by
  let g : ℕ → (Δ[0] ⟶ X) := fun s ↦ if s = 1 then p.map else if s = 2 then q.map else r.map
  rw [nonempty_relStruct₀_iff] at h h' ⊢
  have := Realizes.of_table (fun j k : Fin 3 ↦ g (j.val + k.val))
    (fun j k ↦ by rw [Nat.add_comm]) 1 (fun j hj ↦ by
      fin_cases j
      · exact h.congr (fun t ↦ by fin_cases t <;> rfl)
      · exact absurd rfl hj
      · exact h'.congr (fun t ↦ by fin_cases t <;> rfl))
  exact this.congr (fun t ↦ by fin_cases t <;> rfl)

/-- In a Kan complex, two pointed simplices with the same class are related by a single
homotopy `RelStruct` at the last index (in every degree, including `0`). -/
lemma nonempty_relStruct_of_mk_eq {n : ℕ} {p q : X.PtSimplex n x} (h : mk p = mk q) :
    Nonempty (p.RelStruct q (Fin.last n)) := by
  rcases n with _ | n
  · have key : ∀ a c : X.PtSimplex 0 x,
        Relation.EqvGen (fun p q : X.PtSimplex 0 x ↦
          Nonempty (p.RelStruct q (Fin.last 0))) a c →
          Nonempty (a.RelStruct c (Fin.last 0)) := by
      intro a c hac
      induction hac with
      | rel _ _ h => exact h
      | refl a => exact ⟨PtSimplex.RelStruct.refl a _⟩
      | symm _ _ _ ih => exact nonempty_relStruct₀_symm ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact nonempty_relStruct₀_trans ih₁ ih₂
    exact key p q (Quot.eqvGen_exact h)
  · exact (nonempty_relStruct_last_iff p q).2 ((mk_eq_mk_iff p q).1 h)

/-- In a Kan complex, a null-homotopic pointed `n`-simplex `q` is the face `d_0` of an
`(n+1)`-simplex whose other faces are at the basepoint. -/
lemma exists_δ_zero_of_mk_eq_one {n : ℕ} (q : X.PtSimplex n x) (h : mk q = 1) :
    ∃ ψ : Δ[n + 1] ⟶ X, stdSimplex.δ 0 ≫ ψ = q.map ∧
      ∀ j : Fin (n + 2), j ≠ 0 → stdSimplex.δ j ≫ ψ = const x := by
  obtain ⟨T⟩ := nonempty_relStruct_of_mk_eq h.symm
  let E (j k : Fin (n + 3)) : Δ[n] ⟶ X :=
    if (j = 0 ∧ k = Fin.last (n + 2)) ∨ (k = 0 ∧ j = Fin.last (n + 2)) then q.map else const x
  have hE (j k) : E j k = E k j := by
    simp only [E]
    congr 1
    exact propext ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
  obtain ⟨ψ, hψ⟩ := Realizes.of_table E hE (Fin.last (n + 2)) (fun j hj ↦ by
    by_cases hj₀ : j = 0
    · subst hj₀
      refine ⟨T.map, fun t ↦ ?_⟩
      simp only [E, Fin.succAbove_zero, Fin.succ_ne_zero, false_and, true_and, or_false]
      by_cases ht : t = Fin.last (n + 1)
      · subst ht
        simp only [Fin.succ_last, ↓reduceIte]
        rw [← Fin.succ_last, T.δ_succ_map]
      · have ht₁ : t.succ ≠ Fin.last (n + 2) :=
          fun h ↦ ht (Fin.succ_injective _ (h.trans (Fin.succ_last _).symm))
        simp only [ht₁, ↓reduceIte]
        obtain ⟨t, rfl⟩ := Fin.eq_castSucc_of_ne_last ht
        by_cases ht' : t = Fin.last n
        · subst ht'
          exact T.δ_castSucc_map
        · exact T.δ_map_of_lt _ (by
            rw [Fin.lt_def]
            have := Fin.val_lt_last ht'
            simp only [Fin.val_castSucc, Fin.val_last] at this ⊢
            omega)
    · refine ⟨const x, fun t ↦ ?_⟩
      simp [E, hj₀, hj])
  refine ⟨ψ, ?_, fun j hj ↦ ?_⟩
  · rw [hψ]
    simp [E]
  · rw [hψ]
    have : j.castSucc ≠ 0 := fun h ↦ hj (by simpa using h)
    simp [E, Fin.succAbove_last, this]

end KanRelations

variable (p b) in
/-- A map into `E` lying over the vertex `b`, as a map into the fiber `p⁻¹(b)`. -/
def liftFiber {Z : SSet.{u}} (f : Z ⟶ E) (hf : f ≫ p = const b) : Z ⟶ (fiber p b : SSet.{u}) :=
  Subcomplex.lift f (range_le_fiber f hf)

@[reassoc (attr := simp)]
lemma liftFiber_ι {Z : SSet.{u}} (f : Z ⟶ E) (hf : f ≫ p = const b) :
    liftFiber p b f hf ≫ (fiber p b).ι = f :=
  Subcomplex.lift_ι _ _

/-- A pointed simplex of `E` lying over `b`, as a pointed simplex of the fiber. -/
def _root_.SSet.PtSimplex.toFiber {e : E _⦋0⦌} (he : p.app _ e = b) {n : ℕ}
    (α : E.PtSimplex n e) (hα : α.map ≫ p = const b) :
    (fiber p b : SSet.{u}).PtSimplex n (fiberPt he) where
  map := liftFiber p b α.map hα
  comm := by
    rw [← cancel_mono (fiber p b).ι, Category.assoc, liftFiber_ι, α.comm]
    rfl

@[simp]
lemma _root_.SSet.PtSimplex.toFiber_map_ι {e : E _⦋0⦌} (he : p.app _ e = b) {n : ℕ}
    (α : E.PtSimplex n e) (hα : α.map ≫ p = const b) :
    (α.toFiber he hα).map ≫ (fiber p b).ι = α.map :=
  liftFiber_ι _ hα

variable (p) in
/-- A lift of a pointed `(n+1)`-simplex `β` of `B` along `p` whose faces `d_1, …, d_{n+1}` are
at the vertex `e`. Only the face `d_0` may be nondegenerate; it lies in the fiber. -/
structure BoundaryLift (e : E _⦋0⦌) {n : ℕ} (β : B.PtSimplex (n + 1) b) where
  /-- The lifted simplex. -/
  map : Δ[n + 1] ⟶ E
  comp : map ≫ p = β.map
  δ_map (j : Fin (n + 2)) (hj : j ≠ 0) : stdSimplex.δ j ≫ map = const e

namespace BoundaryLift

variable {e : E _⦋0⦌} (he : p.app _ e = b) {n : ℕ} {β : B.PtSimplex (n + 1) b}

lemma δ_zero_comp (φ : BoundaryLift p e β) : (stdSimplex.δ 0 ≫ φ.map) ≫ p = const b := by
  rw [Category.assoc, φ.comp, PtSimplex.δ_map]

/-- The face `d_0` of a boundary lift, as a pointed simplex of `E`. -/
def faceE (φ : BoundaryLift p e β) : E.PtSimplex n e where
  map := stdSimplex.δ 0 ≫ φ.map
  comm := by
    rcases n with _ | n
    · exact boundary.hom_ext₀
    · ext j : 1
      simp only [boundary.ι_ι_assoc]
      rw [δ_comp_δ_zero_comp, φ.δ_map _ (Fin.succ_ne_zero j)]
      rfl

@[simp]
lemma faceE_map (φ : BoundaryLift p e β) : φ.faceE.map = stdSimplex.δ 0 ≫ φ.map := rfl

/-- The face `d_0` of a boundary lift, as a pointed simplex of the fiber `p⁻¹(b)`. -/
def face (φ : BoundaryLift p e β) : (fiber p b : SSet.{u}).PtSimplex n (fiberPt he) :=
  φ.faceE.toFiber he φ.δ_zero_comp

@[simp]
lemma face_map_ι (φ : BoundaryLift p e β) :
    (φ.face he).map ≫ (fiber p b).ι = stdSimplex.δ 0 ≫ φ.map :=
  PtSimplex.toFiber_map_ι _ _ _

include he in
/-- Boundary lifts exist for a Kan fibration. -/
lemma nonempty [Fibration p] (β : B.PtSimplex (n + 1) b) : Nonempty (BoundaryLift p e β) := by
  let α (j : Fin (n + 2)) (_ : j ≠ 0) : Δ[n] ⟶ E := const e
  have hα : horn.IsCompatible α := by
    rcases n with _ | n
    · trivial
    · intro _ _ _ _ _
      simp [α]
  obtain ⟨φ, hφ, hφp⟩ := hα.exists_lift p β.map (fun j hj ↦ by simp [α, he])
  exact ⟨⟨φ, hφp, hφ⟩⟩

end BoundaryLift

/-- **Lifting an `(n+2)`-simplex with faces in the fiber.** Let `H` be an `(n+2)`-simplex of
`B` with `d_0 H = b`, and let `Φ j` (`j ≠ 0`) be `(n+1)`-simplices of `E` over `d_j H` whose
faces `d_1, …` are at `e`. Then there is an `(n+1)`-simplex `T` of the fiber with
`d_k T = d_0 (Φ (k+1))` for all `k`. -/
lemma exists_fiber_simplex [Fibration p] {e : E _⦋0⦌} {n : ℕ}
    (H : Δ[n + 2] ⟶ B) (hH : stdSimplex.δ 0 ≫ H = const b)
    (Φ : Fin (n + 3) → (Δ[n + 1] ⟶ E))
    (hΦ : ∀ j, j ≠ 0 → ∀ k : Fin (n + 2), k ≠ 0 → stdSimplex.δ k ≫ Φ j = const e)
    (hΦp : ∀ j, j ≠ 0 → Φ j ≫ p = stdSimplex.δ j ≫ H) :
    ∃ T : Δ[n + 1] ⟶ (fiber p b : SSet.{u}),
      ∀ k : Fin (n + 2), stdSimplex.δ k ≫ T ≫ (fiber p b).ι = stdSimplex.δ 0 ≫ Φ k.succ := by
  have hα : horn.IsCompatible (i := 0) (fun j (_ : j ≠ 0) ↦ Φ j) := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    rw [hΦ j hj _ ?_, hΦ k hk _ ?_] <;>
    · intro h
      rw [Fin.lt_def] at hjk
      simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_pred, Fin.coe_castPred] at h hj hk
      omega
  obtain ⟨Ω, hΩ, hΩp⟩ := hα.exists_lift p H (fun j hj ↦ hΦp j hj)
  refine ⟨liftFiber p b (stdSimplex.δ 0 ≫ Ω) (by rw [Category.assoc, hΩp, hH]), fun k ↦ ?_⟩
  rw [liftFiber_ι, δ_comp_δ_zero_comp, hΩ _ (Fin.succ_ne_zero k)]

@[simp]
lemma const_map_fiber_ι {e : E _⦋0⦌} (he : p.app _ e = b) {n : ℕ} :
    ((.const) : (fiber p b : SSet.{u}).PtSimplex n (fiberPt he)).map ≫ (fiber p b).ι =
      const e := by
  simp
  rfl

namespace BoundaryLift

variable {e : E _⦋0⦌} (he : p.app _ e = b) {n : ℕ}

/-- **Well-definedness of the boundary map.** Boundary lifts of homotopic pointed simplices
have homotopic faces `d_0` in the fiber. -/
lemma mk_face_eq [Fibration p] {β β' : B.PtSimplex (n + 1) b}
    (φ : BoundaryLift p e β) (φ' : BoundaryLift p e β')
    (h : β.RelStruct β' (Fin.last (n + 1))) :
    SimplicialHomotopyGroup.mk (φ.face he) = SimplicialHomotopyGroup.mk (φ'.face he) := by
  let Φ (j : Fin (n + 3)) : Δ[n + 1] ⟶ E :=
    if j = (Fin.last (n + 1)).castSucc then φ.map
    else if j = (Fin.last (n + 1)).succ then φ'.map else const e
  have hΦ : ∀ j, j ≠ 0 → ∀ k, k ≠ 0 → stdSimplex.δ k ≫ Φ j = const e := by
    intro j hj k hk
    simp only [Φ]
    split_ifs
    · exact φ.δ_map k hk
    · exact φ'.δ_map k hk
    · simp
  have hΦp : ∀ j, j ≠ 0 → Φ j ≫ p = stdSimplex.δ j ≫ h.map := by
    intro j hj
    simp only [Φ]
    split_ifs with h₁ h₂
    · rw [h₁, φ.comp, h.δ_castSucc_map]
    · rw [h₂, φ'.comp, h.δ_succ_map]
    · rw [const_comp, he, h.δ_map_of_lt j]
      rw [Fin.lt_def]
      have := j.isLt
      simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_last, Fin.val_succ] at h₁ h₂ ⊢
      omega
  obtain ⟨T, hT⟩ := exists_fiber_simplex (p := p) (e := e) h.map
    (h.δ_map_of_lt 0 (by simp [Fin.lt_def])) Φ hΦ hΦp
  apply mk_eq_mk_of_relStruct
  exact
    { map := T
      δ_castSucc_map := by
        rw [← cancel_mono (fiber p b).ι, Category.assoc, hT, face_map_ι]
        simp [Φ, Fin.ext_iff]
      δ_succ_map := by
        rw [← cancel_mono (fiber p b).ι, Category.assoc, hT, face_map_ι]
        simp [Φ, Fin.ext_iff]
      δ_map_of_lt j hj := by
        rw [← cancel_mono (fiber p b).ι, Category.assoc, hT]
        rw [Fin.lt_def] at hj
        simp only [Fin.val_castSucc, Fin.val_last] at hj
        simp [Φ, Fin.ext_iff, show (j : ℕ) ≠ n by omega, show (j : ℕ) ≠ n + 1 by omega]
        rfl
      δ_map_of_gt j hj := by
        rw [Fin.lt_def] at hj
        have := j.isLt
        simp at hj
        omega }

end BoundaryLift

section BoundaryMap

variable [Fibration p] {e : E _⦋0⦌} (he : p.app _ e = b) {n : ℕ}

/-- **The boundary map** `∂ : π_{n+1}(B, b) → π_n(p⁻¹(b), e)` of a Kan fibration `p`: the class
of a pointed simplex `β` goes to the class of the face `d_0` of any lift of `β` whose other
faces are at `e`. -/
noncomputable def boundaryMap :
    SimplicialHomotopyGroup B (n + 1) b →
      SimplicialHomotopyGroup (fiber p b : SSet.{u}) n (fiberPt he) :=
  Quot.lift (fun β ↦ mk ((BoundaryLift.nonempty he β).some.face he))
    (fun _ _ ⟨h⟩ ↦ BoundaryLift.mk_face_eq he _ _ h)

/-- The boundary map can be computed with any boundary lift. -/
lemma boundaryMap_mk {β : B.PtSimplex (n + 1) b} (φ : BoundaryLift p e β) :
    boundaryMap he (mk β) = mk (φ.face he) :=
  BoundaryLift.mk_face_eq he _ _ (PtSimplex.RelStruct.refl β _)

/-- The boundary map is a homomorphism (for `n ≥ 1`). -/
lemma boundaryMap_mul [KanComplex B] {m : ℕ} (g g' : SimplicialHomotopyGroup B (m + 2) b) :
    boundaryMap he (g * g') = boundaryMap he g * boundaryMap he g' := by
  induction g using induction_on with | h β => ?_
  induction g' using induction_on with | h β' => ?_
  obtain ⟨φ⟩ := BoundaryLift.nonempty (p := p) he (e := e) β
  obtain ⟨φ'⟩ := BoundaryLift.nonempty (p := p) he (e := e) β'
  set γ := mulSimplex β β' (Fin.last (m + 1))
  have h : PtSimplex.MulStruct β β' γ (Fin.last (m + 1)) := mulStruct β β' _
  obtain ⟨ψ⟩ := BoundaryLift.nonempty (p := p) he (e := e) γ
  rw [mk_mul_mk, boundaryMap_mk he φ, boundaryMap_mk he φ', boundaryMap_mk he ψ]
  let Φ (j : Fin (m + 4)) : Δ[m + 2] ⟶ E :=
    if j = (Fin.last (m + 1)).castSucc.castSucc then φ'.map
    else if j = (Fin.last (m + 1)).castSucc.succ then ψ.map
    else if j = (Fin.last (m + 1)).succ.succ then φ.map else const e
  have hΦ : ∀ j, j ≠ 0 → ∀ k, k ≠ 0 → stdSimplex.δ k ≫ Φ j = const e := by
    intro j hj k hk
    simp only [Φ]
    split_ifs
    · exact φ'.δ_map k hk
    · exact ψ.δ_map k hk
    · exact φ.δ_map k hk
    · simp
  have hΦp : ∀ j, j ≠ 0 → Φ j ≫ p = stdSimplex.δ j ≫ h.map := by
    intro j hj
    simp only [Φ]
    split_ifs with h₁ h₂ h₃
    · rw [h₁, φ'.comp, h.δ_castSucc_castSucc_map]
    · rw [h₂, ψ.comp, h.δ_succ_castSucc_map]
    · rw [h₃, φ.comp, h.δ_succ_succ_map]
    · rw [const_comp, he, h.δ_map_of_lt j]
      rw [Fin.lt_def]
      have := j.isLt
      simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_last, Fin.val_succ] at h₁ h₂ h₃ ⊢
      omega
  obtain ⟨T, hT⟩ := exists_fiber_simplex (p := p) (e := e) (n := m + 1) h.map
    (h.δ_map_of_lt 0 (by simp [Fin.lt_def])) Φ hΦ hΦp
  symm
  apply mk_mul_mk_of_mulStruct
  exact
    { map := T
      δ_castSucc_castSucc_map := by
        rw [← cancel_mono (fiber p b).ι, Category.assoc, hT, BoundaryLift.face_map_ι]
        simp [Φ, Fin.ext_iff]
      δ_succ_castSucc_map := by
        rw [← cancel_mono (fiber p b).ι, Category.assoc, hT, BoundaryLift.face_map_ι]
        simp [Φ, Fin.ext_iff]
      δ_succ_succ_map := by
        rw [← cancel_mono (fiber p b).ι, Category.assoc, hT, BoundaryLift.face_map_ι]
        simp [Φ, Fin.ext_iff]
      δ_map_of_lt j hj := by
        rw [← cancel_mono (fiber p b).ι, Category.assoc, hT]
        rw [Fin.lt_def] at hj
        simp only [Fin.val_castSucc, Fin.val_last] at hj
        simp [Φ, Fin.ext_iff, show (j : ℕ) ≠ m by omega, show (j : ℕ) ≠ m + 1 by omega,
          show (j : ℕ) ≠ m + 2 by omega]
        rfl
      δ_map_of_gt j hj := by
        rw [Fin.lt_def] at hj
        have := j.isLt
        simp at hj
        omega }

/-- The boundary map `π_{m+2}(B, b) → π_{m+1}(p⁻¹(b), e)` as a group homomorphism. -/
noncomputable def boundaryMonoidHom [KanComplex B] {m : ℕ} :
    SimplicialHomotopyGroup B (m + 2) b →*
      SimplicialHomotopyGroup (fiber p b : SSet.{u}) (m + 1) (fiberPt he) :=
  MonoidHom.mk' (boundaryMap he) (boundaryMap_mul he)

@[simp]
lemma boundaryMonoidHom_apply [KanComplex B] {m : ℕ} (g : SimplicialHomotopyGroup B (m + 2) b) :
    boundaryMonoidHom he g = boundaryMap he g := rfl

end BoundaryMap

section Exactness

variable [Fibration p] {e : E _⦋0⦌} (he : p.app _ e = b)

/-- **Exactness at `π_n(E, e)`, in every degree `n ≥ 0`.** For a Kan fibration `p : E ⟶ B`
with `B` a Kan complex, a class of `π_n(E, e)` comes from the fiber `p⁻¹(b)` iff its image in
`π_n(B, b)` is trivial. For `n = 0` this is exactness of pointed sets
`π₀(p⁻¹(b)) → π₀(E) → π₀(B)`. -/
theorem exists_map_fiber_iff' [KanComplex B] {n : ℕ} (g : SimplicialHomotopyGroup E n e) :
    (∃ s : SimplicialHomotopyGroup (fiber p b : SSet.{u}) n (fiberPt he),
      map (fiber p b).ι e (fiber_ι_app_fiberPt he) s = g) ↔ map p b he g = 1 := by
  constructor
  · rintro ⟨s, rfl⟩
    rw [← map_comp]
    exact map_eq_one_of_eq_const _ fiber_ι_comp _ _
  · induction g using induction_on with | h σ => ?_
    intro hσ
    rw [map_mk, one_def] at hσ
    obtain ⟨H⟩ := nonempty_relStruct_of_mk_eq hσ
    let α (j : Fin (n + 2)) (_ : j ≠ Fin.last (n + 1)) : Δ[n] ⟶ E :=
      if j = (Fin.last n).castSucc then σ.map else const e
    have hα : horn.IsCompatible α := by
      rcases n with _ | n
      · trivial
      · rw [horn.isCompatible_iff]
        intro j k hj hk hjk
        simp only [α]
        split_ifs <;> simp
    obtain ⟨φ, hφ, hφp⟩ := hα.exists_lift p H.map (fun j hj ↦ by
      simp only [α]
      split_ifs with h₁
      · rw [h₁, H.δ_castSucc_map]
        rfl
      · rw [const_comp, he, H.δ_map_of_lt j]
        rw [Fin.lt_def]
        have := j.isLt
        simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last] at h₁ hj ⊢
        omega)
    have hφα (j : Fin (n + 2)) (hj : j ≠ Fin.last (n + 1)) :
        stdSimplex.δ j ≫ φ = α j hj := hφ j hj
    let α' : E.PtSimplex n e :=
      { map := stdSimplex.δ (Fin.last n).succ ≫ φ
        comm := by
          rcases n with _ | n
          · exact boundary.hom_ext₀
          · ext j : 1
            simp only [boundary.ι_ι_assoc]
            rw [stdSimplex.δ_comp_δ_assoc (Fin.le_last j),
              hφα _ (by simp [Fin.ext_iff, Fin.val_castSucc]; omega)]
            simp only [α]
            split_ifs with h₁
            · simp only [Fin.castSucc_inj] at h₁
              subst h₁
              simp
            · simp }
    have hα'p : α'.map ≫ p = const b := by
      simp only [α', Category.assoc, hφp, H.δ_succ_map]
      rfl
    refine ⟨mk (α'.toFiber he hα'p), ?_⟩
    rw [map_mk]
    symm
    apply mk_eq_mk_of_relStruct
    exact
      { map := φ
        δ_castSucc_map := by
          rw [hφα _ (by simp [Fin.ext_iff])]
          simp [α]
        δ_succ_map := by
          simp only [PtSimplex.pushforward'_map, PtSimplex.toFiber_map_ι]
          rfl
        δ_map_of_lt j hj := by
          rw [hφα _ (by
            rw [Fin.lt_def] at hj
            simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last] at hj ⊢
            omega)]
          simp only [α]
          rw [ite_eq_right_iff.2 (fun h ↦ absurd h (ne_of_lt hj))]
        δ_map_of_gt j hj := by
          rw [Fin.lt_def] at hj
          have := j.isLt
          simp at hj
          omega }

/-- **Exactness at `π_n(p⁻¹(b), e)`, in every degree `n ≥ 0`.** A class of the fiber becomes
trivial in `π_n(E, e)` iff it is in the image of the boundary map `π_{n+1}(B, b) → π_n(p⁻¹(b), e)`.
For `n = 0` this is exactness of pointed sets `π₁(B) → π₀(p⁻¹(b)) → π₀(E)`. -/
theorem map_fiber_ι_eq_one_iff [KanComplex B] {n : ℕ}
    (s : SimplicialHomotopyGroup (fiber p b : SSet.{u}) n (fiberPt he)) :
    map (fiber p b).ι e (fiber_ι_app_fiberPt he) s = 1 ↔
      ∃ g : SimplicialHomotopyGroup B (n + 1) b, boundaryMap he g = s := by
  have := kanComplex_of_fibration p
  constructor
  · induction s using induction_on with | h σ => ?_
    intro hσ
    rw [map_mk] at hσ
    obtain ⟨ψ, hψ₀, hψ⟩ := exists_δ_zero_of_mk_eq_one _ hσ
    have hβ (j : Fin (n + 2)) : stdSimplex.δ j ≫ ψ ≫ p = const b := by
      by_cases hj : j = 0
      · subst hj
        rw [← Category.assoc, hψ₀, PtSimplex.pushforward'_map, Category.assoc, fiber_ι_comp,
          comp_const]
      · rw [← Category.assoc, hψ j hj, const_comp, he]
    let φ : BoundaryLift p e (ptSimplexOfδ (ψ ≫ p) hβ) := ⟨ψ, rfl, hψ⟩
    refine ⟨mk (ptSimplexOfδ (ψ ≫ p) hβ), ?_⟩
    rw [boundaryMap_mk he φ]
    congr 1
    ext : 1
    rw [← cancel_mono (fiber p b).ι, BoundaryLift.face_map_ι]
    exact hψ₀
  · rintro ⟨g, rfl⟩
    induction g using induction_on with | h β => ?_
    obtain ⟨φ⟩ := BoundaryLift.nonempty (p := p) he (e := e) β
    rw [boundaryMap_mk he φ, map_mk, one_def]
    apply mk_eq_mk_of_relStruct_at (i := 0)
    exact
      { map := φ.map
        δ_castSucc_map := by simp
        δ_succ_map := by
          rw [φ.δ_map _ (Fin.succ_ne_zero _)]
          simp
        δ_map_of_lt j hj := by
          rw [Fin.lt_def] at hj
          simp at hj
        δ_map_of_gt j hj := by
          rw [φ.δ_map _ (Fin.ne_zero_of_lt hj)] }

/-- **Exactness at `π_{n+1}(B, b)`.** A class of the base is in the image of
`π_{n+1}(E, e) → π_{n+1}(B, b)` iff the boundary map sends it to the trivial class. -/
theorem boundaryMap_eq_one_iff [KanComplex B] {n : ℕ} (g : SimplicialHomotopyGroup B (n + 1) b) :
    boundaryMap he g = 1 ↔ ∃ g' : SimplicialHomotopyGroup E (n + 1) e, map p b he g' = g := by
  have := kanComplex_of_fibration p
  constructor
  · induction g using induction_on with | h β => ?_
    intro hβ
    obtain ⟨φ⟩ := BoundaryLift.nonempty (p := p) he (e := e) β
    rw [boundaryMap_mk he φ, one_def] at hβ
    obtain ⟨T⟩ := nonempty_relStruct_of_mk_eq hβ
    have hT (t : Fin (n + 2)) : stdSimplex.δ t ≫ T.map ≫ (fiber p b).ι =
        if t = (Fin.last n).castSucc then stdSimplex.δ 0 ≫ φ.map else const e := by
      split_ifs with ht
      · subst ht
        rw [T.δ_castSucc_map_assoc, BoundaryLift.face_map_ι]
      · by_cases ht' : t = (Fin.last n).succ
        · subst ht'
          rw [T.δ_succ_map_assoc, const_map_fiber_ι]
        · rw [T.δ_map_of_lt_assoc t (by
            rw [Fin.lt_def]
            have := t.isLt
            simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_last] at ht ht' ⊢
            omega)]
          rfl
    have hφ' (t : Fin (n + 2)) : stdSimplex.δ t ≫ φ.map =
        if t = 0 then stdSimplex.δ 0 ≫ φ.map else const e := by
      split_ifs with ht
      · rw [ht]
      · exact φ.δ_map t ht
    let α (j : Fin (n + 3)) (_ : j ≠ Fin.last (n + 2)) : Δ[n + 1] ⟶ E :=
      if j = 0 then T.map ≫ (fiber p b).ι
      else if j = (Fin.last (n + 1)).castSucc then φ.map else const e
    have hα : horn.IsCompatible α := by
      rw [horn.isCompatible_iff]
      intro j k hj hk hjk
      have hk0 : k ≠ 0 := Fin.ne_zero_of_lt hjk
      have hkl := k.isLt
      rw [Fin.lt_def] at hjk
      simp only [ne_eq, Fin.ext_iff, Fin.val_last] at hk
      by_cases hj0 : j = 0
      · subst hj0
        simp only [α, hk0, ↓reduceIte]
        rw [hT]
        by_cases hkn : k = (Fin.last (n + 1)).castSucc
        · have e₁ : k.pred hk0 = (Fin.last n).castSucc := by
            simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_last] at hkn ⊢
            simp only [Fin.val_pred]
            omega
          rw [e₁]
          simp only [hkn, ↓reduceIte, Fin.castPred_zero]
        · have e₁ : k.pred hk0 ≠ (Fin.last n).castSucc := by
            simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last] at hkn ⊢
            simp only [Fin.val_pred]
            omega
          simp only [hkn, e₁, ↓reduceIte, comp_const]
      · have hjn : j ≠ (Fin.last (n + 1)).castSucc := by
          simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
          omega
        simp only [α, hj0, hk0, hjn, ↓reduceIte, comp_const]
        split_ifs
        · rw [hφ']
          have : j.castPred (Fin.ne_last_of_lt (Fin.lt_def.2 hjk)) ≠ 0 := by
            intro h
            apply hj0
            rw [← Fin.castSucc_castPred j (Fin.ne_last_of_lt (Fin.lt_def.2 hjk)), h,
              Fin.castSucc_zero]
          simp only [this, ↓reduceIte]
        · simp
    let Ω := hα.liftOfKanComplex
    have hΩ (j : Fin (n + 3)) (hj : j ≠ Fin.last (n + 2)) : stdSimplex.δ j ≫ Ω = α j hj :=
      hα.δ_liftOfKanComplex j hj
    have hα'' (k : Fin (n + 2)) :
        stdSimplex.δ k ≫ stdSimplex.δ (Fin.last (n + 1)).succ ≫ Ω = const e := by
      rw [stdSimplex.δ_comp_δ_assoc (Fin.le_last k), hΩ _ (by
        simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
        omega)]
      simp only [α]
      split_ifs with h₁ h₂
      · rw [hT]
        simp [Fin.ext_iff]
      · rw [hφ']
        simp [Fin.ext_iff]
      · simp
    let α' : E.PtSimplex (n + 1) e := ptSimplexOfδ _ hα''
    refine ⟨mk α', ?_⟩
    rw [map_mk]
    symm
    apply mk_eq_mk_of_relStruct
    exact
      { map := Ω ≫ p
        δ_castSucc_map := by
          rw [← Category.assoc, hΩ _ (by simp [Fin.ext_iff])]
          have h0 : (Fin.last (n + 1)).castSucc ≠ (0 : Fin (n + 3)) := by
            simp [Fin.ext_iff]
          simp only [α, h0, ↓reduceIte, φ.comp]
        δ_succ_map := by
          rw [PtSimplex.pushforward'_map, ptSimplexOfδ_map, Category.assoc]
        δ_map_of_lt j hj := by
          rw [Fin.lt_def] at hj
          simp only [Fin.val_castSucc, Fin.val_last] at hj
          rw [← Category.assoc, hΩ _ (by simp [Fin.ext_iff]; omega)]
          simp only [α]
          split_ifs with h₁ h₂
          · rw [Category.assoc, fiber_ι_comp, comp_const]
          · rw [Fin.ext_iff] at h₂
            simp only [Fin.val_castSucc, Fin.val_last] at h₂
            omega
          · rw [const_comp, he]
        δ_map_of_gt j hj := by
          rw [Fin.lt_def] at hj
          have := j.isLt
          simp at hj
          omega }
  · rintro ⟨g', rfl⟩
    induction g' using induction_on with | h α => ?_
    rw [map_mk, boundaryMap_mk he (⟨α.map, rfl, fun j _ ↦ α.δ_map j⟩ :
      BoundaryLift p e (α.pushforward' p b he)), one_def]
    congr 1
    ext : 1
    rw [← cancel_mono (fiber p b).ι, BoundaryLift.face_map_ι, const_map_fiber_ι]
    exact α.δ_map 0

end Exactness

end SimplicialHomotopyGroup

end HigherToposTheory
