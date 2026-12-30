module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-! # The based homogeneous bar cover of a discrete group

For [HTT Remark 1.2.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf), isolate a discrete-group simplicial prerequisite, not the general loop-space realization comparison. The source has the homogeneous coordinates and simplex operators of Mathlib\'s `classifyingSpaceUniversalCover`; we use their explicit underlying simplicial set, not its homological resolution. Every naturality square of the projection to the actual one-object nerve is a pullback, its diagonal orbit quotient is that nerve, and its total space has a standard simplicial contraction. Composition order matters for a nonabelian group.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial
universe u
namespace HigherToposTheory.HomogeneousBar
variable {G : Type u} [Group G]

/-- The ordinary (left homogeneous) bar coordinates. Faces delete and degeneracies repeat entries. -/
def coordinates (G : Type u) : SSet.{u} where
  obj Δ := Fin (Δ.unop.len + 1) → G
  map f := ↾fun x => x ∘ f.unop.toOrderHom

/-- Inverting vertex labels uses Mathlib's difference functor with the diagonal *left* action. -/
def simplex {n : ℕ} (x : Fin (n+1) → G) : ComposableArrows (SingleObj G) n :=
  SingleObj.differenceFunctor (fun i => (x i)⁻¹)

lemma simplex_map {n : ℕ} (x : Fin (n+1) → G) {i j} (f : i ⟶ j) :
    (simplex x).map f = (x j)⁻¹ * x i := by simp [simplex]

/-- The projection lands in the actual categorical nerve, not an abstract tuple of increments. -/
def projection (G : Type u) [Group G] : coordinates G ⟶ nerve (SingleObj G) where
  app _ := ↾simplex
  naturality _ _ _ := rfl

/-- The unique ordinal arrow from vertex zero. -/
def fromZero {n : ℕ} (i : Fin (n+1)) : (0 : Fin (n+1)) ⟶ i :=
  homOfLE (Fin.zero_le i)

/-- Transport based at zero; the inverse appears because composition in SingleObj is reversed. -/
def liftZero {n : ℕ} (s : ComposableArrows (SingleObj G) n) (i : Fin (n+1)) : G :=
  (s.map (fromZero i))⁻¹

private lemma compose_fromZero {n : ℕ} (s : ComposableArrows (SingleObj G) n) {i j}
    (f : i ⟶ j) : (s.map (fromZero j) : G) = s.map f * s.map (fromZero i) := by
  exact s.map_comp (fromZero i) f

lemma liftZero_spec {n : ℕ} (s : ComposableArrows (SingleObj G) n) :
    simplex (liftZero s) = s := by
  refine CategoryTheory.Functor.ext (F := simplex (liftZero s)) (G := s) (fun _ => rfl) ?_
  intro i j f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [simplex_map]
  change (s.map (fromZero j) : G)⁻¹⁻¹ * (s.map (fromZero i) : G)⁻¹ = s.map f
  rw [inv_inv, compose_fromZero s f, mul_inv_cancel_right]

lemma simplex_translate {n : ℕ} (g : G) (x : Fin (n+1) → G) :
    simplex (fun i => g * x i) = simplex x := by
  refine CategoryTheory.Functor.ext (F := simplex (fun i => g * x i)) (G := simplex x)
    (fun _ => rfl) ?_
  intro i j f
  simp [simplex_map, mul_assoc]

/-- Lift a simplex with arbitrary prescribed label at an arbitrary vertex (not only at 0). -/
def liftAt {n : ℕ} (s : ComposableArrows (SingleObj G) n) (k : Fin (n+1)) (a : G) :
    Fin (n+1) → G := fun i => (a * (liftZero s k)⁻¹) * liftZero s i

@[simp] lemma liftAt_at {n : ℕ} (s : ComposableArrows (SingleObj G) n)
    (k : Fin (n+1)) (a : G) : liftAt s k a k = a := by simp [liftAt]

@[simp] lemma simplex_liftAt {n : ℕ} (s : ComposableArrows (SingleObj G) n)
    (k : Fin (n+1)) (a : G) : simplex (liftAt s k a) = s :=
  (simplex_translate _ _).trans (liftZero_spec s)

@[simp] lemma liftZero_simplex {n : ℕ} (x : Fin (n+1) → G) (i : Fin (n+1)) :
    liftZero (simplex x) i = (x 0)⁻¹ * x i := by simp [liftZero, simplex_map]

@[simp] lemma liftAt_simplex {n : ℕ} (x : Fin (n+1) → G) (k : Fin (n+1)) :
    liftAt (simplex x) k (x k) = x := by
  funext i
  simp [liftAt]

theorem existsUnique_lift {n : ℕ} (s : ComposableArrows (SingleObj G) n)
    (k : Fin (n+1)) (a : G) : ∃! x : Fin (n+1) → G, simplex x = s ∧ x k = a := by
  refine ⟨liftAt s k a, ⟨simplex_liftAt .., liftAt_at ..⟩, ?_⟩
  rintro x ⟨rfl, rfl⟩
  exact (liftAt_simplex x k).symm


/-- Naturality for a pointed operator; unlike the zero-based normalization it includes maps
not preserving the zeroth vertex, and in particular arbitrary face and degeneracy maps. -/
theorem liftAt_naturality {Δ Γ : SimplexCategory} (f : Δ ⟶ Γ)
    (s : (nerve (SingleObj G)).obj (op Γ)) (k : Fin (Δ.len+1)) (a : G) :
    liftAt ((nerve (SingleObj G)).map f.op s) k a = liftAt s (f.toOrderHom k) a ∘ f.toOrderHom := by
  let x := liftAt s (f.toOrderHom k) a
  have e := ConcreteCategory.congr_hom ((projection G).naturality f.op) x
  change simplex (x ∘ f.toOrderHom) = (nerve (SingleObj G)).map f.op (simplex x) at e
  rw [show simplex x = s from simplex_liftAt ..] at e
  have h : (x ∘ f.toOrderHom) k = a := liftAt_at ..
  exact (congrArg₂ (fun t b => liftAt t k b) e.symm h.symm).trans (liftAt_simplex (x ∘ f.toOrderHom) k)


/-- For every simplicial operator a lift of the restricted simplex, together with the
unrestricted base simplex, extends uniquely. This describes the actual square, not just
its map of cardinalities. -/
theorem unique_extension {Δ Γ : SimplexCategory} (f : Δ ⟶ Γ)
    (s : (nerve (SingleObj G)).obj (op Γ)) (y : Fin (Δ.len+1) → G)
    (hy : simplex y = (nerve (SingleObj G)).map f.op s) :
    ∃! x : Fin (Γ.len+1) → G, x ∘ f.toOrderHom = y ∧ simplex x = s := by
  let x := liftAt s (f.toOrderHom 0) (y 0)
  have ex : x ∘ f.toOrderHom = y := by
    change liftAt s (f.toOrderHom 0) (y 0) ∘ f.toOrderHom = y
    rw [← liftAt_naturality, ← hy, liftAt_simplex]
  refine ⟨x, ⟨ex, simplex_liftAt ..⟩, ?_⟩
  rintro z ⟨hz, hs⟩
  have h0 := congrFun hz 0
  change z (f.toOrderHom 0) = y 0 at h0
  exact (liftAt_simplex z (f.toOrderHom 0)).symm.trans
    (congrArg₂ (fun t b => liftAt t (f.toOrderHom 0) b) hs h0)

/-- The projection is equifibered: *every* naturality square is a categorical pullback in Type. -/
theorem projection_isPullback {Δ Γ : SimplexCategoryᵒᵖ} (f : Δ ⟶ Γ) :
    IsPullback ((coordinates G).map f) ((projection G).app Δ) ((projection G).app Γ)
      ((nerve (SingleObj G)).map f) := by
  let w := (projection G).naturality f
  apply IsPullback.of_isLimit (c := Limits.PullbackCone.mk _ _ w)
  classical
  let h (c : Limits.PullbackCone ((projection G).app Γ) ((nerve (SingleObj G)).map f))
      (z : c.pt) := unique_extension f.unop (c.snd z) (c.fst z)
        (ConcreteCategory.congr_hom c.condition z)
  apply Limits.PullbackCone.IsLimit.mk w
    (fun c => ↾fun z => (h c z).exists.choose)
  · intro c; ext z; exact (h c z).exists.choose_spec.1
  · intro c; ext z; exact (h c z).exists.choose_spec.2
  · intro c p h₁ h₂
    ext z
    apply (h c z).unique _ (h c z).exists.choose_spec
    exact ⟨ConcreteCategory.congr_hom h₁ z, ConcreteCategory.congr_hom h₂ z⟩

abbrev Orbit (G : Type u) [Group G] (n : ℕ) :=
  Quotient (MulAction.orbitRel G (Fin (n+1) → G))

/-- The diagonal-action quotient is formed on the actual homogeneous coordinates in each degree. -/
def orbits (G : Type u) [Group G] : SSet.{u} where
  obj Δ := Orbit G Δ.unop.len
  map f := ↾(Quotient.map (fun x => x ∘ f.unop.toOrderHom) (by
    intro x y h
    obtain ⟨a, rfl⟩ := MulAction.mem_orbit_iff.mp h
    exact MulAction.mem_orbit_iff.mpr ⟨a, rfl⟩))
  map_id _ := by ext t; induction t using Quotient.inductionOn; rfl
  map_comp _ _ := by ext t; induction t using Quotient.inductionOn; rfl

/-- Degreewise identification; the inverse chooses the lift at zero and then forgets the choice. -/
def orbitEquiv (G : Type u) [Group G] (n : ℕ) : Orbit G n ≃ ComposableArrows (SingleObj G) n where
  toFun := Quotient.lift simplex (by
    intro x y h
    obtain ⟨a, rfl⟩ := MulAction.mem_orbit_iff.mp h
    exact simplex_translate a y)
  invFun s := Quotient.mk _ (liftZero s)
  right_inv := liftZero_spec
  left_inv q := Quotient.inductionOn q (fun x => Quotient.sound
    (MulAction.mem_orbit_iff.mpr ⟨(x 0)⁻¹, funext (fun i => (liftZero_simplex x i).symm)⟩))

/-- The pointed equivalences descend to an isomorphism of simplicial sets, including degeneracies. -/
def quotientIsoNerve (G : Type u) [Group G] : orbits G ≅ nerve (SingleObj G) :=
  NatIso.ofComponents (fun Δ => (orbitEquiv G Δ.unop.len).toIso) (by
    intro Δ Γ f
    ext q
    induction q using Quotient.inductionOn
    rfl)


/-- Quotient map by the diagonal *left* action on every simplex. -/
def orbitProjection (G : Type u) [Group G] : coordinates G ⟶ orbits G where
  app _ := ↾fun x => Quotient.mk _ x
  naturality _ _ _ := rfl

theorem projection_factors : orbitProjection G ≫ (quotientIsoNerve G).hom = projection G := rfl

/-- A lifted simplex is exactly a base simplex plus one chosen lift of any single vertex. -/
def pointedEquiv (G : Type u) [Group G] {n : ℕ} (k : Fin (n+1)) :
    (Fin (n+1) → G) ≃ G × ComposableArrows (SingleObj G) n where
  toFun x := (x k, simplex x)
  invFun p := liftAt p.2 k p.1
  left_inv x := liftAt_simplex x k
  right_inv _ := Prod.ext (liftAt_at ..) (simplex_liftAt ..)

open scoped MonoidalCategory

/-- A simplicial contraction of the total space to the vertex labelled by the identity.
This does not require formally identifying topological loops of a realization. -/
def contraction (G : Type u) [Group G] : coordinates G ⊗ Δ[1] ⟶ coordinates G where
  app Δ := ↾fun z i => if (SSet.stdSimplex.objEquiv (n := ⦋1⦌) (m := Δ) z.2).toOrderHom i = 0 then z.1 i else 1
  naturality _ _ _ := rfl

theorem contraction_zero : SSet.ι₀ ≫ contraction G = 𝟙 (coordinates G) := by
  ext n t
  funext i
  rfl

theorem contraction_one : SSet.ι₁ ≫ contraction G = SSet.const (X := coordinates G) (fun _ => 1) := by
  ext n t
  funext i
  rfl

end HigherToposTheory.HomogeneousBar
