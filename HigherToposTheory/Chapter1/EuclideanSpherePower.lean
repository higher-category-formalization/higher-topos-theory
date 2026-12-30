module

public import HigherToposTheory.Chapter1.WeakHomotopySphere
import all HigherToposTheory.Chapter1.WeakHomotopySphere

/-!
# Power maps of pointed Euclidean spheres

Concatenate copies of the quotient cube along its first coordinate and descend
the result to the Euclidean sphere. Precomposition with the resulting based
map raises the class of every based sphere map to the specified power.
-/

public section

open scoped Topology Topology.Homotopy unitInterval

namespace HigherToposTheory.SpherePower

noncomputable section

variable {n : ℕ} {X : Type*} [TopologicalSpace X] {x : X}

/-- The cubical homotopy class of a sphere map with specified value at the pole. -/
def classAt (o : EuclideanSphere (n + 1)) (f : C(EuclideanSphere (n + 1), X)) (hf : f o = x) :
    π_ (n + 1) X x :=
  ⟦(⟨f.comp (sphereCube o), fun _ ht ↦ (congrArg f (sphereCube_boundary o ht)).trans hf⟩ :
    GenLoop (Fin (n + 1)) X x)⟧

private def powerLoop (a : GenLoop (Fin (n + 1)) X x) : ℕ → GenLoop (Fin (n + 1)) X x
  | 0 => GenLoop.const
  | k + 1 => GenLoop.transAt 0 a (powerLoop a k)

private def loopClass (a : GenLoop (Fin (n + 1)) X x) : π_ (n + 1) X x := ⟦a⟧

private theorem powerLoop_class (a : GenLoop (Fin (n + 1)) X x) (k : ℕ) :
    loopClass (powerLoop a k) = loopClass a ^ k := by
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih =>
    rw [pow_succ, ← ih]
    exact (HomotopyGroup.mul_spec (i := 0) (p := powerLoop a k) (q := a)).symm

private abbrev identityCube (o : EuclideanSphere (n + 1)) :
    GenLoop (Fin (n + 1)) (EuclideanSphere (n + 1)) o :=
  ⟨sphereCube o, fun _ ht ↦ sphereCube_boundary o ht⟩

/-- The based sphere self-map obtained by concatenating the identity cube `k` times. -/
def powerMap (o : EuclideanSphere (n + 1)) (k : ℕ) :
    C(EuclideanSphere (n + 1), EuclideanSphere (n + 1)) :=
  sphereMapOfGenLoop o (powerLoop (identityCube o) k)

private theorem sphereMapOfGenLoop_pole (o : EuclideanSphere (n + 1))
    (a : GenLoop (Fin (n + 1)) X x) : sphereMapOfGenLoop o a o = x := by
  let t : Fin (n + 1) → I := fun _ ↦ 0
  have ht : t ∈ Cube.boundary (Fin (n + 1)) := ⟨0, Or.inl rfl⟩
  calc
    sphereMapOfGenLoop o a o = sphereMapOfGenLoop o a (sphereCube o t) :=
      congrArg (sphereMapOfGenLoop o a) (sphereCube_boundary o ht).symm
    _ = a t := sphereMapOfGenLoop_apply o a t
    _ = x := a.property t ht

@[simp] theorem powerMap_pole (o : EuclideanSphere (n + 1)) (k : ℕ) : powerMap o k o = o :=
  sphereMapOfGenLoop_pole o _

/-- Every positive homotopy class is represented by a sphere map taking the chosen pole to `x`. -/
theorem exists_classAt (o : EuclideanSphere (n + 1)) (a : π_ (n + 1) X x) :
    ∃ (f : C(EuclideanSphere (n + 1), X)) (hf : f o = x), classAt o f hf = a := by
  obtain ⟨g, rfl⟩ := Quotient.exists_rep a
  refine ⟨sphereMapOfGenLoop o g, sphereMapOfGenLoop_pole o g, ?_⟩
  apply congrArg (Quotient.mk _)
  apply GenLoop.ext
  exact sphereMapOfGenLoop_apply o g

/-- Precomposition with the power map computes the group power on the class of
the given sphere map, at the caller's specified basepoint. -/
theorem classAt_comp_powerMap (o : EuclideanSphere (n + 1)) (k : ℕ)
    (f : C(EuclideanSphere (n + 1), X)) (hf : f o = x) :
    classAt o (f.comp (powerMap o k)) ((congrArg f (powerMap_pole o k)).trans hf) =
      (classAt o f hf) ^ k := by
  subst x
  have h : classAt o (f.comp (powerMap o k)) (congrArg f (powerMap_pole o k)) =
      homotopyGroupMap f o n (loopClass (powerLoop (identityCube o) k)) := by
    apply congrArg (Quotient.mk _)
    apply GenLoop.ext
    intro t
    exact congrArg f (sphereMapOfGenLoop_apply o (powerLoop (identityCube o) k) t)
  rw [h, powerLoop_class, map_pow]
  rfl

/-- Two pointed Euclidean sphere maps represent the same cubical homotopy class at pole `o`
if and only if they are homotopic relative to `{o}`. -/
theorem classAt_eq_iff_homotopicRel (o : EuclideanSphere (n + 1))
    (f g : C(EuclideanSphere (n + 1), X)) (hf : f o = x) (hg : g o = x) :
    classAt o f hf = classAt o g hg ↔ f.HomotopicRel g {o} := by
  constructor
  · intro h
    obtain ⟨H⟩ := Quotient.exact h
    let q := (ContinuousMap.id I).prodMap (sphereCube o)
    have hq : Function.Surjective q := Function.surjective_id.prodMap (sphereCube_surjective o)
    have hH (a b : I × (Fin (n + 1) → I)) (he : q a = q b) :
        H.toHomotopy a = H.toHomotopy b := by
      have ht : a.1 = b.1 := congrArg (Prod.fst : I × EuclideanSphere (n + 1) → I) he
      have hs : sphereCube o a.2 = sphereCube o b.2 :=
        congrArg (Prod.snd : I × EuclideanSphere (n + 1) → _) he
      rcases sphereCube_fiber o hs with hp | ⟨ha, hb⟩
      · exact congrArg H.toHomotopy (Prod.ext ht hp)
      · exact (H.prop a.1 a.2 ha).trans ((congrArg f hs).trans (H.prop b.1 b.2 hb).symm)
    let F := descendCompactSurjection q hq H.toHomotopy.toContinuousMap hH
    refine ⟨{
      toContinuousMap := F
      map_zero_left := fun y => by
        obtain ⟨t, rfl⟩ := sphereCube_surjective o y
        exact (descendCompactSurjection_apply q hq _ hH (0, t)).trans (H.toHomotopy.apply_zero t)
      map_one_left := fun y => by
        obtain ⟨t, rfl⟩ := sphereCube_surjective o y
        exact (descendCompactSurjection_apply q hq _ hH (1, t)).trans (H.toHomotopy.apply_one t)
      prop' := fun s y hy => by
        rw [Set.mem_singleton_iff.mp hy]
        let t₀ : Fin (n + 1) → I := fun _ => 0
        have ht₀ : t₀ ∈ Cube.boundary (Fin (n + 1)) := ⟨0, Or.inl rfl⟩
        have ho : sphereCube o t₀ = o := sphereCube_boundary o ht₀
        rw [← ho]
        exact (descendCompactSurjection_apply q hq _ hH (s, t₀)).trans (H.prop s t₀ ht₀) }⟩
  · rintro ⟨F⟩
    apply Quotient.sound
    refine ⟨{
      toFun := fun p => F (p.1, sphereCube o p.2)
      continuous_toFun := F.continuous.comp
        (continuous_fst.prodMk ((sphereCube o).continuous.comp continuous_snd))
      map_zero_left := fun t => F.apply_zero (sphereCube o t)
      map_one_left := fun t => F.apply_one (sphereCube o t)
      prop' := fun s t ht => by
        have ho : sphereCube o t = o := sphereCube_boundary o ht
        change F (s, sphereCube o t) = f (sphereCube o t)
        rw [ho]
        exact F.prop s o (Set.mem_singleton o) }⟩

/-- The constant sphere map represents the neutral element `1` in `π_{n+1}(X, x)`. -/
theorem classAt_const (o : EuclideanSphere (n + 1)) (x : X) :
    classAt o (ContinuousMap.const (EuclideanSphere (n + 1)) x) rfl = 1 := by
  rw [HomotopyGroup.one_def]
  rfl

/-- Postcomposing a pointed sphere map by a continuous map applies `homotopyGroupMap` to its
`classAt` class. -/
theorem homotopyGroupMap_classAt {Y : Type*} [TopologicalSpace Y] (o : EuclideanSphere (n + 1))
    (k : C(X, Y)) (f : C(EuclideanSphere (n + 1), X)) (hf : f o = x) :
    homotopyGroupMap k x n (classAt o f hf) =
      classAt o (k.comp f) (congrArg k hf) := by
  subst hf
  rfl

/-- Strict basepoint-preserving pole transfer homeomorphism between any two poles on `S^{n+1}`,
intertwining the collapsed-cube charts `sphereCube o₁` and `sphereCube o₂` on the nose. -/
def poleTransferHomeo (o₁ o₂ : EuclideanSphere (n + 1)) :
    EuclideanSphere (n + 1) ≃ₜ EuclideanSphere (n + 1) :=
  (onePointCubeInteriorSphere o₁).symm.trans (onePointCubeInteriorSphere o₂)

@[simp] theorem poleTransferHomeo_apply (o₁ o₂ : EuclideanSphere (n + 1)) :
    poleTransferHomeo o₁ o₂ o₁ = o₂ := by
  change onePointCubeInteriorSphere o₂ ((onePointCubeInteriorSphere o₁).symm
    (onePointCubeInteriorSphere o₁ OnePoint.infty)) = o₂
  rw [Homeomorph.symm_apply_apply]
  rfl

private theorem poleTransferHomeo_comp_sphereCube (o₁ o₂ : EuclideanSphere (n + 1))
    (t : Fin (n + 1) → I) :
    poleTransferHomeo o₁ o₂ (sphereCube o₁ t) = sphereCube o₂ t := by
  change onePointCubeInteriorSphere o₂ ((onePointCubeInteriorSphere o₁).symm
    (onePointCubeInteriorSphere o₁ (collapseBoundary t))) =
      onePointCubeInteriorSphere o₂ (collapseBoundary t)
  rw [Homeomorph.symm_apply_apply]

/-- Changing pole along `poleTransferHomeo o₁ o₂` preserves the exact element of `π_{n+1}(X, x)`
without a sign flip or homotopy. -/
theorem classAt_comp_poleTransferHomeo (o₁ o₂ : EuclideanSphere (n + 1))
    (f : C(EuclideanSphere (n + 1), X)) (hf : f o₂ = x) :
    classAt o₁
        (f.comp (poleTransferHomeo o₁ o₂ : C(EuclideanSphere (n + 1), EuclideanSphere (n + 1))))
        ((congrArg f (poleTransferHomeo_apply o₁ o₂)).trans hf) =
      classAt o₂ f hf := by
  apply congrArg (Quotient.mk _)
  apply GenLoop.ext
  intro t
  exact congrArg f (poleTransferHomeo_comp_sphereCube o₁ o₂ t)

/-- `poleTransferHomeo o₁ o₂` strictly conjugates `powerMap o₁ k` to `powerMap o₂ k`
on the nose. -/
theorem poleTransferHomeo_comp_powerMap (o₁ o₂ : EuclideanSphere (n + 1)) (k : ℕ) :
    (poleTransferHomeo o₁ o₂ : C(_, _)).comp (powerMap o₁ k) =
      (powerMap o₂ k).comp (poleTransferHomeo o₁ o₂ : C(_, _)) := by
  have hloop : ∀ (m : ℕ) (t : Fin (n + 1) → I),
      poleTransferHomeo o₁ o₂ (powerLoop (identityCube o₁) m t) =
        powerLoop (identityCube o₂) m t := by
    intro m
    induction m with
    | zero =>
      intro t
      exact poleTransferHomeo_apply o₁ o₂
    | succ m ih =>
      intro t
      change poleTransferHomeo o₁ o₂
        (GenLoop.transAt 0 (identityCube o₁) (powerLoop (identityCube o₁) m) t) =
        GenLoop.transAt 0 (identityCube o₂) (powerLoop (identityCube o₂) m) t
      simp only [GenLoop.transAt, GenLoop.coe_copy]
      split
      · exact poleTransferHomeo_comp_sphereCube o₁ o₂ _
      · exact ih _
  apply ContinuousMap.ext
  intro y
  obtain ⟨t, rfl⟩ := sphereCube_surjective o₁ y
  change poleTransferHomeo o₁ o₂ (powerMap o₁ k (sphereCube o₁ t)) =
    powerMap o₂ k (poleTransferHomeo o₁ o₂ (sphereCube o₁ t))
  rw [poleTransferHomeo_comp_sphereCube, powerMap, powerMap,
    sphereMapOfGenLoop_apply, sphereMapOfGenLoop_apply]
  exact hloop k t

end

end HigherToposTheory.SpherePower
