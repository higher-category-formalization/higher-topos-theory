module

public import HigherToposTheory.Chapter7.WielandRelationDifferential
public import HigherToposTheory.Chapter7.WielandPullbackImage
public import HigherToposTheory.Chapter7.WielandRelationCycle
public import HigherToposTheory.Chapter7.WielandRelationBoundary
public import HigherToposTheory.Chapter7.WielandRelationTensor

/-!
# The obstruction in the image of pullback

For HTT Warning 7.2.2.31 the family is indexed by a syzygy. Evaluating on
the next differential gives a cocycle one degree higher on the original
resolution. Its coefficient is the image of pullback, so a boundary gives
one correction even when pullback has a kernel.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

variable (M : UnstableModule) (s : ℕ) {A B : UnstableModule} (p : A.Hom B)
    (D : (freeCover (syzygy M s)).Hom B)

local notation "R" => projectiveResolution M
local notation "j" => kerIn (coverMap (syzygy M s))
local notation "I" => kerObj (quotientMap p)
local notation "ι" => kerIn (quotientMap p)

/-- Identify the obstruction by its values on every relation, and detect
simultaneous liftability by its boundary equation. -/
theorem relation_obstruction
    (h : ∀ k z, D.map k ((j).map k z) ∈ LinearMap.range (p.map k)) :
    ∃ c : ((R).P (s + 1)).Hom I,
      (∀ k x, (ι).map k (c.map k x) = D.map k (((R).d s).map k x)) ∧
      (R).Cycle (s + 1) c ∧
      ((R).Boundary (s + 1) c ↔ ∃ E : (freeCover (syzygy M s)).Hom A,
        ∀ k z, p.map k (E.map k ((j).map k z)) = D.map k ((j).map k z)) := by
  obtain ⟨c, hc⟩ := image_factor p (BrownGitler.precomp ((R).d s) D)
    ((relation_forall_iff M s (fun k u => D.map k u ∈ LinearMap.range (p.map k))).mpr h)
  obtain ⟨q, hq, hp⟩ := image_projection p
  have hi := kerIn_injective (quotientMap p)
  refine ⟨c, hc, relation_cycle R s D ι hi c hc, ?_⟩
  rw [relation_boundary_iff R s p q ι hq hi hp D c hc]
  exact exists_congr fun E =>
    relation_forall_iff M s (fun k u => p.map k (E.map k u) = D.map k u)

/-- It suffices for the relation values alone to land in an embedded positive
tensor inside the image. No condition on the rest of the image is needed. -/
theorem relation_lift_of_tensor {T : UnstableModule} {m b : ℕ}
    (hm : ∀ k, m < k → Subsingleton (M.grade k))
    (hb : ∀ k, b < k → Subsingleton (T.grade k)) (hf : ∀ k, Finite (T.grade k))
    (i : (positivePolynomialTensor T).Hom I) (hi : ∀ k, Function.Injective (i.map k))
    (h : ∀ k z, ∃ a, (ι).map k (i.map k a) = D.map k ((j).map k z)) :
    ∃ E : (freeCover (syzygy M s)).Hom A,
      ∀ k z, p.map k (E.map k ((j).map k z)) = D.map k ((j).map k z) := by
  have hr (k z) : D.map k ((j).map k z) ∈ LinearMap.range (p.map k) := by
    obtain ⟨a, ha⟩ := h k z
    obtain ⟨q, hq, hp⟩ := image_projection p
    obtain ⟨x, hx⟩ := hq k (i.map k a)
    exact ⟨x, by rw [← hp, hx, ha]⟩
  obtain ⟨c, hc, hz, he⟩ := relation_obstruction M s p D hr
  apply he.mp
  apply tensor_factor_boundary_of_injective R hm hb hf (s + 1) c i hi hz
  intro k x
  obtain ⟨a, ha⟩ := (relation_forall_iff M s
    (fun n u => ∃ y, (ι).map n (i.map n y) = D.map n u)).mpr h k x
  exact ⟨a, kerIn_injective (quotientMap p) k (ha.trans (hc k x).symm)⟩

end HigherToposTheory.WielandUnstableSquares.TensorResolution
