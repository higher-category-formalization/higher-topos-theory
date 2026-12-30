module

public import HigherToposTheory.Chapter1.ReedyModelStructure
public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import Mathlib.CategoryTheory.SingleObj

/-!
# The Reedy structure on split meets

In the Karoubi envelope of a one-object meet monoid, an arrow is a common
lower bound of its endpoints. Its Reedy factorization uses that lower
bound as the middle object.
-/

public section

open CategoryTheory CategoryTheory.Idempotents

namespace HigherToposTheory.ReedyCategory

universe u

section

variable {M : Type u} [Monoid M] [SemilatticeInf M]
  (hMul : ∀ a b : M, a * b = a ⊓ b)

local notation "D" => Karoubi (SingleObj M)

include hMul in
private theorem comp_eq_inf {P Q R : D} (f : P ⟶ Q) (g : Q ⟶ R) :
    ((f ≫ g).f : M) = f.f ⊓ g.f := by
  change (g.f : M) * f.f = f.f ⊓ g.f
  rw [hMul, inf_comm]

include hMul in
private theorem le_source {P Q : D} (f : P ⟶ Q) : (f.f : M) ≤ P.p := by
  have h := Karoubi.p_comp f
  change (f.f : M) * P.p = f.f at h
  rw [hMul] at h
  exact inf_eq_left.mp h

include hMul in
private theorem le_target {P Q : D} (f : P ⟶ Q) : (f.f : M) ≤ Q.p := by
  have h := Karoubi.comp_p f
  change (Q.p : M) * f.f = f.f at h
  rw [hMul] at h
  exact inf_eq_right.mp h

include hMul in
private theorem obj_ext {P Q : D} (h : (P.p : M) = Q.p) : P = Q := by
  let e : P.X = Q.X := Subsingleton.elim _ _
  apply Karoubi.ext e
  change (eqToHom e : M) * P.p = (Q.p : M) * eqToHom e
  rw [hMul, hMul, h, inf_comm]

private def ofMeet (a : M) : D where
  X := SingleObj.star M
  p := a
  idem := by change a * a = a; rw [hMul, inf_idem]

private def ofBounds {P Q : D} (x : M) (hp : x ≤ P.p) (hq : x ≤ Q.p) : P ⟶ Q where
  f := x
  comm := by
    change ((Q.p : M) * x) * P.p = x
    rw [hMul, hMul, inf_eq_right.mpr hq, inf_eq_left.mpr hp]

private def leftMaps : MorphismProperty D := fun _ Q f ↦ f.f = Q.p
private def rightMaps : MorphismProperty D := fun P _ f ↦ f.f = P.p

private def factor {P Q : D} (f : P ⟶ Q) :
    leftMaps.MapFactorizationData rightMaps f where
  Z := ofMeet hMul f.f
  i := ofBounds hMul f.f (le_source hMul f) le_rfl
  p := ofBounds hMul f.f le_rfl (le_target hMul f)
  fac := Karoubi.hom_ext _ _ (by rw [comp_eq_inf hMul]; exact inf_idem _)
  hi := rfl
  hp := rfl

include hMul in
private theorem uniqueLift {A B X Y : D} {i : A ⟶ B} {p : X ⟶ Y}
    (hi : leftMaps i) (hp : rightMaps p) : HasUniqueLiftingProperty i p := by
  refine hasUniqueLiftingProperty_iff.mpr fun {f g} sq ↦ ?_
  change i.f = B.p at hi
  change p.f = X.p at hp
  have h : f.f = g.f := by
    have w := congrArg Karoubi.Hom.f sq.w
    rwa [comp_eq_inf hMul, comp_eq_inf hMul, hi, hp,
      inf_eq_left.mpr (le_target hMul f), inf_eq_right.mpr (le_source hMul g)] at w
  let l : B ⟶ X := ofBounds hMul f.f (by rw [h]; exact le_source hMul g) (le_target hMul f)
  refine ⟨l, ⟨Karoubi.hom_ext _ _ ?_, Karoubi.hom_ext _ _ ?_⟩, fun a ha ↦ ?_⟩
  · rw [comp_eq_inf hMul, hi]
    exact inf_eq_right.mpr (le_source hMul l)
  · rw [comp_eq_inf hMul, hp]
    exact (inf_eq_left.mpr (le_target hMul l)).trans h
  · apply Karoubi.hom_ext
    have w := congrArg Karoubi.Hom.f ha.1
    rwa [comp_eq_inf hMul, hi, inf_eq_right.mpr (le_source hMul a)] at w

include hMul in
private theorem meetFactorizationSystem : IsOrthogonalFactorizationSystem
    (leftMaps (M := M)) rightMaps where
  hasFactorization := ⟨fun f ↦ ⟨factor hMul f⟩⟩
  left_iff f := by
    refine ⟨fun hi {_ _} _ hp ↦ uniqueLift hMul hi hp, fun h ↦ ?_⟩
    let d := factor hMul f
    let sq : CommSq d.i f d.p (𝟙 _) := ⟨by rw [d.fac, Category.comp_id]⟩
    obtain ⟨l, hl, _⟩ := hasUniqueLiftingProperty_iff.mp (h d.p d.hp) sq
    have w := congrArg Karoubi.Hom.f hl.2
    rw [comp_eq_inf hMul, Karoubi.id_f] at w
    exact le_antisymm (le_target hMul f) (w ▸ inf_le_right)
  right_iff f := by
    refine ⟨fun hp {_ _} _ hi ↦ uniqueLift hMul hi hp, fun h ↦ ?_⟩
    let d := factor hMul f
    let sq : CommSq (𝟙 _) d.i f d.p := ⟨by rw [d.fac, Category.id_comp]⟩
    obtain ⟨l, hl, _⟩ := hasUniqueLiftingProperty_iff.mp (h d.i d.hi) sq
    have w := congrArg Karoubi.Hom.f hl.1
    rw [comp_eq_inf hMul, Karoubi.id_f] at w
    exact le_antisymm (le_source hMul f) (w ▸ inf_le_left)

include hMul in
private theorem iso_eq_id {P Q : D} (f : P ⟶ Q) [IsIso f] :
    ∃ h : P = Q, f = eqToHom h := by
  have hp := congrArg Karoubi.Hom.f (IsIso.hom_inv_id f)
  have hq := congrArg Karoubi.Hom.f (IsIso.inv_hom_id f)
  rw [comp_eq_inf hMul, Karoubi.id_f] at hp hq
  have hz : (P.p : M) = Q.p := by rw [← hp, ← hq, inf_comm]
  obtain rfl := obj_ext hMul hz
  refine ⟨rfl, Karoubi.hom_ext _ _ ?_⟩
  change f.f = P.p
  exact le_antisymm (le_source hMul f) (hp ▸ inf_le_left)

/-- The Karoubi envelope of a well-founded meet monoid carries a Reedy
structure. The two distinguished classes record which endpoint equals the
underlying meet. -/
def meetMonoidKaroubi [WellFoundedLT M] : ReedyCategory D where
  left := leftMaps
  right := rightMaps
  factorizationSystem := meetFactorizationSystem hMul
  iso_eqToHom f := iso_eq_id hMul f
  wellFounded_step := Subrelation.wf (r := InvImage (· < ·) (fun P : D ↦ (P.p : M)))
    (fun {P Q} h ↦ by
      rcases reedyStep_iff.mp h with ⟨hne, ⟨f, hR⟩ | ⟨f, hL⟩⟩
      · change (f.f : M) = P.p at hR
        change (P.p : M) < Q.p
        exact lt_of_le_of_ne (by rw [← hR]; exact le_target hMul f)
          (fun e ↦ hne (obj_ext hMul e))
      · change (f.f : M) = P.p at hL
        change (P.p : M) < Q.p
        exact lt_of_le_of_ne (by rw [← hL]; exact le_source hMul f)
          (fun e ↦ hne (obj_ext hMul e)))
    (InvImage.wf _ wellFounded_lt)

theorem meetMonoidKaroubi_hasTrivialEndomorphisms [WellFoundedLT M] :
    (meetMonoidKaroubi hMul).HasTrivialEndomorphisms where
  left_eq_id _ h := Karoubi.hom_ext _ _ h
  right_eq_id _ h := Karoubi.hom_ext _ _ h

end

end HigherToposTheory.ReedyCategory
