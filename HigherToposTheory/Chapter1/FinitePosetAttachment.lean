module

public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import HigherToposTheory.Chapter1.RealizedPrism
public import HigherToposTheory.Chapter1.AttachmentHomotopyInvariance

/-!
# Finite poset mapping-cylinder cone attachment

For any monotone map `f : P →o Q` between finite posets, Barmak's non-Hausdorff
mapping cylinder with an apex attached over `P` is again a finite poset `Obj f`.
Its nerve is a finite simplicial set decomposing as the strict categorical pushout
of the mapping-cylinder nerve and the cone nerve `nerve (WithTop P)` along `nerve P`.
The projection from the mapping cylinder to `Q` admits a simplicial deformation
retraction whose geometric realization via `RealizedPrism` is a homotopy equivalence.

This supplies the finite simplicial attachment step for the converse direction of
[HTT Example 1.2.14.2, p. 49](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=67).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits SSet Opposite MonoidalCategory
open scoped Simplicial unitInterval

universe u

namespace HigherToposTheory
namespace FinitePosetAttachment

noncomputable section

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

/-- The finite poset obtained by forming Barmak's mapping cylinder of `f : P →o Q`
and adjoining an apex above `P` (incomparable to `Q`). -/
inductive Obj (f : P →o Q) where
  | src (p : P)
  | dst (q : Q)
  | apex

variable (f : P →o Q)

def ord : Obj f → Obj f → Prop
| .src p, .src p' => p ≤ p'
| .dst q, .dst q' => q ≤ q'
| .src p, .dst q => f p ≤ q
| .src _, .apex => True
| .apex, .apex => True
| _, _ => False

instance : PartialOrder (Obj f) where
  le := ord f
  le_refl a := by cases a <;> simp [ord]
  le_trans a b c := by
    cases a <;> cases b <;> cases c <;> simp only [ord] <;> try tauto
    all_goals intro h k
    all_goals first
      | exact h.trans k
      | exact (f.monotone h).trans k
  le_antisymm a b := by
    cases a <;> cases b <;> simp only [ord] <;> try tauto
    all_goals intro h k; congr 1; exact le_antisymm h k

def source (p : P) : Obj f := .src p
def target (q : Q) : Obj f := .dst q

/-- The mapping cylinder subposet (everything except the apex). -/
def cylinder : Set (Obj f) := {a | a ≠ .apex}

/-- The cone subposet (the source together with the apex). -/
def cone : Set (Obj f) := {a | ∀ q, a ≠ .dst q}

abbrev uniqueSeam : Set (Obj f) := cylinder f ∩ cone f

def ICyl : P →o cylinder f where
  toFun p := ⟨.src p, by simp [cylinder]⟩
  monotone' := fun _ _ h => h

def JCyl : Q →o cylinder f where
  toFun q := ⟨.dst q, by simp [cylinder]⟩
  monotone' := fun _ _ h => h

def projCyl : cylinder f →o Q where
  toFun a := match a with
    | ⟨.src p, _⟩ => f p
    | ⟨.dst q, _⟩ => q
    | ⟨.apex, h⟩ => False.elim (h rfl)
  monotone' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    cases a <;> cases b <;> first
      | exact False.elim (ha rfl)
      | exact False.elim (hb rfl)
      | exact False.elim h
      | exact f.monotone h
      | exact h

theorem proj_section (q : Q) : projCyl f (JCyl f q) = q := rfl
theorem proj_source (p : P) : projCyl f (ICyl f p) = f p := rfl

theorem unitCyl (a : cylinder f) : a ≤ JCyl f (projCyl f a) := by
  obtain ⟨a, ha⟩ := a
  cases a with
  | src p => exact le_refl (f p)
  | dst q => exact le_refl q
  | apex => exact False.elim (ha rfl)

def fullN {T : Type u} [PartialOrder T] (S : Set T) : (nerve T).Subcomplex where
  obj _ := {s | ∀ j, s.obj j ∈ S}
  map _ _ hs _ := hs _

def fullIso {T : Type u} [PartialOrder T] (S : Set T) : (fullN S).toSSet ≅ nerve S where
  hom :=
    { app _ := ↾fun s =>
        (show Monotone (fun j => (⟨s.val.obj j, s.property j⟩ : S)) from s.val.monotone).functor
      naturality _ _ _ := by ext s j; rfl }
  inv :=
    { app _ := ↾fun s =>
        ⟨s ⋙ (show Monotone (Subtype.val : S → T) from fun _ _ h => h).functor,
          fun j => (s.obj j).property⟩
      naturality _ _ _ := by ext s; rfl }
  hom_inv_id := by ext d s; rfl
  inv_hom_id := by ext d s j; rfl

theorem cover_nerve : fullN (cylinder f) ⊔ fullN (cone f) = ⊤ := by
  ext d s
  change ((∀ j, s.obj j ≠ .apex) ∨ ∀ j q, s.obj j ≠ .dst q) ↔ True
  constructor
  · tauto
  · intro _
    by_cases hs : ∀ j, s.obj j ≠ .apex
    · exact Or.inl hs
    · right; push Not at hs
      obtain ⟨j, hj⟩ := hs
      intro k q hk
      rcases le_total j k with h | h
      · have hh := s.monotone h; rw [hj, hk] at hh; exact hh
      · have hh := s.monotone h; rw [hj, hk] at hh; exact hh

theorem seam_nerve : fullN (cylinder f) ⊓ fullN (cone f) = fullN (uniqueSeam f) := by
  ext d s
  change ((∀ j, _) ∧ (∀ j, _)) ↔ (∀ j, _ ∧ _)
  exact forall_and.symm

theorem sq :
    Subcomplex.BicartSq (fullN (uniqueSeam f)) (fullN (cylinder f)) (fullN (cone f)) ⊤ :=
  { sup_eq := cover_nerve f, inf_eq := seam_nerve f }

theorem attachment_isPushout :
    IsPushout (Subcomplex.homOfLE (sq f).le₁₂) (Subcomplex.homOfLE (sq f).le₁₃)
      (Subcomplex.homOfLE (sq f).le₂₄) (Subcomplex.homOfLE (sq f).le₃₄) :=
  (sq f).isPushout

def tag (z : Obj f) : Option (P ⊕ Q) := match z with
  | .src p => some (.inl p)
  | .dst q => some (.inr q)
  | .apex => none

instance [Finite P] [Finite Q] : Finite (Obj f) := by
  let _ : Fintype P := Fintype.ofFinite _
  let _ : Fintype Q := Fintype.ofFinite _
  exact Finite.of_injective (tag f) (by intro a b; cases a <;> cases b <;> simp [tag])

/-- The nerve of any finite partial order is a finite simplicial set. -/
theorem nerveFin {T : Type u} [PartialOrder T] [Finite T] : (nerve T).Finite := by
  classical
  let _ : Fintype T := Fintype.ofFinite _
  let _ : (nerve T).HasDimensionLT (Fintype.card T) := ⟨fun n hn => by
    ext s
    change s ∈ (nerve T).degenerate n ↔ True
    rw [SSet.mem_degenerate_iff_notMem_nonDegenerate, iff_true]
    intro hs
    have hh := Fintype.card_le_of_injective _
      ((PartialOrder.mem_nerve_nonDegenerate_iff_injective s).mp hs)
    simp only [Fintype.card_fin] at hh
    omega⟩
  apply SSet.finite_of_hasDimensionLT _ (Fintype.card T)
  intro n _
  apply Finite.of_injective (f := fun a : (nerve T).nonDegenerate n => a.val.obj)
  intro s s' h
  apply Subtype.ext
  ext j
  exact congrFun h j

theorem finite_model [Finite P] [Finite Q] : (nerve (Obj f)).Finite := nerveFin

def move (t : Fin 2) (a : cylinder f) : cylinder f :=
  if t = 0 then a else JCyl f (projCyl f a)

theorem move_le {s t : Fin 2} (h : s ≤ t) {a b : cylinder f} (k : a ≤ b) :
    move f s a ≤ move f t b := by
  by_cases hs : s = 0 <;> by_cases ht : t = 0
  · simpa [move, hs, ht] using k
  · simpa [move, hs, ht] using k.trans (unitCyl f b)
  · exact (hs (le_antisymm (ht ▸ h) (Fin.zero_le _))).elim
  · simpa [move, hs, ht] using (JCyl f).monotone ((projCyl f).monotone k)

def sweep : (Δ[1] : SSet.{u}) ⊗ nerve (cylinder f) ⟶ nerve (cylinder f) where
  app _ := ↾fun z =>
    (show Monotone (fun j => move f (stdSimplex.asOrderHom z.1 j) (z.2.obj j)) from
      fun _ _ h => move_le f ((stdSimplex.asOrderHom z.1).monotone h) (z.2.monotone h)).functor
  naturality _ _ _ := by ext z j; rfl

def inclAt {T : Type u} [PartialOrder T] (t : Fin 2) :
    nerve T ⟶ (Δ[1] : SSet.{u}) ⊗ nerve T :=
  CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm t)) (𝟙 _)

theorem sweep_zero : inclAt 0 ≫ sweep f = 𝟙 _ := by ext d s j; rfl

theorem sweep_one :
    inclAt 1 ≫ sweep f = nerveMap ((projCyl f).monotone.functor ⋙ (JCyl f).monotone.functor) := by
  ext d s j; rfl

theorem sweep_fixed :
    ((Δ[1] : SSet.{u}) ◁ nerveMap (JCyl f).monotone.functor) ≫ sweep f =
      CartesianMonoidalCategory.snd _ _ ≫ nerveMap (JCyl f).monotone.functor := by
  ext d z j
  change (move f (stdSimplex.asOrderHom z.1 j) (JCyl f (z.2.obj j))).val = (JCyl f (z.2.obj j)).val
  simp [move, proj_section]

def coneIso : WithTop P ≃o cone f where
  toFun x := match x with
    | none => ⟨.apex, by intro q; simp⟩
    | some p => ⟨.src p, by intro q; simp⟩
  invFun z := match z with
    | ⟨.apex, _⟩ => ⊤
    | ⟨.src p, _⟩ => p
    | ⟨.dst q, h⟩ => False.elim (h q rfl)
  left_inv x := by cases x <;> rfl
  right_inv z := by
    rcases z with ⟨z, h⟩; cases z <;> first
      | rfl
      | exact (h _ rfl).elim
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> simp
    all_goals first
      | exact fun h => h
      | exact True.intro
      | exact Iff.rfl

def seamIso : P ≃o uniqueSeam f where
  toFun p := ⟨.src p, by simp [uniqueSeam, cylinder, cone]⟩
  invFun z := match z with
    | ⟨.src p, _⟩ => p
    | ⟨.dst q, h⟩ => False.elim (h.2 q rfl)
    | ⟨.apex, h⟩ => False.elim (h.1 rfl)
  left_inv _ := rfl
  right_inv z := by
    rcases z with ⟨z, h⟩; cases z <;> first
      | rfl
      | exact (h.2 _ rfl).elim
      | exact (h.1 rfl).elim
  map_rel_iff' := Iff.rfl

def ordIsoN {S T : Type u} [PartialOrder S] [PartialOrder T] (e : S ≃o T) :
    nerve S ≅ nerve T where
  hom := nerveMap e.monotone.functor
  inv := nerveMap e.symm.monotone.functor
  hom_inv_id := by ext d z j; exact e.symm_apply_apply _
  inv_hom_id := by ext d z j; exact e.apply_symm_apply _

def coneSource : P →o WithTop P where
  toFun := WithTop.some
  monotone' := fun _ _ h => WithTop.coe_le_coe.mpr h

def cylToObj : cylinder f →o Obj f where
  toFun := Subtype.val
  monotone' := fun _ _ h => h

def coneToObj : WithTop P →o Obj f where
  toFun x := (coneIso f x).val
  monotone' := (coneIso f).monotone

theorem explicit_square :
    IsPushout (nerveMap (ICyl f).monotone.functor)
      (nerveMap (coneSource (P := P)).monotone.functor)
      (nerveMap (cylToObj f).monotone.functor)
      (nerveMap (coneToObj f).monotone.functor) := by
  apply (attachment_isPushout f).of_iso
    ((ordIsoN (seamIso f)) ≪≫ (fullIso (uniqueSeam f)).symm).symm
    (fullIso (cylinder f))
    ((ordIsoN (coneIso f)) ≪≫ (fullIso (cone f)).symm).symm
    (Subcomplex.topIso _)
  · ext d s j
    exact (congrArg Subtype.val ((seamIso f).apply_symm_apply ⟨s.val.obj j, s.property j⟩)).symm
  · ext d s j
    apply (coneIso f).injective
    apply Subtype.ext
    change ((coneIso f) ((coneIso f).symm ⟨s.val.obj j, (sq f).le₁₃ d s.property j⟩)).val =
      ((seamIso f) ((seamIso f).symm ⟨s.val.obj j, s.property j⟩)).val
    rw [(coneIso f).apply_symm_apply, (seamIso f).apply_symm_apply]
  · ext d s; rfl
  · ext d s j
    exact (congrArg Subtype.val ((coneIso f).apply_symm_apply ⟨s.val.obj j, s.property j⟩)).symm

theorem realized_square :
    IsPushout (SSet.toTop.map (nerveMap (ICyl f).monotone.functor))
      (SSet.toTop.map (nerveMap (coneSource (P := P)).monotone.functor))
      (SSet.toTop.map (nerveMap (cylToObj f).monotone.functor))
      (SSet.toTop.map (nerveMap (coneToObj f).monotone.functor)) :=
  (explicit_square f).map SSet.toTop

abbrev G (x : SSet.{u}) := SSet.toTop.obj x
abbrev Cn := nerve (cylinder f)
abbrev J := nerveMap (JCyl f).monotone.functor
abbrev R := nerveMap (projCyl f).monotone.functor

theorem JR : J f ≫ R f = 𝟙 _ := by ext d z j; rfl
theorem IJ : nerveMap (ICyl f).monotone.functor ≫ R f = nerveMap f.monotone.functor := by
  ext d z j; rfl

/-- Compare `RealizedPrism.face` with `inclAt` on nerves of posets. -/
theorem book_face_eq {T : Type u} [PartialOrder T] (right : Bool) :
    RealizedPrism.face (nerve T) right = inclAt (if right then 1 else 0) := by
  apply CategoryTheory.NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  exact (RealizedPrism.face_app right m x).trans (by cases right <;> rfl)

/-- Realizing the mapping cylinder projection gives a topological homotopy equivalence
via the Book's `RealizedPrism` product comparison. -/
def realizeRetraction :
    ContinuousMap.HomotopyEquiv (G (Cn f)) (G (nerve Q)) where
  toFun := (SSet.toTop.map (R f)).hom
  invFun := (SSet.toTop.map (J f)).hom
  right_inv := by
    have h : (SSet.toTop.map (R f)).hom.comp (SSet.toTop.map (J f)).hom = ContinuousMap.id _ := by
      ext x
      change (SSet.toTop.map _) ((SSet.toTop.map _) x) = x
      rw [← SSet.toTop.map_comp_apply, JR, SSet.toTop.map_id]; rfl
    rw [h]
  left_inv := by
    let e := RealizedPrism.homeo (Cn f)
    have hf0 : inclAt (T := cylinder f) 0 = RealizedPrism.face (Cn f) false :=
      (book_face_eq false).symm
    have hf1 : inclAt (T := cylinder f) 1 = RealizedPrism.face (Cn f) true :=
      (book_face_eq true).symm
    have e0 : ∀ x, e (SSet.toTop.map (inclAt 0) x) = (0, x) := fun x => by
      rw [hf0]
      exact RealizedPrism.homeo_face false x
    have e1 : ∀ x, e (SSet.toTop.map (inclAt 1) x) = (1, x) := fun x => by
      rw [hf1]
      exact RealizedPrism.homeo_face true x
    apply ContinuousMap.Homotopic.symm
    constructor
    refine ⟨(SSet.toTop.map (sweep f)).hom.comp e.symm, ?_, ?_⟩
    · intro x
      change SSet.toTop.map (sweep f) (e.symm (0, x)) = x
      rw [← e0 x, e.symm_apply_apply, ← SSet.toTop.map_comp_apply, sweep_zero, SSet.toTop.map_id]
      rfl
    · intro x
      change SSet.toTop.map (sweep f) (e.symm (1, x)) =
        SSet.toTop.map (J f) (SSet.toTop.map (R f) x)
      rw [← e1 x, e.symm_apply_apply, ← SSet.toTop.map_comp_apply, sweep_one,
        ← SSet.toTop.map_comp_apply]
      rfl

theorem realizeProjection_he : AttachmentHomotopy.HE (SSet.toTop.map (R f)).hom :=
  let a := realizeRetraction f
  ⟨a.invFun, a.left_inv, a.right_inv⟩

end

end FinitePosetAttachment
end HigherToposTheory
