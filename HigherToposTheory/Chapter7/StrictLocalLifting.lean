module

public import HigherToposTheory.Chapter6.LocalModelStructure.BooleanEquivalence
public import HigherToposTheory.Chapter6.LocalModelStructure.LocalEquivalences
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite

/-!
# Strict local lifting for simplicial presheaves

Let `(C, J)` be a small site and `f : F ⟶ G` a map of simplicial presheaves on `C`. For a map
`i : K ⟶ L` of simplicial sets, `f` has the *local right lifting property* against `i`
(`LocallyLift J i f`) when Main's lift-to-square map `LocalModelStructure.liftToSq i f` is
locally surjective. By `LocalModelStructure.isLocallySurjective_liftToSq_iff` this says that each
square `K ⟶ F(T)`, `L ⟶ G(T)` acquires actual lifts, satisfying both equations on the nose,
along the arrows of a covering sieve (`LocalModelStructure.generalStrictLiftSieve`);
`locallyLift_iff_exists` restates this with an explicit sieve.

`StrictLocalAcyclic J f` asks for local lifting against every boundary inclusion
`∂Δ[n] ⟶ Δ[n]`, `n ≥ 0`: the local acyclic fibrations of
[Dugger–Hollander–Isaksen, *Hypercovers and simplicial presheaves*, §5](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/DHI.pdf#page=13),
used for the hypercover description of the shape in
[HTT Example 7.1.6.9(2)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=733)
(April 2017, printed p. 715). It is Main's `LocalModelStructure.HasLocalSimplicialLifts`
(`strictLocalAcyclic_iff`).

## Main results

- `strictLocalAcyclic_iff`: comparison with `HasLocalSimplicialLifts`.
- `localLift_finite_mono`: a strict local acyclic fibration locally lifts against every
  monomorphism `K ⟶ L` with `L` finite, from Main's
  `HasLocalSimplicialLifts.hasLocalLifts_of_finite_mono`.
- `StrictLocalAcyclic.id`, `StrictLocalAcyclic.comp`, `StrictLocalAcyclic.of_isPullback` (and the
  `LocallyLift` versions): closure under composition and objectwise base change.

The finiteness of `L` cannot be dropped: see the Cantor-space fixture on Hub #4070 (not
formalized here). This follows the sketch on Hub #4070.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.StrictLocalLifting

open LocalModelStructure

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
variable {E F G H U : Cᵒᵖ ⥤ SSet.{u}} {K L : SSet.{u}}

/-- `f` has the local right lifting property against `i`: Main's `liftToSq i f` is locally
surjective. -/
abbrev LocallyLift (i : K ⟶ L) (f : F ⟶ G) : Prop :=
  Presheaf.IsLocallySurjective J (liftToSq i f)

theorem locallyLift_iff (i : K ⟶ L) (f : F ⟶ G) :
    LocallyLift J i f ↔ ∀ (T : C) (a : K ⟶ F.obj (op T)) (b : L ⟶ G.obj (op T)),
      i ≫ b = a ≫ f.app (op T) → generalStrictLiftSieve f i a b ∈ J T :=
  isLocallySurjective_liftToSq_iff J i f

/-- Local lifting with an explicit covering sieve and explicit equations. -/
theorem locallyLift_iff_exists (i : K ⟶ L) (f : F ⟶ G) :
    LocallyLift J i f ↔ ∀ (T : C) (a : K ⟶ F.obj (op T)) (b : L ⟶ G.obj (op T)),
      a ≫ f.app (op T) = i ≫ b →
        ∃ S ∈ J T, ∀ ⦃V : C⦄ (g : V ⟶ T), S g → ∃ ℓ : L ⟶ F.obj (op V),
          i ≫ ℓ = a ≫ F.map g.op ∧ ℓ ≫ f.app (op V) = b ≫ G.map g.op := by
  rw [locallyLift_iff]
  constructor
  · intro h T a b w
    exact ⟨_, h T a b w.symm, fun V g hg => hg⟩
  · intro h T a b w
    obtain ⟨S, hS, hl⟩ := h T a b w.symm
    exact J.superset_covering (fun V g hg => hl g hg) hS

/-- **Strict local acyclic fibration.** Local lifting against every boundary inclusion. -/
def StrictLocalAcyclic (f : F ⟶ G) : Prop :=
  ∀ n : ℕ, LocallyLift J (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι f

/-- `StrictLocalAcyclic` is Main's `HasLocalSimplicialLifts`. -/
theorem strictLocalAcyclic_iff (f : F ⟶ G) :
    StrictLocalAcyclic J f ↔ HasLocalSimplicialLifts J f := by
  constructor
  · intro h c n u v hsq
    obtain ⟨S, hS, hl⟩ := (locallyLift_iff_exists J _ f).1 (h n) c u v hsq.symm
    refine J.superset_covering ?_ hS
    intro d g hg
    obtain ⟨l, h₁, h₂⟩ := hl g hg
    exact ⟨l, h₁, h₂⟩
  · intro h n
    rw [locallyLift_iff_exists]
    intro c u v hsq
    exact ⟨_, h c n u v hsq.symm, fun d g hg => hg⟩

/-- **Local lifting along finite monomorphisms.** A strict local acyclic fibration has the local
right lifting property against every monomorphism `i : K ⟶ L` with `L` finite. This is Main's
`HasLocalSimplicialLifts.hasLocalLifts_of_finite_mono`. -/
theorem localLift_finite_mono (i : K ⟶ L) [Mono i] [L.Finite] {f : F ⟶ G}
    (hf : StrictLocalAcyclic J f) : LocallyLift J i f := by
  obtain ⟨d, hd⟩ := L.hasDimensionLT_of_finite
  rw [locallyLift_iff]
  intro c u v hsq
  exact ((strictLocalAcyclic_iff J f).1 hf).hasLocalLifts_of_finite_mono J i (dim := d)
    (fun _ _ => inferInstance) c u v hsq

/-! ### Composition and base change -/

variable {J}


theorem LocallyLift.comp {i : K ⟶ L} {f : F ⟶ G} {g : G ⟶ H}
    (hf : LocallyLift J i f) (hg : LocallyLift J i g) : LocallyLift J i (f ≫ g) := by
  rw [locallyLift_iff_exists] at hf hg ⊢
  intro T a b w
  obtain ⟨S, hS, hl⟩ := hg T (a ≫ f.app _) b (by simpa [Category.assoc] using w)
  choose c hc₁ hc₂ using hl
  refine ⟨_, J.bind_covering hS (fun V h hh => (hf V (a ≫ F.map h.op) (c h hh) (by
    rw [hc₁, Category.assoc, f.naturality, Category.assoc])).choose_spec.1), ?_⟩
  rintro W _ ⟨V, k, h, hh, hk, rfl⟩
  obtain ⟨d, hd₁, hd₂⟩ := (hf V (a ≫ F.map h.op) (c h hh) (by
    rw [hc₁, Category.assoc, f.naturality, Category.assoc])).choose_spec.2 k hk
  refine ⟨d, ?_, ?_⟩
  · rw [hd₁, op_comp, F.map_comp, Category.assoc]
  · rw [NatTrans.comp_app, ← Category.assoc, hd₂, Category.assoc, g.naturality,
      ← Category.assoc, hc₂, op_comp, H.map_comp, Category.assoc]

/-- Identities are strict local acyclic fibrations. -/
theorem StrictLocalAcyclic.id : StrictLocalAcyclic J (𝟙 F) := by
  intro n
  rw [locallyLift_iff_exists]
  intro T a b w
  refine ⟨⊤, J.top_mem T, fun V g _ => ⟨b ≫ F.map g.op, ?_, by simp⟩⟩
  rw [← Category.assoc, ← w]
  simp

/-- Strict local acyclic fibrations compose. -/
theorem StrictLocalAcyclic.comp {f : F ⟶ G} {g : G ⟶ H}
    (hf : StrictLocalAcyclic J f) (hg : StrictLocalAcyclic J g) :
    StrictLocalAcyclic J (f ≫ g) :=
  fun n => (hf n).comp (hg n)

/-- Local lifting is stable under objectwise base change. -/
theorem LocallyLift.of_isPullback {i : K ⟶ L} {fE : E ⟶ F} {π : E ⟶ U} {f : F ⟶ G}
    {q : U ⟶ G} (hpb : ∀ T, IsPullback (fE.app T) (π.app T) (f.app T) (q.app T))
    (hf : LocallyLift J i f) : LocallyLift J i π := by
  rw [locallyLift_iff_exists] at hf ⊢
  intro T a b w
  obtain ⟨S, hS, hl⟩ := hf T (a ≫ fE.app _) (b ≫ q.app _) (by
    rw [Category.assoc, (hpb _).w, ← Category.assoc, w, Category.assoc])
  refine ⟨S, hS, fun V g hg => ?_⟩
  obtain ⟨ℓ, h₁, h₂⟩ := hl g hg
  refine ⟨(hpb (op V)).lift ℓ (b ≫ U.map g.op) (by
    simp [h₂]), ?_,
    (hpb (op V)).lift_snd _ _ _⟩
  apply (hpb (op V)).hom_ext
  · rw [Category.assoc, IsPullback.lift_fst, h₁, Category.assoc, Category.assoc, fE.naturality]
  · rw [Category.assoc, IsPullback.lift_snd, Category.assoc, π.naturality, ← Category.assoc,
      ← Category.assoc, w]

/-- Strict local acyclic fibrations are stable under objectwise base change. -/
theorem StrictLocalAcyclic.of_isPullback {fE : E ⟶ F} {π : E ⟶ U} {f : F ⟶ G}
    {q : U ⟶ G} (hpb : ∀ T, IsPullback (fE.app T) (π.app T) (f.app T) (q.app T))
    (hf : StrictLocalAcyclic J f) : StrictLocalAcyclic J π :=
  fun n => (hf n).of_isPullback hpb


end HigherToposTheory.StrictLocalLifting
