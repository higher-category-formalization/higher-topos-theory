module

public import HigherToposTheory.Chapter1.KanModelStructure

/-!
# Weak-equivalence descent along surjective Kan fibrations

In the geometric Kan model structure, pullback along a degreewise-surjective
Kan fibration preserves and reflects weak equivalences. For reflection, factor
the base map as a trivial cofibration followed by a fibration. Right properness
handles the first factor. For the second, lift the bottom simplex of each
boundary lifting problem to the surjective base.
-/

public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MorphismProperty Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.KanModelStructure

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

private theorem trivialFibration_of_pullback_of_surjective {W A E B : SSet.{u}}
    {a : W ⟶ A} {g : W ⟶ E} {f : A ⟶ B} {p : E ⟶ B}
    (sq : IsPullback a g f p) (hp : ∀ n, Function.Surjective (p.app (op ⦋n⦌)))
    (hg : trivialFibrations SSet.{u} g) : trivialFibrations SSet.{u} f := by
  rw [← cofibrations_rlp, SSet.modelCategoryQuillen.cofibrations_eq, SSet.rlp_monomorphisms]
  rw [← cofibrations_rlp, SSet.modelCategoryQuillen.cofibrations_eq, SSet.rlp_monomorphisms] at hg
  rintro _ _ _ ⟨n⟩
  constructor
  intro x y s
  obtain ⟨z, hz⟩ := hp n (yonedaEquiv y)
  let y' : Δ[n] ⟶ E := yonedaEquiv.symm z
  have hy : y' ≫ p = y := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hz
  let x' := sq.lift x ((boundary n).ι ≫ y') (by rw [Category.assoc, hy, s.w])
  have s' : CommSq x' (boundary n).ι g y' :=
    ⟨sq.lift_snd _ _ _⟩
  let : HasLiftingProperty (boundary n).ι g := hg _ ⟨n⟩
  exact CommSq.HasLift.mk' ⟨s'.lift ≫ a,
    by rw [← Category.assoc, s'.fac_left, sq.lift_fst],
    by rw [Category.assoc, sq.w, ← Category.assoc, s'.fac_right, hy]⟩

/-- Base change along a degreewise-surjective Kan fibration detects geometric
weak equivalences. The statement uses any given pullback square. -/
theorem geometricWeakEquivalence_iff_of_surjective_fibration_pullback {W A E B : SSet.{u}}
    {a : W ⟶ A} {g : W ⟶ E} {f : A ⟶ B} {p : E ⟶ B}
    (sq : IsPullback a g f p) [Fibration p]
    (hp : ∀ n, Function.Surjective (p.app (op ⦋n⦌))) :
    simplicialGeometricWeakEquivalences g ↔ simplicialGeometricWeakEquivalences f := by
  change (weakEquivalences SSet.{u}) g ↔ (weakEquivalences SSet.{u}) f
  simp only [← weakEquivalence_iff]
  have baseChange := (isRightProper_iff SSet.{u}).1 rightProper
  refine ⟨fun hg ↦ ?_, fun hf ↦ baseChange sq inferInstance hf⟩
  let d := factorizationData (trivialCofibrations SSet.{u}) (fibrations SSet.{u}) f
  let t := IsPullback.of_hasPullback d.p p
  have houter : IsPullback a g (d.i ≫ d.p) p := d.fac.symm ▸ sq
  let liftSq := houter.flip.of_right' t.flip
  have hp' : Fibration (pullback.fst d.p p) :=
    (fibration_iff _).2
      ((fibrations SSet.{u}).of_isPullback t.flip ((fibration_iff p).1 inferInstance))
  have hi' := baseChange liftSq.flip hp' ((mem_trivialCofibrations_iff _).1 d.hi).2
  have he : WeakEquivalence (pullback.snd d.p p) := by
    let := hi'
    let := hg
    have hfac : g ≫ p = (a ≫ d.i) ≫ d.p := by
      simpa only [Category.assoc] using houter.flip.w
    exact weakEquivalence_of_precomp_of_fac (t.flip.lift_fst g (a ≫ d.i) hfac)
  have htp : trivialFibrations SSet.{u} (pullback.snd d.p p) :=
    (mem_trivialFibrations_iff _).2
      ⟨(fibration_iff _).2 ((fibrations SSet.{u}).of_isPullback t d.hp), he⟩
  let := ((mem_trivialCofibrations_iff _).1 d.hi).2
  let := ((mem_trivialFibrations_iff _).1
    (trivialFibration_of_pullback_of_surjective t hp htp)).2
  rw [← d.fac]
  infer_instance

end HigherToposTheory.KanModelStructure
