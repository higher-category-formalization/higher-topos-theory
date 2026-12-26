module

public import HigherToposTheory.Chapter1.CoherentDiagramComparison
public import HigherToposTheory.Chapter1.ReedyModelStructure
public import HigherToposTheory.Chapter4.OriginalOrdinaryStrictification
import HigherToposTheory.Chapter1.IdempotentFibrantReplacement
import HigherToposTheory.Chapter4.OrdinaryReedyFibrantReplacement

/-!
# Original strictification for ordinary Reedy diagrams and the walking idempotent

For these instances of [HTT Remark 1.2.6.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=56),
the ordinary replacement applies to the actual cofibrant strictification, yielding
a representative in the original bifibrant nerve.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra
open HigherToposTheory.CoherentDiagramComparison
open HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.OrdinaryCofibrantStrictification
open LeanFormalizations.Quasicategories (WalkingIdempotentEnd)

namespace HigherToposTheory.OriginalOrdinaryStrictification

universe u v w

variable {A : Type v} [Category.{w} A] [ModelCategory A]
  [EnrichedOrdinaryCategory SSet.{u} A]

/-- A diagram on a small Reedy category with trivial distinguished endomorphisms
has a strict pointwise bifibrant representative in the original model category. -/
theorem exists_strict_of_reedy {I : Type u} [SmallCategory I] {R : ReedyCategory I}
    [HasLimitsOfSize.{u,u} A] [HasColimitsOfSize.{u,u} A]
    (hR : R.HasTrivialEndomorphisms) (hA : IsSimplicialModelCategory.{u} A)
    (p : (SSet.uliftFunctor.{v,u}).obj (nerve I) ⟶ modelBifibrantNerve.{u,v,w} A) :
    ∃ (G : I ⥤ A) (hG : ∀ j, IsCofibrant (G.obj j) ∧ IsFibrant (G.obj j)),
      AreHomotopic p (bifibrantDiagramNerve (pointwiseBifibrantDiagram G hG)) := by
  apply exists_strict_of_compatibleReplacement hA p
  obtain ⟨G, i, hf, hi⟩ := ReedyCategory.exists_pointwiseFibrantReplacement hR
    (cofibrantStrictification hA p).strict
  exact ⟨G, i, hf, fun j ↦ (mem_trivialCofibrations_iff _).2 (hi j)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem compatibleWalkingIdem
    {F : EnrichedFunctorCategory SSet.{u} (coherentRealization.obj (nerve WalkingIdem.{u})) A}
    (r : Result F) : HasCompatibleReplacement r := by
  let G₀ := r.strict
  let j : WalkingIdem.{u} := PUnit.unit
  let e : j ⟶ j := ULift.up WalkingIdempotentEnd.idempotent
  have he : e ≫ e = e := rfl
  obtain ⟨Y, i, t, hi, hf, _, ht, hc⟩ := exists_idempotent_fibrantReplacement (G₀.map e) (by
    rw [← G₀.map_comp e e, he])
  let replacementMap (f : WalkingIdempotentEnd) : Y ⟶ Y :=
    match f with
    | .identity => 𝟙 Y
    | .idempotent => t
  let G : WalkingIdem.{u} ⥤ A :=
    { obj := fun _ ↦ Y
      map := fun f ↦ replacementMap f.down
      map_id := fun _ ↦ rfl
      map_comp := by
        rintro _ _ _ ⟨f⟩ ⟨g⟩
        cases f <;> cases g
        · exact (Category.id_comp _).symm
        · exact (Category.id_comp _).symm
        · exact (Category.comp_id _).symm
        · exact ht.symm }
  let η : G₀ ⟶ G :=
    { app := fun x ↦ eqToHom (congrArg G₀.obj (Subsingleton.elim x j)) ≫ i
      naturality := by
        rintro ⟨⟩ ⟨⟩ ⟨f⟩
        simp only [eqToHom_refl, Category.id_comp]
        cases f
        · change G₀.map (𝟙 j) ≫ i = i ≫ 𝟙 Y
          rw [G₀.map_id, Category.id_comp, Category.comp_id]
        · exact hc }
  refine ⟨G, η, fun _ ↦ hf, fun x ↦ ?_⟩
  cases x
  simpa only [η, eqToHom_refl, Category.id_comp] using hi

/-- A diagram on the walking idempotent has a strict pointwise bifibrant
representative in the original model category. -/
theorem exists_strict_of_walkingIdem [HasColimitsOfSize.{u,u} A]
    (hA : IsSimplicialModelCategory.{u} A)
    (p : (SSet.uliftFunctor.{v,u}).obj (nerve WalkingIdem.{u}) ⟶ modelBifibrantNerve.{u,v,w} A) :
    ∃ (G : WalkingIdem.{u} ⥤ A) (hG : ∀ j, IsCofibrant (G.obj j) ∧ IsFibrant (G.obj j)),
      AreHomotopic p (bifibrantDiagramNerve (pointwiseBifibrantDiagram G hG)) :=
  exists_strict_of_compatibleReplacement hA p (compatibleWalkingIdem (cofibrantStrictification hA p))

end HigherToposTheory.OriginalOrdinaryStrictification
