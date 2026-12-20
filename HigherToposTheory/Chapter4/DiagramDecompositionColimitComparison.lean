module

public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter4.DiagramDecompositionRightAnodyne
public import HigherToposTheory.Chapter4.DiagramDecompositionTrivialFibration
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

/-!
# Colimits of a diagram and its decomposition

[HTT Corollary 4.2.3.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=271),
printed p. 253 (April 9, 2017). Let `q : K_F → C` extend `p : K → C` and give a colimit
on each stage cone `K_I^▷`, as in Proposition 4.2.3.4. Under the two simplex-lift
hypotheses of Proposition 4.2.3.8, both restrictions
`C_{p/} ← C_{q/} → C_{q|N(I)/}` are trivial Kan fibrations.
The maps preserve the apex in `C` and preserve and reflect colimits in the sense of
Definition 1.2.13.4. In particular the two restricted diagrams admit colimits at the
same vertices of `C`.
-/

public section

open CategoryTheory MorphismProperty Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory.DiagramDecomposition

noncomputable section

variable {K C : SSet.{u}} {I : Type u} [SmallCategory I] (F : I ⥤ Over K)

/-- The restriction `C_{q/} → C_{p/}` along the inclusion `K → K_F`. -/
abbrev prefixUndercategoryRestriction (p : K ⟶ C) (q : decompositionSSet F ⟶ C)
    (hp : prefixInclusion F ≫ q = p) :
    simplicialUndercategory q ⟶ simplicialUndercategory p :=
  simplicialUndercategoryChange q (prefixInclusion F) (𝟙 C) (by rw [Category.comp_id, hp])

/-- The restriction `C_{q/} → C_{q|N(I)/}` along the inclusion `N(I) → K_F`. -/
abbrev nerveUndercategoryRestriction (q : decompositionSSet F ⟶ C) :
    simplicialUndercategory q ⟶ simplicialUndercategory (nerveInclusion F ≫ q) :=
  simplicialUndercategoryChange q (nerveInclusion F) (𝟙 C) (by rw [Category.comp_id])

theorem prefixUndercategoryRestriction_projection (p : K ⟶ C) (q : decompositionSSet F ⟶ C)
    (hp : prefixInclusion F ≫ q = p) :
    prefixUndercategoryRestriction F p q hp ≫ simplicialUndercategoryProjection p =
      simplicialUndercategoryProjection q := by
  rw [prefixUndercategoryRestriction, simplicialUndercategoryChange_projection, Category.comp_id]

theorem nerveUndercategoryRestriction_projection (q : decompositionSSet F ⟶ C) :
    nerveUndercategoryRestriction F q ≫ simplicialUndercategoryProjection (nerveInclusion F ≫ q) =
      simplicialUndercategoryProjection q := by
  rw [nerveUndercategoryRestriction, simplicialUndercategoryChange_projection, Category.comp_id]

/-- The prefix and nerve restrictions of the undercategory of the same extension `q` are
trivial Kan fibrations when the nerve inclusion is right anodyne. The stage colimit condition
is equivalent to the printed one by `isColimitDiagram_iff_isHInitial`. -/
theorem trivialKanFibrations_colimitComparison [C.Quasicategory]
    (p : K ⟶ C) (q : decompositionSSet F ⟶ C) (hp : prefixInclusion F ≫ q = p)
    (hc : ∀ i, IsColimitDiagram (coneMap F i ≫ q)) (hn : IsRightAnodyne (nerveInclusion F)) :
    trivialKanFibrations (prefixUndercategoryRestriction F p q hp) ∧
      trivialKanFibrations (nerveUndercategoryRestriction F q) :=
  ⟨trivialKanFibrations_decompositionRestrict F p q hp hc,
    trivialKanFibrations_simplicialUndercategoryRestrict (nerveInclusion F) hn q⟩

/-- **HTT Corollary 4.2.3.10.** The two restrictions from the undercategory of the
extension `q` are trivial Kan fibrations under the simplex-lift hypotheses of
Proposition 4.2.3.8 and the stage colimit condition of Proposition 4.2.3.4. -/
theorem trivialKanFibrations_colimitComparison_of_simplexLiftConditions [C.Quasicategory]
    (p : K ⟶ C) (q : decompositionSSet F ⟶ C) (hp : prefixInclusion F ≫ q = p)
    (hc : ∀ i, IsColimitDiagram (coneMap F i ≫ q))
    (hnd : ∀ (n : ℕ) (σ : K _⦋n⦌), σ ∈ K.nonDegenerate n →
      IsWeaklyContractible (nerve (SimplexLiftCategory F σ)))
    (hdeg : ∀ (n : ℕ) (σ : K _⦋n⦌), σ ∈ K.degenerate n →
      simplicialGeometricWeakEquivalences (nerveMap (degenerateLift F σ).ι)) :
    trivialKanFibrations (prefixUndercategoryRestriction F p q hp) ∧
      trivialKanFibrations (nerveUndercategoryRestriction F q) :=
  trivialKanFibrations_colimitComparison F p q hp hc (isRightAnodyne_nerveInclusion F hnd hdeg)

private theorem isHInitial_iff_of_trivialKanFibrations {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : trivialKanFibrations f) (c : X _⦋0⦌) :
    SimplicialMap.IsHInitial c ↔ SimplicialMap.IsHInitial (f.app (op ⦋0⦌) c) := by
  have h : (monomorphisms SSet.{u}).rlp f := by rwa [SSet.rlp_monomorphisms]
  exact (SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence
    (.of_rlp_monomorphisms h) c).symm

/-- A cocone of the decomposition diagram is a colimit in the printed sense exactly when
its restriction to either shape is a colimit. -/
theorem isHInitial_colimitComparison_iff [C.Quasicategory]
    (p : K ⟶ C) (q : decompositionSSet F ⟶ C) (hp : prefixInclusion F ≫ q = p)
    (hc : ∀ i, IsColimitDiagram (coneMap F i ≫ q)) (hn : IsRightAnodyne (nerveInclusion F))
    (c : (simplicialUndercategory q) _⦋0⦌) :
    (SimplicialMap.IsHInitial c ↔
      SimplicialMap.IsHInitial ((prefixUndercategoryRestriction F p q hp).app (op ⦋0⦌) c)) ∧
    (SimplicialMap.IsHInitial c ↔
      SimplicialMap.IsHInitial ((nerveUndercategoryRestriction F q).app (op ⦋0⦌) c)) := by
  obtain ⟨hPrefix, hNerve⟩ := trivialKanFibrations_colimitComparison F p q hp hc hn
  exact ⟨isHInitial_iff_of_trivialKanFibrations hPrefix c,
    isHInitial_iff_of_trivialKanFibrations hNerve c⟩

/-- A specified initial vertex in the target lifts to an initial vertex, with the same
image in the common base. -/
private theorem exists_isHInitial_over_iff {X Y B : SSet.{u}} {f : X ⟶ Y}
    {πX : X ⟶ B} {πY : Y ⟶ B} (w : f ≫ πY = πX)
    (hf : trivialKanFibrations f) (x : B _⦋0⦌) :
    (∃ c : X _⦋0⦌, πX.app (op ⦋0⦌) c = x ∧ SimplicialMap.IsHInitial c) ↔
      ∃ d : Y _⦋0⦌, πY.app (op ⦋0⦌) d = x ∧ SimplicialMap.IsHInitial d := by
  have apex (c : X _⦋0⦌) : πY.app (op ⦋0⦌) (f.app (op ⦋0⦌) c) = πX.app (op ⦋0⦌) c :=
    congrArg (fun g : X ⟶ B ↦ g.app (op ⦋0⦌) c) w
  constructor
  · rintro ⟨c, hx, hc⟩
    exact ⟨_, (apex c).trans hx, (isHInitial_iff_of_trivialKanFibrations hf c).1 hc⟩
  · rintro ⟨d, hx, hd⟩
    have h : (monomorphisms SSet.{u}).rlp f := by rwa [SSet.rlp_monomorphisms]
    obtain ⟨s, _, hs, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms h
    let c := s.app (op ⦋0⦌) d
    have hcd : f.app (op ⦋0⦌) c = d := congrArg (fun g : Y ⟶ Y ↦ g.app (op ⦋0⦌) d) hs
    refine ⟨c, ?_, (isHInitial_iff_of_trivialKanFibrations hf c).2 (hcd.symm ▸ hd)⟩
    rw [← apex c, hcd, hx]

/-- Colimit cocones of the prefix and nerve diagrams with apex `x` exist together.
In each direction the given colimit cocone lifts through the common undercategory
and restricts to the other shape, keeping its apex. -/
theorem exists_colimit_at_iff [C.Quasicategory]
    (p : K ⟶ C) (q : decompositionSSet F ⟶ C) (hp : prefixInclusion F ≫ q = p)
    (hc : ∀ i, IsColimitDiagram (coneMap F i ≫ q)) (hn : IsRightAnodyne (nerveInclusion F))
    (x : C _⦋0⦌) :
    (∃ c : (simplicialUndercategory p) _⦋0⦌,
      (simplicialUndercategoryProjection p).app (op ⦋0⦌) c = x ∧ SimplicialMap.IsHInitial c) ↔
    ∃ c : (simplicialUndercategory (nerveInclusion F ≫ q)) _⦋0⦌,
      (simplicialUndercategoryProjection (nerveInclusion F ≫ q)).app (op ⦋0⦌) c = x ∧
        SimplicialMap.IsHInitial c := by
  obtain ⟨hPrefix, hNerve⟩ := trivialKanFibrations_colimitComparison F p q hp hc hn
  exact (exists_isHInitial_over_iff (prefixUndercategoryRestriction_projection F p q hp)
    hPrefix x).symm.trans
    (exists_isHInitial_over_iff (nerveUndercategoryRestriction_projection F q) hNerve x)

/-- **HTT Corollary 4.2.3.10**, colimits at a specified apex, with the simplex-lift
hypotheses of Proposition 4.2.3.8. The two diagrams admit colimit cocones at the same
vertex, in the sense of Definition 1.2.13.4. -/
theorem exists_colimit_at_iff_of_simplexLiftConditions [C.Quasicategory]
    (p : K ⟶ C) (q : decompositionSSet F ⟶ C) (hp : prefixInclusion F ≫ q = p)
    (hc : ∀ i, IsColimitDiagram (coneMap F i ≫ q))
    (hnd : ∀ (n : ℕ) (σ : K _⦋n⦌), σ ∈ K.nonDegenerate n →
      IsWeaklyContractible (nerve (SimplexLiftCategory F σ)))
    (hdeg : ∀ (n : ℕ) (σ : K _⦋n⦌), σ ∈ K.degenerate n →
      simplicialGeometricWeakEquivalences (nerveMap (degenerateLift F σ).ι))
    (x : C _⦋0⦌) :
    (∃ c : (simplicialUndercategory p) _⦋0⦌,
      (simplicialUndercategoryProjection p).app (op ⦋0⦌) c = x ∧ SimplicialMap.IsHInitial c) ↔
    ∃ c : (simplicialUndercategory (nerveInclusion F ≫ q)) _⦋0⦌,
      (simplicialUndercategoryProjection (nerveInclusion F ≫ q)).app (op ⦋0⦌) c = x ∧
        SimplicialMap.IsHInitial c :=
  exists_colimit_at_iff F p q hp hc (isRightAnodyne_nerveInclusion F hnd hdeg) x

end

end HigherToposTheory.DiagramDecomposition
