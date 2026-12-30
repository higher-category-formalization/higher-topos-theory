module

public import HigherToposTheory.Chapter3.MarkedDiagramHomCellLifting
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

variable {B : SmallSimplicialCategory.{u}}

local notation "C" => MarkedSimplicialPresheafDiagram B
local notation "Qc" => (MorphismProperty.Q (weakEquivalences C))

/-- An isomorphism of projectively fibrant marked diagrams in the localization
is represented by an actual span of projective trivial fibrations. The
specified localized isomorphism is realized by the two actual projections. -/
theorem exists_projectiveTrivialFibration_span_of_localization_iso
    [ModelCategory (MarkedSimplicialPresheafDiagram B)]
    (hP : trivialFibrations C = projectiveTrivialFibrations B)
    {X Y : C} [IsFibrant X] [IsFibrant Y] (e : (Qc).obj X ≅ (Qc).obj Y) :
    ∃ (Z : C) (p : Z ⟶ X) (q : Z ⟶ Y),
      projectiveTrivialFibrations B p ∧ projectiveTrivialFibrations B q ∧
        (Qc).map p ≫ e.hom = (Qc).map q := by
  let R := CofibrantObject.HoCat.resolutionObj X
  let r : R ⟶ X := CofibrantObject.HoCat.pResolutionObj X
  let : IsCofibrant R := inferInstanceAs (IsCofibrant (CofibrantObject.HoCat.resolutionObj X))
  have hr : WeakEquivalence r := inferInstanceAs (WeakEquivalence (CofibrantObject.HoCat.pResolutionObj X))
  let : IsIso ((Qc).map r) := (weakEquivalence_iff_localization_isIso r).1 hr
  obtain ⟨f, hf⟩ := map_surjective_of_isLocalization (X := R) (Y := Y) Qc ((Qc).map r ≫ e.hom)
  let : IsIso ((Qc).map f) := hf.symm ▸ inferInstanceAs (IsIso ((Qc).map r ≫ e.hom))
  let : WeakEquivalence f := (weakEquivalence_iff_localization_isIso f).2 inferInstance
  let h : R ⟶ X ⨯ Y := Limits.prod.lift r f
  let d := factorizationData (trivialCofibrations C) (fibrations C) h
  let p := d.p ≫ Limits.prod.fst
  let q := d.p ≫ Limits.prod.snd
  have hp : d.i ≫ p = r := by rw [← Category.assoc, d.fac]; exact Limits.prod.lift_fst _ _
  have hq : d.i ≫ q = f := by rw [← Category.assoc, d.fac]; exact Limits.prod.lift_snd _ _
  let : Fibration d.p := (fibration_iff _).2 d.hp
  let : WeakEquivalence d.i := (weakEquivalence_iff _).2 d.hi.2
  let : WeakEquivalence p := (weakEquivalence_precomp_iff d.i p).1
    (hp.symm ▸ hr)
  let : WeakEquivalence q := (weakEquivalence_precomp_iff d.i q).1
    (hq.symm ▸ inferInstanceAs (WeakEquivalence f))
  have hp' : trivialFibrations C p := ⟨(fibration_iff _).1 inferInstance, mem_weakEquivalences _⟩
  have hq' : trivialFibrations C q := ⟨(fibration_iff _).1 inferInstance, mem_weakEquivalences _⟩
  refine ⟨d.Z, p, q, hP ▸ hp', hP ▸ hq', ?_⟩
  let : IsIso ((Qc).map d.i) := (weakEquivalence_iff_localization_isIso d.i).1 inferInstance
  apply (cancel_epi ((Qc).map d.i)).1
  rw [← Category.assoc, ← (Qc).map_comp, hp, ← (Qc).map_comp, hq, hf]

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
