module

public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma

section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [ModelCategory C] [ModelCategory D]

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

variable {L : C ⥤ D} {R : D ⥤ C} {a : L ⊣ R} (h : IsQuillenAdjunction a)

/-- The specified right Quillen functor carries each actual fibrant
object to a fibrant object. -/
private theorem IsQuillenAdjunction.isFibrant_rightObj {a₀ : L ⊣ R} (hq : IsQuillenAdjunction a₀) (X : D) [IsFibrant X] :
    IsFibrant (R.obj X) := by
  let f := terminal.from X
  let : R.IsRightAdjoint := a₀.isRightAdjoint
  let J := (terminalIsTerminal (C := D)).isTerminalObj R
  have hf : fibrations D f := mem_fibrations f
  have hr : fibrations C (R.map f) := by
    rw [← trivialCofibrations_rlp]
    intro A B i hi
    apply (a₀.hasLiftingProperty_iff i f).1
    rw [← trivialCofibrations_rlp] at hf
    exact hf _ (hq.map_trivialCofibration i hi)
  exact (isFibrant_iff_of_isTerminal (R.map f) J).2 ((fibration_iff _).2 hr)

/-- Apply the total right derived functor to a localized map between
fibrant objects, with the original fibrant images as its endpoints. -/
private def fibrantLocalizedMap {F G : D} [IsFibrant F] [IsFibrant G]
    (e : Q[D].obj F ⟶ Q[D].obj G) : Q[C].obj (R.obj F) ⟶ Q[C].obj (R.obj G) :=
  h.rightComparison.app F ≫ h.rightDerived.map e ≫ inv (h.rightComparison.app G)

private theorem fibrantLocalizedMap_comp {F G H : D} [IsFibrant F] [IsFibrant G] [IsFibrant H]
    (e : Q[D].obj F ⟶ Q[D].obj G) (f : Q[D].obj G ⟶ Q[D].obj H) :
    fibrantLocalizedMap h (e ≫ f) = fibrantLocalizedMap h e ≫ fibrantLocalizedMap h f := by
  unfold fibrantLocalizedMap
  simp only [Functor.map_comp, Category.assoc, IsIso.inv_hom_id_assoc]

private theorem fibrantLocalizedMap_map {F G : D} [IsFibrant F] [IsFibrant G] (f : F ⟶ G) :
    fibrantLocalizedMap h (Q[D].map f) = Q[C].map (R.map f) := by
  have w := h.rightComparison.naturality f
  change Q[C].map (R.map f) ≫ h.rightComparison.app G =
    h.rightComparison.app F ≫ h.rightDerived.map (Q[D].map f) at w
  unfold fibrantLocalizedMap
  rw [← Category.assoc, ← w, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- The original right Quillen functor sends a weak span representing a
localized map to the span representing the derived localized map. -/
private theorem fibrantLocalizedMap_span {F G H : D} [IsFibrant F] [IsFibrant G] [IsFibrant H]
    (p : H ⟶ F) (q : H ⟶ G) (e : Q[D].obj F ⟶ Q[D].obj G)
    (w : Q[D].map p ≫ e = Q[D].map q) :
    Q[C].map (R.map p) ≫ fibrantLocalizedMap h e = Q[C].map (R.map q) := by
  rw [← fibrantLocalizedMap_map h p, ← fibrantLocalizedMap_comp, w, fibrantLocalizedMap_map]

private def fibrantLocalizedIso {F G : D} [IsFibrant F] [IsFibrant G]
    (e : Q[D].obj F ≅ Q[D].obj G) : Q[C].obj (R.obj F) ≅ Q[C].obj (R.obj G) :=
  asIso (h.rightComparison.app F) ≪≫ h.rightDerived.mapIso e ≪≫ (asIso (h.rightComparison.app G)).symm

private theorem fibrantLocalizedIso_hom {F G : D} [IsFibrant F] [IsFibrant G]
    (e : Q[D].obj F ≅ Q[D].obj G) :
    (fibrantLocalizedIso h e).hom = fibrantLocalizedMap h e.hom := rfl

/-- Any localized isomorphism between fibrant objects is represented
by actual trivial fibrations from a common fibrant object. -/
private theorem exists_fibrantTrivialFibrationSpan
    {F G : D} [IsFibrant F] [IsFibrant G] (e : Q[D].obj F ≅ Q[D].obj G) :
    ∃ (H : D) (p : H ⟶ F) (q : H ⟶ G),
     IsFibrant H ∧ trivialFibrations D p ∧ trivialFibrations D q ∧
     Q[D].map p ≫ e.hom = Q[D].map q := by
  let X := CofibrantObject.HoCat.resolutionObj F
  let r := CofibrantObject.HoCat.pResolutionObj F
  have hr : WeakEquivalence r := inferInstanceAs (WeakEquivalence (CofibrantObject.HoCat.pResolutionObj F))
  let : IsCofibrant X := inferInstanceAs (IsCofibrant (CofibrantObject.HoCat.resolutionObj F))
  let : IsIso (Q[D].map r) := (weakEquivalence_iff_localization_isIso _).1 hr
  obtain ⟨f, hf⟩ := map_surjective_of_isLocalization (X := X) (Y := G) Q[D] (Q[D].map r ≫ e.hom)
  let : IsIso (Q[D].map f) := hf.symm ▸ inferInstanceAs (IsIso (Q[D].map r ≫ e.hom))
  let : WeakEquivalence f := (weakEquivalence_iff_localization_isIso _).2 inferInstance
  let s : X ⟶ F ⨯ G := Limits.prod.lift r f
  let d := factorizationData (trivialCofibrations D) (fibrations D) s
  let p := d.p ≫ Limits.prod.fst
  let q := d.p ≫ Limits.prod.snd
  have hp : d.i ≫ p = r := by rw [← Category.assoc, d.fac]; exact Limits.prod.lift_fst _ _
  have hq : d.i ≫ q = f := by rw [← Category.assoc, d.fac]; exact Limits.prod.lift_snd _ _
  let : Fibration d.p := (fibration_iff _).2 d.hp
  let : WeakEquivalence d.i := (weakEquivalence_iff _).2 d.hi.2
  let : Fibration p := inferInstanceAs (Fibration (d.p ≫ Limits.prod.fst))
  let : Fibration q := inferInstanceAs (Fibration (d.p ≫ Limits.prod.snd))
  have hp' : WeakEquivalence p := (weakEquivalence_precomp_iff d.i p).1 (hp.symm ▸ hr)
  have hq' : WeakEquivalence q := (weakEquivalence_precomp_iff d.i q).1 (hq.symm ▸ inferInstanceAs (WeakEquivalence f))
  refine ⟨d.Z, p, q, isFibrant_of_fibration p, ⟨mem_fibrations _, (weakEquivalence_iff _).1 hp'⟩,
    ⟨mem_fibrations _, (weakEquivalence_iff _).1 hq'⟩, ?_⟩
  let : IsIso (Q[D].map d.i) := (weakEquivalence_iff_localization_isIso _).1 inferInstance
  apply (cancel_epi (Q[D].map d.i)).1
  rw [← Category.assoc, ← Q[D].map_comp, ← Q[D].map_comp, hp, hq, hf]

end
end HigherToposTheory
