module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerFrameCriterion
public import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerResolutions
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# A presheaf Quillen adjunction on a prescribed small diagram

For the presentation invoked on p. 903 of HTT, realize using a projective
resolution of the given diagram pulled back along `C × Δ ⥤ C`. This gives
a Quillen adjunction without any enrichment hypothesis on the target.
Every map from a cofibrant member of the diagram lifts through the derived
counit. At every generator, the singular map of any right factor of the
counit has a simplicial section. The remaining density conditions are
reflection of trivial fibrations over fibrant targets and lifting against
positive-dimensional boundaries after factoring the derived counit.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra Opposite MorphismProperty
open scoped Simplicial

universe u v

namespace HigherToposTheory.WeakExponentialLimit.Dugger

open ReedyCategory

noncomputable section

attribute [local instance] kanQuillenModelCategory projectiveKanQuillenModelCategory

variable {C : Type u} [SmallCategory C] {M : Type v} [Category.{u} M]

section

variable [HasColimits.{u} M] (F : C × SimplexCategory ⥤ M)

open CategoryTheory.Prod in
/-- Apply the boundary and degree-zero criterion to a single augmentation
natural in both variables. Objectwise weak equivalences suffice. -/
theorem isQuillenAdjunction_of_resolution [ModelCategory M] {Y : C ⥤ M}
    (p : F ⟶ CategoryTheory.Prod.fst _ _ ⋙ Y)
    (hp : ∀ j, WeakEquivalence (p.app j))
    (hi : ∀ c (n : ℕ), cofibrations M (relativeLatchingMap
      (initial.to (Prod.sectR c SimplexCategory ⋙ F)) simplexReedyCategory ⦋n⦌)) :
    IsQuillenAdjunction (adjunction F) := by
  let a (c : C) : Prod.sectR c SimplexCategory ⋙ F ⟶ (Functor.const _).obj (Y.obj c) :=
    { app := fun n ↦ p.app (c, n)
      naturality := by
        intro n m f
        have h := p.naturality (𝟙 c ×ₘ f)
        change F.map (𝟙 c ×ₘ f) ≫ p.app (c, m) = p.app (c, n) ≫ Y.map (𝟙 c) at h
        erw [Y.map_id] at h
        exact h }
  exact (isQuillenAdjunction_iff_frames F).2
    (frameTests_of_resolutions F (Y := Y.obj) a (fun c n ↦ hp (c, ⦋n⦌)) hi)

private theorem projective_section {P S : Cᵒᵖ ⥤ SSet.{u}} (p : P ⟶ S)
    (hp : trivialFibrations _ p) (c : C) :
    ∃ s : S.obj (op c) ⟶ P.obj (op c), s ≫ p.app (op c) = 𝟙 _ := by
  rw [← projectiveBoundary_rlp, projectiveGenerators_rlp, boundary_rlp] at hp
  have hi : cofibrations SSet.{u} (initial.to (S.obj (op c))) := by
    change Mono (initial.to (S.obj (op c)))
    infer_instance
  have : HasLiftingProperty (initial.to (S.obj (op c))) (p.app (op c)) :=
    hasLiftingProperty_of_wfs _ _ hi (hp (op c))
  let sq : CommSq (initial.to _) (initial.to (S.obj (op c))) (p.app (op c)) (𝟙 _) :=
    ⟨initial.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_right⟩

/-- Any right factor of the derived counit has a section after applying the
singular functor at `c`. The section is simplicial, not just degreewise;
no naturality of these sections in `c` is asserted. -/
theorem singular_section_of_derivedCounit {X Z : M} {P : Cᵒᵖ ⥤ SSet.{u}}
    (p : P ⟶ (singular F).obj X) (hp : trivialFibrations _ p)
    (i : (realization F).obj P ⟶ Z) (r : Z ⟶ X) (fac : i ≫ r = derivedCounit F p) (c : C) :
    ∃ s : ((singular F).obj X).obj (op c) ⟶ ((singular F).obj Z).obj (op c),
      s ≫ ((singular F).map r).app (op c) = 𝟙 _ := by
  obtain ⟨s, hs⟩ := projective_section p hp c
  have h := (adjunction F).homEquiv_naturality_right i r
  rw [fac, derivedCounit, Equiv.apply_symm_apply] at h
  refine ⟨s ≫ ((adjunction F).homEquiv P Z i).app (op c), ?_⟩
  rw [Category.assoc, ← NatTrans.comp_app, ← h, hs]

/-- The dimension-zero lifting problem is automatic. Only positive
boundaries remain to test whether the singular map is a trivial fibration. -/
theorem singular_trivial_iff_positive {X Z : M} {P : Cᵒᵖ ⥤ SSet.{u}}
    (p : P ⟶ (singular F).obj X) (hp : trivialFibrations _ p)
    (i : (realization F).obj P ⟶ Z) (r : Z ⟶ X) (fac : i ≫ r = derivedCounit F p) :
    trivialFibrations _ ((singular F).map r) ↔ ∀ (c : C) (n : ℕ),
      HasLiftingProperty (SSet.boundary (n + 1)).ι (((singular F).map r).app (op c)) := by
  rw [← projectiveBoundary_rlp, projectiveGenerators_rlp]
  constructor
  · exact fun h c n ↦ h (op c) _ ⟨n + 1⟩
  · rintro h c _ _ _ ⟨n⟩
    cases n with
    | succ n => exact h c.unop n
    | zero =>
      obtain ⟨s, hs⟩ := singular_section_of_derivedCounit F p hp i r fac c.unop
      rw [SSet.boundary_zero]
      refine ⟨fun {a b} _ ↦ ⟨⟨⟨b ≫ s, SSet.Subcomplex.isInitialBot.hom_ext _ _, ?_⟩⟩⟩⟩
      rw [Category.assoc, hs, Category.comp_id]

/-- Suppose the frames detect trivial fibrations over fibrant objects.
Factor the derived counit as a weak equivalence followed by a fibration.
The exact remaining density test is positive-dimensional boundary lifting
on the singular simplicial sets of that fibration. -/
theorem derivedCounit_iff_positive [ModelCategory M] (q : IsQuillenAdjunction (adjunction F))
    (detect : ∀ ⦃A B : M⦄ [IsFibrant B] (f : A ⟶ B) [Fibration f],
      trivialFibrations _ ((singular F).map f) → WeakEquivalence f)
    {X Z : M} [IsFibrant X] {P : Cᵒᵖ ⥤ SSet.{u}}
    (p : P ⟶ (singular F).obj X) (hp : trivialFibrations _ p)
    (i : (realization F).obj P ⟶ Z) [WeakEquivalence i]
    (r : Z ⟶ X) [Fibration r] (fac : i ≫ r = derivedCounit F p) :
    WeakEquivalence (derivedCounit F p) ↔ ∀ (c : C) (n : ℕ),
      HasLiftingProperty (SSet.boundary (n + 1)).ι (((singular F).map r).app (op c)) := by
  rw [← singular_trivial_iff_positive F p hp i r fac, ← fac, weakEquivalence_precomp_iff]
  refine ⟨fun hr ↦ ?_, detect r⟩
  rw [← cofibrations_rlp]
  intro A B j hj
  exact ((adjunction F).hasLiftingProperty_iff j r).1 (hasLiftingProperty_of_wfs _ _
    (q.map_cofibration j hj) ((mem_trivialFibrations_iff r).2 ⟨inferInstance, hr⟩))

/-- Detection on fibrations with fibrant target is necessary for density:
compose a resolution of the source's singular presheaf with the singular
map to get a resolution for the target as well. -/
theorem detect_of_homotopyDense [ModelCategory M] (q : IsQuillenAdjunction (adjunction F))
    (hd : HomotopyDense F) {A B : M} [IsFibrant B] (f : A ⟶ B) [Fibration f]
    (hf : trivialFibrations _ ((singular F).map f)) : WeakEquivalence f := by
  let := isFibrant_of_fibration f
  let d := factorizationData (cofibrations _) (trivialFibrations _)
    (initial.to ((singular F).obj A))
  let : IsCofibrant d.Z := (isCofibrant_iff_of_isInitial d.i initialIsInitial).2
    ((cofibration_iff _).2 d.hi)
  let := derivedCounit_of_homotopyDense F q hd d.p d.hp
  have h := derivedCounit_of_homotopyDense F q hd (d.p ≫ (singular F).map f)
    ((trivialFibrations _).comp_mem _ _ d.hp hf)
  rw [derivedCounit, Adjunction.homEquiv_naturality_right_symm] at h
  exact (weakEquivalence_precomp_iff (derivedCounit F d.p) f).1 h

/-- The two remaining conditions are separately necessary and jointly
sufficient. The resolutions and fibration factors in the second test
exist in every model category, with no extra smallness hypothesis. -/
theorem homotopyDense_iff_positive [ModelCategory M] (q : IsQuillenAdjunction (adjunction F)) :
    HomotopyDense F ↔
      (∀ ⦃A B : M⦄ [IsFibrant B] (f : A ⟶ B) [Fibration f],
        trivialFibrations _ ((singular F).map f) → WeakEquivalence f) ∧
      ∀ (X : M) [IsFibrant X],
        let p := factorizationData (cofibrations _) (trivialFibrations _)
          (initial.to ((singular F).obj X))
        let d := factorizationData (trivialCofibrations _) (fibrations _)
          (derivedCounit F p.p)
        ∀ (c : C) (n : ℕ), HasLiftingProperty (SSet.boundary (n + 1)).ι
          (((singular F).map d.p).app (op c)) := by
  let p (X : M) := factorizationData (cofibrations _) (trivialFibrations _)
    (initial.to ((singular F).obj X))
  have h := homotopyDense_iff_derivedCounit F q (fun X ↦ (p X).Z) (fun X ↦ (p X).p)
    (fun X ↦ (isCofibrant_iff_of_isInitial (p X).i initialIsInitial).2
      ((cofibration_iff _).2 (p X).hi)) (fun X ↦ (p X).hp)
  refine Iff.trans (and_iff_right_of_imp ?_).symm (and_congr_right ?_)
  · exact fun hd _ _ _ f _ ↦ detect_of_homotopyDense F q hd f
  · intro det
    rw [h]
    refine forall_congr' fun X ↦ forall_congr' fun _ ↦ ?_
    let d := factorizationData (trivialCofibrations _) (fibrations _)
      (derivedCounit F (p X).p)
    let : WeakEquivalence d.i := (weakEquivalence_iff _).2 d.hi.2
    let : Fibration d.p := (fibration_iff _).2 d.hp
    exact derivedCounit_iff_positive F q det (p X).p (p X).hp d.i d.p d.fac

/-- A map from *any* frame term is realized by an actual summand of the
cofibrant resolution. This uses a section at `c`, not a presheaf section. -/
theorem derivedCounit_lift_frame {X : M} {P : Cᵒᵖ ⥤ SSet.{u}} (p : P ⟶ (singular F).obj X)
    (hp : trivialFibrations _ p) (c : C) (n : SimplexCategory)
    (f : F.obj (c, n) ⟶ X) :
    ∃ x : (P.obj (op c)).obj (op n),
      (realizationCocone F P).ι.app (simplex (P := P) x) ≫ derivedCounit F p = f := by
  let S := (singular F).obj X
  obtain ⟨s, hs⟩ := projective_section p hp c
  let y : (S.obj (op c)).obj (op n) := ULift.up f
  let x := s.app (op n) y
  refine ⟨x, ?_⟩
  let t := ((adjunction F).homEquiv P X).symm p
  have h := homEquiv_apply F t (P := P) (c := c) (n := n) x
  unfold t at h
  rw [Equiv.apply_symm_apply] at h
  have hx : (p.app (op c)).app (op n) x = y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hs (op n)) y
  exact h.symm.trans (congrArg ULift.down hx)

/-- For cofibrant generators the augmentation splits objectwise, so one
gets strict lifts from the prescribed objects, not just from the frames. -/
theorem derivedCounit_lift_generator [ModelCategory M] {Y : C ⥤ M}
    (p : F ⟶ CategoryTheory.Prod.fst _ _ ⋙ Y) (c : C) [IsCofibrant (Y.obj c)]
    (hp : trivialFibrations M (p.app (c, ⦋0⦌))) {X : M} {P : Cᵒᵖ ⥤ SSet.{u}}
    (π : P ⟶ (singular F).obj X) (hπ : trivialFibrations _ π) (f : Y.obj c ⟶ X) :
    ∃ g : Y.obj c ⟶ (realization F).obj P, g ≫ derivedCounit F π = f := by
  let a : F.obj (c, ⦋0⦌) ⟶ Y.obj c := p.app (c, ⦋0⦌)
  have : HasLiftingProperty (initial.to (Y.obj c)) a :=
    hasLiftingProperty_of_wfs (initial.to (Y.obj c)) a
      ((cofibration_iff _).1 ((isCofibrant_iff (Y.obj c)).1 inferInstance)) hp
  let sq : CommSq (initial.to _) (initial.to (Y.obj c)) a (𝟙 _) := ⟨initial.hom_ext _ _⟩
  obtain ⟨x, hx⟩ := derivedCounit_lift_frame F π hπ c ⦋0⦌ (a ≫ f)
  refine ⟨sq.lift ≫ (realizationCocone F P).ι.app
    (simplex (P := P) (c := c) (n := ⦋0⦌) x), ?_⟩
  erw [Category.assoc, hx, ← Category.assoc, sq.fac_right, Category.id_comp]

end

/-- Resolve any prescribed small diagram. The hypotheses on `M` are local
presentability and a small family generating its cofibrations. -/
theorem exists_quillenResolution [ModelCategory M] [IsLocallyPresentable.{u} M]
    {I : MorphismProperty M} [IsSmall.{u} I] (hI : I.rlp = trivialFibrations M) (Y : C ⥤ M) :
    ∃ (F : C × SimplexCategory ⥤ M) (p : F ⟶ CategoryTheory.Prod.fst _ _ ⋙ Y),
      (∀ j, trivialFibrations M (p.app j)) ∧ IsQuillenAdjunction (adjunction F) := by
  obtain ⟨F, p, hp, hi⟩ := exists_resolutions hI Y
  exact ⟨F, p, hp, isQuillenAdjunction_of_resolution F p
    (fun j ↦ (weakEquivalence_iff _).2 (hp j).2) hi⟩

end

end HigherToposTheory.WeakExponentialLimit.Dugger
