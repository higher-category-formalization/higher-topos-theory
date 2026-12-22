module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerDetection
import all HigherToposTheory.Chapter1.RealizedLiftingTests

/-!
# Detecting weak equivalences of fibrations by edges

Resolve a diagram containing the endpoints of the small detecting cofibrations.
The degree-zero lifting supplied by the derived counit gives an extension
which may disagree on the domain. A single edge over a constant simplex
rectifies this discrepancy. Only the relative extension of these edges
remains to be proved for a suitable diagram in HTT A.3.6.15 (p. 903).
-/

public section

open CategoryTheory Limits HomotopicalAlgebra Opposite MorphismProperty SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory.WeakExponentialLimit.Dugger

noncomputable section

/-- The dimension-one boundary test with the two prescribed vertices. -/
theorem fill_edge {K L : SSet.{u}} (p : K ⟶ L)
    (hp : HasLiftingProperty (boundary 1).ι p)
    (x y : K _⦋0⦌) (z : L _⦋1⦌) (hx : p.app _ x = L.δ 1 z) (hy : p.app _ y = L.δ 0 z) :
    ∃ t : K _⦋1⦌, K.δ 1 t = x ∧ K.δ 0 t = y ∧ p.app _ t = z := by
  let b := boundary_isPushout.{u}
  let k := b.desc (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm y) (initial.hom_ext _ _)
  let s : CommSq k (boundary 1).ι p (SSet.yonedaEquiv.symm z) := by
    constructor
    apply b.hom_ext
    · rw [← Category.assoc, ← Category.assoc, boundary.ι_ι, b.inl_desc,
        SSet.yonedaEquiv_symm_comp, hx, stdSimplex.δ_comp_yonedaEquiv_symm]
    · rw [← Category.assoc, ← Category.assoc, boundary.ι_ι, b.inr_desc,
        SSet.yonedaEquiv_symm_comp, hy, stdSimplex.δ_comp_yonedaEquiv_symm]
  refine ⟨SSet.yonedaEquiv s.lift, ?_, ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← boundary.ι_ι, Category.assoc, s.fac_left,
      b.inl_desc, Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← boundary.ι_ι, Category.assoc, s.fac_left,
      b.inr_desc, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, s.fac_right, Equiv.apply_symm_apply]

variable {M : Type v} [Category.{u} M] [ModelCategory M]

/-- Strictify an extension up to a vertical homotopy. The two endpoint
maps of the cylinder are only required to be sections of a weak equivalence. -/
private theorem rectify {A B X Y H : M} (j : A ⟶ B) (hj : cofibrations M j)
    [IsCofibrant A] (f : X ⟶ Y) [Fibration f] (a : A ⟶ X) (b : B ⟶ Y)
    (l : B ⟶ X) (hl : l ≫ f = b) (r : H ⟶ A) (hr : weakEquivalences M r)
    (i k : A ⟶ H) (hi : i ≫ r = 𝟙 A) (hk : k ≫ r = 𝟙 A)
    (t : H ⟶ X) (ht : t ≫ f = r ≫ j ≫ b) (h₀ : i ≫ t = j ≫ l) (h₁ : k ≫ t = a) :
    ∃ l' : B ⟶ X, j ≫ l' = a ∧ l' ≫ f = b := by
  let d := factorizationData (cofibrations M) (trivialFibrations M) i
  have hw : weakEquivalences M (d.p ≫ r) := (weakEquivalences M).comp_mem _ _ d.hp.2 hr
  have hdi : trivialCofibrations M d.i := ⟨d.hi, (weakEquivalences M).of_postcomp _ _ hw
    (by rw [← Category.assoc, d.fac, hi]; exact (weakEquivalences M).id_mem _)⟩
  have := hasLiftingProperty_of_wfs _ _
    ((cofibration_iff _).1 ((isCofibrant_iff A).1 inferInstance)) d.hp
  let w : CommSq (initial.to _) (initial.to A) d.p k := ⟨initial.hom_ext _ _⟩
  let u := pushout.desc l (d.p ≫ t) (by rw [← Category.assoc, d.fac, h₀]) (f := j) (g := d.i)
  let v := pushout.desc (𝟙 B) (d.p ≫ r ≫ j)
    (by rw [← Category.assoc, d.fac, ← Category.assoc, hi, Category.id_comp, Category.comp_id])
    (f := j) (g := d.i)
  have hv : weakEquivalences M v := by
    have h := (trivialCofibrations M).of_isPushout (IsPushout.of_hasPushout j d.i) hdi
    apply (weakEquivalences M).of_precomp _ _ h.2
    rw [show pushout.inl j d.i ≫ v = 𝟙 B from pushout.inl_desc ..]
    exact (weakEquivalences M).id_mem _
  have hu : u ≫ f = v ≫ b := by
    apply pushout.hom_ext
    · simp [u, v, hl]
    · simp [u, v, ht]
  let e := factorizationData (trivialCofibrations M) (fibrations M) v
  have he : trivialFibrations M e.p := ⟨e.hp, (weakEquivalences M).of_precomp _ _ e.hi.2
    (by rw [e.fac]; exact hv)⟩
  have := hasLiftingProperty_of_wfs _ _ e.hi (mem_fibrations f)
  let s : CommSq u e.i f (e.p ≫ b) := ⟨by rw [← Category.assoc, e.fac, hu]⟩
  have := hasLiftingProperty_of_wfs _ _ hj he
  let z : CommSq (w.lift ≫ pushout.inr j d.i ≫ e.i) j e.p (𝟙 B) := ⟨by
    rw [Category.assoc, Category.assoc, e.fac, show pushout.inr j d.i ≫ v = _ from
      pushout.inr_desc .., ← Category.assoc, w.fac_right, ← Category.assoc, hk,
      Category.id_comp, Category.comp_id]⟩
  refine ⟨z.lift ≫ s.lift, ?_, ?_⟩
  · rw [← Category.assoc, z.fac_left, Category.assoc, Category.assoc, s.fac_left,
      show pushout.inr j d.i ≫ u = _ from pushout.inr_desc .., ← Category.assoc, w.fac_right, h₁]
  · rw [Category.assoc, s.fac_right, ← Category.assoc, z.fac_right, Category.id_comp]

variable {C : Type u} [SmallCategory C] {Y : C ⥤ M} {F : C × SimplexCategory ⥤ M}
  (π : F ⟶ CategoryTheory.Prod.fst _ _ ⋙ Y)

open CategoryTheory.Prod in
/-- Edges in the singular presheaf over a vertex pulled back along the
augmentation, with endpoints pulled back along the same augmentation. -/
@[expose] def VerticalEdges (c : C) {X Z : M} (f : X ⟶ Z) : Prop :=
  ∀ (x y : Y.obj c ⟶ X), x ≫ f = y ≫ f →
    ∃ t : F.obj (c, ⦋1⦌) ⟶ X,
      F.map (𝟙 c ×ₘ SimplexCategory.δ (1 : Fin 2)) ≫ t = π.app (c, ⦋0⦌) ≫ x ∧
      F.map (𝟙 c ×ₘ SimplexCategory.δ (0 : Fin 2)) ≫ t = π.app (c, ⦋0⦌) ≫ y ∧
      t ≫ f = π.app (c, ⦋1⦌) ≫ x ≫ f

omit [ModelCategory M] in
open CategoryTheory.Prod in
theorem augmentation_face (c : C) (i : Fin 2) :
    F.map (𝟙 c ×ₘ SimplexCategory.δ i) ≫ π.app (c, ⦋1⦌) = π.app (c, ⦋0⦌) := by
  have e := π.naturality (𝟙 c ×ₘ SimplexCategory.δ i)
  change _ = π.app (c, ⦋0⦌) ≫ Y.map (𝟙 c) at e
  erw [Y.map_id, Category.comp_id] at e
  exact e

open CategoryTheory.Prod in
/-- A lift from the codomain, together with a vertical edge on the domain,
suffices to solve the original strictly commuting square. -/
theorem lifting_of_verticalEdges (c : C) [IsCofibrant (Y.obj c)]
    (hπ : ∀ j, trivialFibrations M (π.app j))
    {B X Z : M} (j : Y.obj c ⟶ B) (hj : cofibrations M j) (f : X ⟶ Z) [Fibration f]
    (h : ∀ b : B ⟶ Z, ∃ l : B ⟶ X, l ≫ f = b) (he : VerticalEdges π c f) :
    HasLiftingProperty j f := by
  constructor
  intro a b sq
  obtain ⟨l, hl⟩ := h b
  obtain ⟨t, h₀, h₁, ht⟩ := he (j ≫ l) a (by rw [Category.assoc, hl, sq.w])
  have := hasLiftingProperty_of_wfs _ _
    ((cofibration_iff _).1 ((isCofibrant_iff (Y.obj c)).1 inferInstance)) (hπ (c, ⦋0⦌))
  let s : CommSq (initial.to _) (initial.to (Y.obj c)) (π.app (c, ⦋0⦌)) (𝟙 _) :=
    ⟨initial.hom_ext _ _⟩
  let i (n : Fin 2) := s.lift ≫ F.map (𝟙 c ×ₘ SimplexCategory.δ n)
  have hi (n : Fin 2) : i n ≫ π.app (c, ⦋1⦌) = 𝟙 _ := by
    rw [show i n = _ from rfl, Category.assoc, augmentation_face, s.fac_right]
  obtain ⟨l', h₁', h₂'⟩ := rectify j hj f a b l hl _ (hπ (c, ⦋1⦌)).2 (i 1) (i 0)
    (hi 1) (hi 0) t (by rw [ht, Category.assoc j l, hl])
    (by unfold i; rw [Category.assoc, h₀, ← Category.assoc, s.fac_right, Category.id_comp])
    (by unfold i; rw [Category.assoc, h₁, ← Category.assoc, s.fac_right, Category.id_comp])
  exact CommSq.HasLift.mk' ⟨l', h₁', h₂'⟩

/-- The domain and codomain of each detecting cofibration need only occur
in the diagram. No arrow or fullness condition on the diagram is needed
for detection. -/
private theorem lift_test (hπ : ∀ j, trivialFibrations M (π.app j))
    {A B X Z : M} [IsCofibrant A] [IsCofibrant B] (j : A ⟶ B) (hj : cofibrations M j)
    (c d : C) (hc : Y.obj c = A) (hd : Y.obj d = B) (f : X ⟶ Z) [Fibration f]
    (h : ∀ c, IsCofibrant (Y.obj c) →
      (∀ b : Y.obj c ⟶ Z, ∃ l : Y.obj c ⟶ X, l ≫ f = b) ∧ VerticalEdges π c f) :
    HasLiftingProperty j f := by
  subst A B
  exact lifting_of_verticalEdges π c hπ j hj f (h d inferInstance).1 (h c inferInstance).2

section

variable [IsLocallyPresentable.{u} M] {I J : MorphismProperty M} [IsSmall.{u} I] [IsSmall.{u} J]

/-- There is a small family of cofibrant objects such that in any resolved
diagram containing them, vertex lifting and vertical edges detect weak
equivalences of fibrations. In particular, for the derived counit only the
edge condition needs to be verified. -/
theorem exists_edgeTests (hI : I.rlp = trivialFibrations M) (hJ : J.rlp = fibrations M) :
    ∃ (ι : Type u) (D : ι → M), (∀ i, IsCofibrant (D i)) ∧
      ∀ {C : Type u} [SmallCategory C] (Y : C ⥤ M), (∀ i, ∃ c, Y.obj c = D i) →
      ∀ {F : C × SimplexCategory ⥤ M} (π : F ⟶ CategoryTheory.Prod.fst _ _ ⋙ Y),
      (∀ j, trivialFibrations M (π.app j)) → ∀ ⦃X Z : M⦄ (f : X ⟶ Z) [Fibration f],
      (∀ c, IsCofibrant (Y.obj c) →
        (∀ b : Y.obj c ⟶ Z, ∃ l : Y.obj c ⟶ X, l ≫ f = b) ∧ VerticalEdges π c f) →
      WeakEquivalence f := by
  obtain ⟨ι, j, hj, ht⟩ := exists_detectingCofibrations hI hJ
  have hc (i : ι) : IsCofibrant (j i).right := by
    let := (hj i).1
    let := (cofibration_iff _).2 (hj i).2
    exact isCofibrant_of_cofibration (j i).hom
  refine ⟨ι ⊕ ι, Sum.elim (fun i ↦ (j i).left) (fun i ↦ (j i).right),
    Sum.rec (fun i ↦ (hj i).1) hc, ?_⟩
  intro C _ Y hY F π hπ X Z f _ h
  apply (ht f).2
  intro i
  obtain ⟨c, he⟩ := hY (.inl i)
  obtain ⟨d, he'⟩ := hY (.inr i)
  let := (hj i).1
  exact lift_test π hπ _ (hj i).2 c d he he' f h

end

end

end HigherToposTheory.WeakExponentialLimit.Dugger
