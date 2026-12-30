module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonBoundaryTransport
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonWalkingArrowSquare
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonDescent

/-!
# Relative normalization with edge coskeleta

For an index inclusion bijective on edges, the cylinder on the boundary
extends uniquely into a target presented by its reflexive graph. On twisted
arrows this inclusion is only bijective on vertices. Nevertheless the two
sections then have the same vertices, so the mixed edges of a relative
homotopy can simply be read from the old section. This applies to all
simplex boundaries starting with the triangle.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories AugmentedSimplexCategory
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit
noncomputable section

variable {A K X Y C : SSet.{u}}
local notation "tw" => Functor.whiskerLeft twistedArrowOrdinal.op

/-- Presentation by the reflexive graph: the endomorphisms of `[1]` encode
both endpoints followed by the degeneracy, as well as the identity. -/
@[expose] def PresentedByEdges (Y : SSet.{u}) : Prop :=
  ∀ (X : SSet.{u}) (e : X _⦋1⦌ → Y _⦋1⦌),
    (∀ (r : ⦋1⦌ ⟶ ⦋1⦌) (x : X _⦋1⦌), e (X.map r.op x) = Y.map r.op (e x)) →
    ∃! f : X ⟶ Y, ∀ x, f.app (op ⦋1⦌) x = e x

theorem PresentedByEdges.ext (h : PresentedByEdges Y) {f g : X ⟶ Y}
    (e : ∀ x, f.app (op ⦋1⦌) x = g.app (op ⦋1⦌) x) : f = g :=
  (h X (g.app (op ⦋1⦌)) (fun _ _ ↦ g.naturality_apply ..)).unique e (fun _ ↦ rfl)

theorem PresentedByEdges.extend (h : PresentedByEdges Y) (i : A ⟶ K)
    (hi : Function.Bijective (i.app (op ⦋1⦌))) (a : A ⟶ Y) : ∃ b, i ≫ b = a := by
  let e := Equiv.ofBijective _ hi
  let f (x : K _⦋1⦌) := a.app (op ⦋1⦌) (e.symm x)
  have ef (x : A _⦋1⦌) : f (i.app (op ⦋1⦌) x) = a.app (op ⦋1⦌) x :=
    congrArg (a.app _) (e.symm_apply_apply x)
  obtain ⟨b, hb, -⟩ := h K f (by
    intro r x
    obtain ⟨x, rfl⟩ := hi.2 x
    rw [← i.naturality_apply, ef, ef, a.naturality_apply])
  exact ⟨b, h.ext fun x ↦ (hb _).trans (ef x)⟩

private theorem endoOne (r : ⦋1⦌ ⟶ ⦋1⦌) : r = 𝟙 _ ∨
    ∃ i : Fin 2, r = SimplexCategory.const _ _ i := by
  have m := r.toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
  rcases m.eq_or_lt with e | e
  · right
    refine ⟨r.toOrderHom 0, SimplexCategory.Hom.ext _ _ (DFunLike.ext _ _ fun i ↦ ?_)⟩
    fin_cases i
    · rfl
    · exact e.symm
  · left
    have h := (by decide : ∀ i j : Fin 2, i < j → i = 0 ∧ j = 1) _ _ e
    apply SimplexCategory.Hom.ext
    refine DFunLike.ext _ _ fun i ↦ ?_
    fin_cases i
    · exact h.1
    · exact h.2

/-- When endpoints agree on vertices, retaining the old mixed edges gives a
homotopy. Every subobject on which the sections agree is fixed pointwise. -/
private theorem pathByEdges (h : PresentedByEdges Y) (i : A ⟶ K)
    (hi : Function.Surjective (i.app (op ⦋0⦌))) (f g : K ⟶ Y) (e : i ≫ f = i ≫ g) :
    ∃ H : K ⊗ Δ[1] ⟶ Y, ι₀ ≫ H = f ∧ ι₁ ≫ H = g ∧ i ▷ Δ[1] ≫ H = fst _ _ ≫ i ≫ g ∧
      ∀ x : (K ⊗ (Δ[1] : SSet.{u})) _⦋1⦌, H.app _ x = f.app _ x.1 ∨ H.app _ x = g.app _ x.1 := by
  let F (x : (K ⊗ (Δ[1] : SSet.{u})) _⦋1⦌) :=
    if stdSimplex.asOrderHom x.2 1 = 0 then f.app (op ⦋1⦌) x.1 else g.app (op ⦋1⦌) x.1
  have sub (x : A _⦋1⦌) (t : (Δ[1] : SSet.{u}) _⦋1⦌) :
      F (i.app _ x, t) = g.app _ (i.app _ x) := by
    unfold F
    split
    · exact congrArg (fun a ↦ a.app _ x) e
    · rfl
  obtain ⟨H, hH, -⟩ := h _ F (by
    intro r x
    rcases endoOne r with rfl | ⟨j, rfl⟩
    · rw [op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]; rfl
    have eq : f.app _ (K.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ j).op x.1) =
        g.app _ (K.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ j).op x.1) := by
      let u := SimplexCategory.const ⦋0⦌ ⦋1⦌ j
      let v := SimplexCategory.const ⦋1⦌ ⦋0⦌ 0
      obtain ⟨z, hz⟩ := hi (K.map u.op x.1)
      have hz' : i.app _ (A.map v.op z) = K.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ j).op x.1 := by
        rw [i.naturality_apply, hz, ← ConcreteCategory.comp_apply, ← K.map_comp]
        rfl
      rw [← hz']
      exact congrArg (fun a ↦ a.app _ (A.map v.op z)) e
    unfold F
    split_ifs <;> rw [← NatTrans.naturality_apply]
    · rfl
    · exact eq
    · exact eq.symm
    · rfl)
  refine ⟨H, h.ext fun x ↦ ?_, h.ext fun x ↦ ?_, h.ext fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (hH (ι₀.app _ x)).trans (ite_eq_left rfl)
  · exact (hH (ι₁.app _ x)).trans (ite_eq_right (by decide : (1 : Fin 2) ≠ 0))
  · exact (hH _).trans (sub x.1 x.2)
  · rw [hH]; unfold F; split <;> simp

private theorem opEdgeExt (h : PresentedByEdges C) {f g : X ⟶ C.op}
    (e : ∀ x, f.app (op ⦋1⦌) x = g.app (op ⦋1⦌) x) : f = g := by
  let unrev (a : X ⟶ C.op) : X.op ⟶ C :=
    { app := fun d ↦ ↾fun x ↦ opObjEquiv (a.app d (opObjEquiv x))
      naturality := by
        rintro ⟨m⟩ ⟨n⟩ r
        apply ConcreteCategory.hom_ext
        intro x
        have w := a.naturality_apply (SimplexCategory.rev.map r.unop).op (opObjEquiv x)
        apply_fun opObjEquiv at w
        change _ = C.map (SimplexCategory.rev.map (SimplexCategory.rev.map r.unop)).op
          (opObjEquiv (a.app _ (opObjEquiv x))) at w
        rw [SimplexCategory.rev_map_rev_map] at w
        exact w }
  have eq : unrev f = unrev g := h.ext fun x ↦ congrArg opObjEquiv (e (opObjEquiv x))
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  exact opObjEquiv.injective (congrArg (fun k ↦ k.app d (opObjEquiv.symm x)) eq)

/-- Restriction commutes with evaluation at the canonical two-block label. -/
theorem twistedCylinder_restrict (i : A ⟶ K) (q : K ⊗ (Δ[1] : SSet.{u}) ⟶ C) :
    tw i ≫ twistedCylinder q = twistedCylinder (i ▷ Δ[1] ≫ q) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  rfl

/-- A stationary normalization when every edge is on the boundary, and
both the target and its twisted arrows are presented by their edges. -/
theorem normalizesRel_of_presentedByEdges (hc : PresentedByEdges C)
    (ht : PresentedByEdges (twistedArrow C)) (i : A ⟶ K)
    (hi : Function.Bijective (i.app (op ⦋1⦌)))
    {Z E : K ⟶ C} (a : twistedArrow K ⟶ twistedArrow C)
    (hz : a ≫ twistedArrowSource C = twistedArrowSource _ ≫ Z)
    (he : a ≫ twistedArrowTarget C = twistedArrowTarget _ ≫ opFunctor.map E)
    (hn : CutNormalized (tw i ≫ a)) : NormalizesRel i a := by
  let b := cutCompatible_iff_cutNormalized.mpr hn
  have bz : ι₀ ≫ b.cylinder = i ≫ Z := by
    apply b.source
    rw [Category.assoc, hz, ← Category.assoc, ← Category.assoc]
    congr 1
    apply SSet.hom_ext
    intro d
    exact (i.naturality (inl' d.unop d.unop).op).symm
  have be : ι₁ ≫ b.cylinder = i ≫ E := by
    apply b.target
    rw [Category.assoc, he, opFunctor.map_comp, ← Category.assoc, ← Category.assoc]
    congr 1
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    apply opObjEquiv.injective
    exact (i.naturality_apply (inr' d.unop d.unop).op x).symm
  obtain ⟨q, hq⟩ := hc.extend (i ▷ Δ[1]) (hi.prodMap Function.bijective_id) b.cylinder
  have cancel {f g : K ⟶ C} (w : i ≫ f = i ≫ g) : f = g := by
    apply hc.ext
    intro x
    obtain ⟨y, rfl⟩ := hi.2 x
    exact congrArg (fun k ↦ k.app _ y) w
  have qz : ι₀ ≫ q = Z := cancel (by rw [← Category.assoc, bottomNat, Category.assoc, hq, bz])
  have qe : ι₁ ≫ q = E := cancel (by rw [← Category.assoc, topNat, Category.assoc, hq, be])
  have e : tw i ≫ twistedCylinder q = tw i ≫ a := by
    rw [twistedCylinder_restrict, hq, b.twistedCylinder_cylinder]
  obtain ⟨H, h₀, h₁, hsub, hmix⟩ := pathByEdges ht (tw i) hi.2 _ _ e
  refine ⟨H, ⟨h₁, ?_, ?_⟩, hsub⟩
  · have pe : twistedCylinder q ≫ twistedArrowProjection C = a ≫ twistedArrowProjection C := by
      apply Limits.prod.hom_ext
      · rw [Category.assoc, Category.assoc, twistedArrowProjection_fst, twistedCylinder_source,
          qz, hz]
      · rw [Category.assoc, Category.assoc, twistedArrowProjection_snd, twistedCylinder_target,
          qe, he]
    have edge (x : (twistedArrow K ⊗ (Δ[1] : SSet.{u})) _⦋1⦌) :
        (H ≫ twistedArrowProjection C).app _ x = (fst _ _ ≫ a ≫ twistedArrowProjection C).app _ x := by
      change (twistedArrowProjection C).app _ (H.app _ x) = (a ≫ twistedArrowProjection C).app _ x.1
      rcases hmix x with hx | hx
      · rw [hx]; exact congrArg (fun f ↦ f.app _ x.1) pe
      · rw [hx]; rfl
    apply Limits.prod.hom_ext
    · exact hc.ext fun x ↦ congrArg (fun v ↦ (Limits.prod.fst : C ⨯ C.op ⟶ C).app _ v) (edge x)
    · exact opEdgeExt hc fun x ↦ congrArg (fun v ↦ (Limits.prod.snd : C ⨯ C.op ⟶ C.op).app _ v) (edge x)
  · rw [h₀]
    exact cutCompatible_iff_cutNormalized.mp (cutCompatible_twistedCylinder _)

/-- From dimension two onwards, the boundary still contains all edges. -/
theorem bijective_boundary_edges (n : ℕ) :
    Function.Bijective ((boundary.{u} (n+2)).ι.app (op ⦋1⦌)) := by
  refine ⟨fun _ _ h ↦ Subtype.ext h, fun x ↦ ⟨⟨x, ?_⟩, rfl⟩⟩
  apply (mem_boundary_iff_notMem_range x).mpr
  by_contra h
  push Not at h
  have := Fintype.card_le_of_surjective (⇑x) h
  simp at this

/-- The entire prescribed boundary path extends, including on the triangle. -/
theorem extendsCutNormalizations_of_presentedByEdges [C.Quasicategory]
    (hc : PresentedByEdges C) (ht : PresentedByEdges (twistedArrow C)) (n : ℕ)
    {Z E : Δ[n+2] ⟶ C} (a : twistedArrow Δ[n+2] ⟶ twistedArrow C)
    (hz : a ≫ twistedArrowSource C = twistedArrowSource _ ≫ Z)
    (he : a ≫ twistedArrowTarget C = twistedArrowTarget _ ≫ opFunctor.map E) :
    ExtendsCutNormalizations (boundary (n+2)).ι a :=
  (extendsCutNormalizations_iff_normalizesRel _ (rightFibrations_twistedArrowProjection C) Z E).mpr
    (normalizesRel_of_presentedByEdges hc ht _ (bijective_boundary_edges n)) a hz he

/-- Surjectivity for every index and quasicategorical targets with these presentations. -/
theorem rightTransformationsToEnd_surjective_of_presentedByEdges [C.Quasicategory]
    (hc : PresentedByEdges C) (ht : PresentedByEdges (twistedArrow C))
    {Z E : K ⟶ C} (s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E) :
    ∃ t : (Δ[0] : SSet.{u}) ⟶ RightTransformations Z E,
      Nonempty (SSet.Homotopy (t ≫ rightTransformationsToEnd Z E) s) :=
  rightTransformationsToEnd_surjective_of_normalizesRel
    (fun n _ _ ↦ normalizesRel_of_presentedByEdges hc ht _ (bijective_boundary_edges n)) s

end
end HigherToposTheory.WeakExponentialLimit
