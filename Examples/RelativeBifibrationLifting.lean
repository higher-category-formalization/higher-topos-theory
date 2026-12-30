module

import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter2.RelativeBifibrationLifting
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.EquivalenceCoreKan
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Examples for HTT Lemma 2.4.7.8 and Proposition 2.4.7.9

Let `J` be the walking isomorphism, a contractible Kan complex with vertices `x₀` and `x₁`. For
`B = S × T`, the projection `B × J ⟶ B` is a bifibration over `S × T`, and the section `B ⟶ B × J`
at `x₀` is a homotopy equivalence on every fiber. We take `B = ∂Δ² × ∂Δ²`, except in the second
example.

* By `exists_deformationRetraction_of_bifibration_vertexFibers`, which sharpens Proposition 2.4.7.9,
  the section at `x₀` is the inclusion of a deformation retract over the base. It is not an
  isomorphism.
* Lemma 2.4.7.8 over the inner horn: for `B = Λ²₁ × Δ¹`, the homotopy from the section at `x₁` to
  the section at `x₀`, prescribed on `Λ²₁ × {0}`, extends to `B`.
* The inclusion `B × {x₀, x₁} ⟶ B × J` is a monomorphism of bifibrations, but on fibers it is the
  inclusion of two points in a contractible space. It has no retraction, since a retraction would
  join the two points by an edge. So the fiberwise hypothesis cannot be dropped.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd)
open HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

private abbrev base : SSet.{0} := (∂Δ[2] : SSet.{0}) ⊗ (∂Δ[2] : SSet.{0})

private theorem exists_vertex_base : Nonempty (base _⦋0⦌) := by
  obtain ⟨x, -⟩ := surjective_vertices_boundary_ι (Nat.succ_pos 1) (stdSimplex.obj₀Equiv.symm 0)
  exact ⟨(x, x)⟩

/-- A constant family of Kan complexes is a bifibration. -/
private theorem isBifibration_constantFamily (S T K : SSet.{0}) [K.KanComplex] :
    IsBifibration (fst (S ⊗ T) K) := by
  have hLift (n : ℕ) (k : Fin (n + 2)) : HasLiftingProperty (horn (n + 1) k).ι (fst (S ⊗ T) K) := by
    refine ⟨fun {a f} sq ↦ ?_⟩
    obtain ⟨l, hl⟩ := KanComplex.hornFilling (a ≫ snd (S ⊗ T) K)
    refine CommSq.HasLift.mk' ⟨lift f l, ?_, lift_fst _ _⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, sq.w]
    · rw [Category.assoc, lift_snd, ← hl]
  refine ⟨?_, fun n _ _ sq _ ↦ (hLift n 0).sq_hasLift sq,
    fun n _ _ sq _ ↦ (hLift n (Fin.last (n + 1))).sq_hasLift sq⟩
  rw [innerFibration_iff]
  rintro A B i @⟨m, k, _, _⟩
  exact hLift (m + 1) k

private theorem isBifibration_id (S T : SSet.{0}) : IsBifibration (𝟙 (S ⊗ T)) :=
  ⟨(innerFibration_iff _).2 (innerFibrations.id_mem _),
    fun _ _ f sq _ ↦ CommSq.HasLift.mk'
      ⟨f, sq.w.symm.trans (Category.comp_id _), Category.comp_id f⟩,
    fun _ _ f sq _ ↦ CommSq.HasLift.mk'
      ⟨f, sq.w.symm.trans (Category.comp_id _), Category.comp_id f⟩⟩

/-! ### A deformation retract -/

private abbrev sectionZero (B : SSet.{0}) : B ⟶ B ⊗ coherentIso.{0} :=
  lift (𝟙 B) (SSet.const coherentIso.x₀)

private theorem sectionZero_vertexFibers {S T : SSet.{0}} (s : S _⦋0⦌) (t : T _⦋0⦌) :
    HasSimplicialHomotopyInverse
      (baseChangeMap (r := sectionZero (S ⊗ T)) (q := fst (S ⊗ T) coherentIso.{0}) rfl
        (lift (SSet.const s : (Δ[0] : SSet.{0}) ⟶ _) (SSet.const t))) := by
  have := coherentIso_kanComplex.{0}
  have hq := isBifibration_constantFamily S T coherentIso.{0}
  have hpq : IsBifibration (sectionZero (S ⊗ T) ≫ fst (S ⊗ T) coherentIso.{0}) := by
    rw [lift_fst]
    exact isBifibration_id S T
  let v : (Δ[0] : SSet.{0}) ⟶ S ⊗ T := lift (SSet.const s) (SSet.const t)
  let : (pullback (sectionZero (S ⊗ T) ≫ fst (S ⊗ T) coherentIso.{0}) v).KanComplex :=
    hpq.kanComplex_vertexFiber s t
  let : (pullback (fst (S ⊗ T) coherentIso.{0}) v).KanComplex := hq.kanComplex_vertexFiber s t
  apply (SSet.categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
  -- Both fibers are trivially fibered over the point.
  have hY := (monomorphisms SSet.{0}).rlp.of_isPullback
    (IsPullback.of_hasPullback (fst (S ⊗ T) coherentIso.{0}) v)
    (coherentIso.rlp_cylinder_fst (S ⊗ T))
  have hX : (monomorphisms SSet.{0}).rlp (sectionZero (S ⊗ T) ≫ fst (S ⊗ T) coherentIso.{0}) := by
    rw [lift_fst]
    exact MorphismProperty.of_isIso _ _
  apply categoricalEquivalences.of_postcomp _ (pullback.snd (fst (S ⊗ T) coherentIso.{0}) v)
    (categoricalEquivalence_of_rlp_monomorphisms hY)
  rw [baseChangeMap_snd]
  exact categoricalEquivalence_of_rlp_monomorphisms
    ((monomorphisms SSet.{0}).rlp.of_isPullback (IsPullback.of_hasPullback _ v) hX)

example : ∃ (r : base ⊗ coherentIso.{0} ⟶ base) (H : (base ⊗ coherentIso.{0}) ⊗ Δ[1] ⟶ _),
    sectionZero base ≫ r = 𝟙 base ∧ ι₀ ≫ H = 𝟙 _ ∧ ι₁ ≫ H = r ≫ sectionZero base ∧
      H ≫ fst base coherentIso.{0} = fst _ _ ≫ fst _ _ ∧ ¬ IsIso r := by
  have := coherentIso_kanComplex.{0}
  have : Mono (sectionZero base) := mono_of_mono_fac (lift_fst (𝟙 base) (SSet.const coherentIso.x₀))
  obtain ⟨r, H, hr, -, hs, ht, hH, -⟩ := exists_deformationRetraction_of_bifibration_vertexFibers
    (sectionZero base) (fst base coherentIso.{0}) (by rw [lift_fst]; exact isBifibration_id _ _)
    (isBifibration_constantFamily _ _ _) sectionZero_vertexFibers
  refine ⟨r, H, hr, hs, ht, hH, fun hIso ↦ coherentIso_x₀_ne_x₁ ?_⟩
  -- If `r` is an isomorphism, then `r ≫ sectionZero` is the identity, but it misses `x₁`.
  have hrp : r ≫ sectionZero base = 𝟙 _ := by
    have h : sectionZero base = inv r := by rw [← cancel_mono r, hr, IsIso.inv_hom_id]
    exact (congrArg (r ≫ ·) h).trans (IsIso.hom_inv_id r)
  obtain ⟨b⟩ := exists_vertex_base
  exact congrArg (fun f : base ⊗ coherentIso.{0} ⟶ base ⊗ coherentIso.{0} ↦
    ((f ≫ snd _ _).app (op ⦋0⦌) (b, coherentIso.x₁))) hrp

/-! ### A prescribed homotopy at one end of a cylinder over the inner horn -/

/-- The inverse edge `x₁ ⟶ x₀` of the walking isomorphism. -/
private abbrev inverseEdge : (Δ[1] : SSet.{0}) ⟶ coherentIso.{0} :=
  SSet.yonedaEquiv.symm coherentIso.inv.edge

/-- The homotopy from the section at `x₁` to the section at `x₀` along the inverse edge, over the
end `Λ[2, 1] × {0}` of `Λ[2, 1] × Δ[1]`. -/
private noncomputable abbrev hornHomotopy :
    (Λ[2, 1] : SSet.{0}) ⊗ Δ[1] ⟶ ((Λ[2, 1] : SSet.{0}) ⊗ Δ[1]) ⊗ coherentIso.{0} :=
  lift (fst _ _ ≫ ι₀) (snd _ _ ≫ inverseEdge)

private theorem hornHomotopy_source :
    ι₀ ≫ hornHomotopy = ι₀ ≫ lift (𝟙 _) (SSet.const coherentIso.x₁) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp only [Category.assoc, lift_snd, SSet.ι₀_snd_assoc, SSet.const_comp]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)

private theorem hornHomotopy_target : ι₁ ≫ hornHomotopy = ι₀ ≫ sectionZero _ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp only [Category.assoc, lift_snd, SSet.ι₁_snd_assoc, SSet.const_comp]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)

-- Lemma 2.4.7.8 for `S = Λ[2, 1]`, `T = Δ[1]` and `A = S × {0} ⊆ B = S × T`: the homotopy from the
-- section at `x₁` to the section at `x₀` extends from `A` to `B`. Its two ends on `A` differ, and
-- `A` does not contain all vertices of `B`.
example : ι₀ ≫ hornHomotopy ≠ ι₁ ≫ hornHomotopy ∧
    ¬ Function.Surjective ((ι₀ : (Λ[2, 1] : SSet.{0}) ⟶ _ ⊗ Δ[1]).app (op ⦋0⦌)) ∧
    ∃ (f : (Λ[2, 1] : SSet.{0}) ⊗ Δ[1] ⟶ Λ[2, 1] ⊗ Δ[1])
      (H : ((Λ[2, 1] : SSet.{0}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (Λ[2, 1] ⊗ Δ[1]) ⊗ coherentIso.{0}),
      H ≫ fst _ _ = fst _ _ ∧ ι₀ ≫ H = lift (𝟙 _) (SSet.const coherentIso.x₁) ∧
        ι₁ ≫ H = f ≫ sectionZero _ ∧ ι₀ ≫ f = ι₀ ∧ (ι₀ ▷ Δ[1]) ≫ H = hornHomotopy := by
  have := coherentIso_kanComplex.{0}
  have : Mono (ι₀ : (Λ[2, 1] : SSet.{0}) ⟶ _ ⊗ Δ[1]) := mono_of_mono_fac (lift_fst (𝟙 _) _)
  let a : (Λ[2, 1] : SSet.{0}) _⦋0⦌ := horn.const 0 1 0 (op ⦋0⦌)
  refine ⟨fun h ↦ coherentIso_x₀_ne_x₁ ?_, fun h ↦ ?_, ?_⟩
  · rw [hornHomotopy_source, hornHomotopy_target] at h
    exact (congrArg (fun k : (Λ[2, 1] : SSet.{0}) ⟶ (Λ[2, 1] ⊗ Δ[1]) ⊗ coherentIso.{0} ↦
      (k ≫ snd _ _).app (op ⦋0⦌) a) h).symm
  · obtain ⟨b, hb⟩ := h (a, stdSimplex.obj₀Equiv.symm 1)
    exact absurd (stdSimplex.obj₀Equiv.symm.injective (congrArg Prod.snd hb)) (by decide)
  · obtain ⟨f, H, -, hH, hs, ht, hf, hr⟩ := exists_bifibration_relativeHomotopyExtension
      (sectionZero _) (fst _ _) (by rw [lift_fst]; exact isBifibration_id _ _)
      (isBifibration_constantFamily _ _ _) sectionZero_vertexFibers ι₀ ι₀
      (lift (𝟙 _) (SSet.const coherentIso.x₁)) hornHomotopy (by simp)
      hornHomotopy_source hornHomotopy_target
    exact ⟨f, H, by rw [hH, lift_fst, Category.comp_id], hs, ht, hf, hr⟩

/-! ### The fiberwise hypothesis is needed -/

private abbrev twoPoints : SSet.{0} := nerve (Discrete Bool)

private instance : twoPoints.KanComplex :=
  kanComplex_of_quasicategory_of_invStruct fun s ↦
    ⟨(Edge.InvStruct.invStructId (twoPoints.δ 1 s)).ofEq (by
      refine ComposableArrows.ext₁ rfl (Discrete.ext (Discrete.eq_of_hom s.hom)) ?_
      exact Subsingleton.elim _ _)⟩

/-- The inclusion of the two vertices of the walking isomorphism. -/
private abbrev endpoints : twoPoints ⟶ coherentIso.{0} :=
  nerveMap (Discrete.functor fun b ↦ WalkingIso.equivBool.symm b)

private instance : Mono endpoints := by
  have (d : SimplexCategoryᵒᵖ) : Mono (endpoints.app d) := by
    rw [mono_iff_injective]
    intro x y h
    refine CategoryTheory.Functor.ext
      (fun i ↦ Discrete.ext (WalkingIso.equivBool.symm.injective ?_))
      fun _ _ _ ↦ Subsingleton.elim _ _
    exact congrArg (fun z : coherentIso.{0}.obj d ↦ z.obj i) h
  exact NatTrans.mono_of_mono_app _

private instance : Mono (base ◁ endpoints) := by
  refine ⟨fun a b h ↦ CartesianMonoidalCategory.hom_ext _ _ ?_ ((cancel_mono endpoints).1 ?_)⟩
  · simpa only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst] using
      congrArg (· ≫ fst _ _) h
  · simpa only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd] using
      congrArg (· ≫ snd _ _) h

example : IsBifibration ((base ◁ endpoints) ≫ fst base coherentIso.{0}) ∧
    IsBifibration (fst base coherentIso.{0}) ∧ Mono (base ◁ endpoints) ∧
    ¬ ∃ r : base ⊗ coherentIso.{0} ⟶ base ⊗ twoPoints, (base ◁ endpoints) ≫ r = 𝟙 _ := by
  have := coherentIso_kanComplex.{0}
  refine ⟨by
      rw [CartesianMonoidalCategory.whiskerLeft_fst]
      exact isBifibration_constantFamily _ _ _,
    isBifibration_constantFamily _ _ _, inferInstance, ?_⟩
  rintro ⟨r, hr⟩
  obtain ⟨b⟩ := exists_vertex_base
  let c : coherentIso.{0} ⟶ twoPoints := lift (SSet.const b) (𝟙 _) ≫ r ≫ snd _ _
  have hc : endpoints ≫ c = 𝟙 _ := by
    have h : endpoints ≫ lift (SSet.const b) (𝟙 _) =
        lift (SSet.const b) (𝟙 _) ≫ (base ◁ endpoints) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
          lift_fst, SSet.comp_const]
      · rw [Category.assoc, lift_snd, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
          CartesianMonoidalCategory.lift_snd_assoc, Category.comp_id, Category.id_comp]
    rw [← Category.assoc, h, Category.assoc, reassoc_of% hr, lift_snd]
  -- The image of the edge `x₀ ⟶ x₁` under `c` joins the two points.
  have hv (i : Bool) : (c.app (op ⦋0⦌) (endpoints.app (op ⦋0⦌) (ComposableArrows.mk₀ ⟨i⟩))).obj 0 =
      (⟨i⟩ : Discrete Bool) :=
    congrArg (fun f : twoPoints ⟶ twoPoints ↦ (f.app (op ⦋0⦌) (ComposableArrows.mk₀ ⟨i⟩)).obj 0) hc
  have hSource : (c.app (op ⦋0⦌) coherentIso.x₀).obj 0 = (⟨false⟩ : Discrete Bool) :=
    (congrArg (fun z ↦ (c.app (op ⦋0⦌) z).obj 0) (ComposableArrows.ext₀ rfl)).trans (hv false)
  have hTarget : (c.app (op ⦋0⦌) coherentIso.x₁).obj 0 = (⟨true⟩ : Discrete Bool) :=
    (congrArg (fun z ↦ (c.app (op ⦋0⦌) z).obj 0) (ComposableArrows.ext₀ rfl)).trans (hv true)
  have hEdge := Discrete.eq_of_hom (nerve.homEquiv (coherentIso.hom.map c))
  change ((c.app (op ⦋0⦌) coherentIso.x₀).obj 0).as = ((c.app (op ⦋0⦌) coherentIso.x₁).obj 0).as
    at hEdge
  rw [hSource, hTarget] at hEdge
  exact Bool.false_ne_true hEdge
