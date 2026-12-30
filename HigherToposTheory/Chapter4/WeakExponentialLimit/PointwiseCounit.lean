module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.CylinderPointwiseUnit
import all HigherToposTheory.Chapter4.WeakExponentialLimit.CylinderPostcomposition
import all HigherToposTheory.Chapter4.WeakExponentialLimit.CylinderPointwiseUnit
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ParameterizedTranspose
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ParameterizedUnitDiagonals
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition

/-!
# The pointwise counit determined by a unit

If an evaluation transposes to the identity, its action on mapping spaces
is inverse to the unit comparison. We check the triangle on the universal
cylinder, not just on the vertices of the mapping space.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.IntervalCorrespondence LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C U : SSet.{u}}

local notation "I" => Δ[1]
local notation "prism(" p ")" => Iso.hom (β_ _ I) ≫ Subtype.val (cylinderMappingFiberHomEquiv _ _ p)

private def acted {b w : C _⦋0⦌} (p : U ⟶ cylinderMappingFiber b w) (L : C ⟶ C) :=
  diagramEdge ((prism(p)) ≫ L) (x := L.app (op ⦋0⦌) b) (y := L.app (op ⦋0⦌) w)
    (by rw [← Category.assoc, prism_start, SSet.const_comp])
    (by rw [← Category.assoc, prism_end, SSet.const_comp])

private theorem acted_curry {b w : C _⦋0⦌} (p : U ⟶ cylinderMappingFiber b w) (L : C ⟶ C) :
    curry ((prism(p)) ≫ L) = SSet.yonedaEquiv.symm (acted p L).edge :=
  (Equiv.symm_apply_apply _ _).symm

private theorem prism_naturality {L M : C ⟶ C} (H : SSet.Homotopy L M)
    {b w : C _⦋0⦌} (p : U ⟶ cylinderMappingFiber b w)
    (i : ∀ a : C _⦋0⦌, Edge (L.app (op ⦋0⦌) a) (M.app (op ⦋0⦌) a))
    (hi : ∀ a, SSet.yonedaEquiv.symm (i a).edge = intervalEdge a ≫ H.h) :
    let d := constantDiagrams U C
    homMk (acted p L) ≫ homMk ((i w).map d) = homMk ((i b).map d) ≫ homMk (acted p M) := by
  intro d
  apply diagram_square _ _ _ _ (((prism(p)) ▷ I) ≫ H.h)
  · change curry (SSet.ι₀ ≫ _) = _
    rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, H.h₀, acted_curry]
  · rw [← Category.assoc, ← comp_whiskerRight, prism_end, ← constant_side, hi]; rfl
  · rw [← Category.assoc, ← comp_whiskerRight, prism_start, ← constant_side, hi]; rfl
  · change curry (SSet.ι₁ ≫ _) = _
    rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, H.h₁, acted_curry]

local instance [C.Quasicategory] : C.op.Quasicategory := HigherToposTheory.quasicategory_op

variable [C.Quasicategory]

private theorem cancel_unit (R : C ⟶ C) {a b w : C _⦋0⦌}
    (e : Edge a (R.app (op ⦋0⦌) b)) (he : IsPointwiseUnit R e)
    (p : U ⟶ cylinderMappingFiber b w) (q : U ⟶ cylinderMappingFiber a (R.app (op ⦋0⦌) w))
    (hq : IsIso (toKanHomotopyCategory.map q))
    (h : ComposesOver (snd U I ≫ SSet.yonedaEquiv.symm e.edge) ((prism(p)) ≫ R) (prism(q))) :
    IsIso (toKanHomotopyCategory.map p) := by
  let V := cylinderMappingFiber b w
  obtain ⟨r, hr⟩ := exists_cylinder_composite (snd V I ≫ SSet.yonedaEquiv.symm e.edge)
    ((prism(𝟙 V)) ≫ R) (ProductAdjointFamily.const_edge_start e)
    (by rw [ProductAdjointFamily.const_edge_end, ← Category.assoc, prism_start, SSet.const_comp])
    (c := R.app (op ⦋0⦌) w) (by rw [← Category.assoc, prism_end, SSet.const_comp])
  have hr' := (hr.pointwiseUnitComparison_iso_iff R e (𝟙 V) r (by infer_instance)).2 (he w)
  have ht := hr.whisker p (𝟙 C)
  simp only [Category.comp_id] at ht
  rw [← Category.assoc, whiskerRight_snd, ← Category.assoc, prism_pre, Category.comp_id,
    prism_pre] at ht
  have eq : toKanHomotopyCategory.map q = toKanHomotopyCategory.map (p ≫ r) := by
    apply prism_eq
    rw [← (comp_iff (e.map (constantDiagrams U C)) (acted p R) (prismEdge q)
      (constant_side U e) (acted_curry p R) (prismEdge_curry q)).1 h]
    exact (comp_iff _ _ _ (constant_side U e) (acted_curry p R) (prismEdge_curry _)).1 ht
  rw [eq, Functor.map_comp] at hq
  exact IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map r)

private theorem counit_iff (L : C ⟶ C) {b w x : C _⦋0⦌}
    (ev : Edge (L.app (op ⦋0⦌) w) x)
    (p : cylinderMappingFiber b w ⟶ cylinderMappingFiber (L.app (op ⦋0⦌) b) x)
    (hp : ComposesOver ((prism(𝟙 (cylinderMappingFiber b w))) ≫ L)
      (snd _ I ≫ SSet.yonedaEquiv.symm ev.edge) (prism(p))) :
    IsIso (toKanHomotopyCategory.map p) ↔ IsIso (toKanHomotopyCategory.map (pointwiseUnitComparison (opFunctor.map L)
      (y := opObjEquiv.symm w) (opEdge ev) (opObjEquiv.symm b))) := by
  have h := hp.reversed
  have hL : reversedArrow ((prism(𝟙 (cylinderMappingFiber b w))) ≫ L) =
      reversedArrow (prism(𝟙 (cylinderMappingFiber b w))) ≫ opFunctor.map L := by
    simp only [reversedArrow, Functor.map_comp, Category.assoc]
  rw [hL, reverse_const, reverse_prism, reverse_prism] at h
  rw [← reverse_iso_iff p]
  exact h.pointwiseUnitComparison_iso_iff (opFunctor.map L) (y := opObjEquiv.symm w)
    (z := opObjEquiv.symm b) (opEdge ev) _ _
    ((reverse_iso_iff (𝟙 (cylinderMappingFiber b w))).2 (by infer_instance))

private theorem exists_action (L : C ⟶ C) (b : C _⦋0⦌) {w x : C _⦋0⦌}
    (ev : Edge (L.app (op ⦋0⦌) w) x) :
    ∃ p : cylinderMappingFiber b w ⟶ cylinderMappingFiber (L.app (op ⦋0⦌) b) x,
      ComposesOver ((prism(𝟙 (cylinderMappingFiber b w))) ≫ L)
        (snd _ I ≫ SSet.yonedaEquiv.symm ev.edge) (prism(p)) :=
  exists_cylinder_composite _ _ (by rw [← Category.assoc, prism_start, SSet.const_comp])
    (by rw [ProductAdjointFamily.const_edge_start, ← Category.assoc, prism_end, SSet.const_comp])
    (ProductAdjointFamily.const_edge_end ev)

/-- The triangle with the supplied unit at `R x` suffices to exhibit the
actual evaluation as a pointwise counit, in the opposite mapping model. -/
theorem pointwiseCounit_of_triangle {L R : C ⟶ C} (η : AdjunctionUnitTransformation L R)
    (hu : η.IsUnit) {x : C _⦋0⦌}
    (ev : Edge (L.app (op ⦋0⦌) (R.app (op ⦋0⦌) x)) x)
    (ht : (η.component (R.app (op ⦋0⦌) x)).CompStruct (ev.map R) (Edge.id _)) :
    IsPointwiseUnit (opFunctor.map L) (y := opObjEquiv.symm (R.app (op ⦋0⦌) x)) (opEdge ev) := by
  intro z
  obtain ⟨b, rfl⟩ := opObjEquiv.symm.surjective z
  let w := R.app (op ⦋0⦌) x
  let U := cylinderMappingFiber b w
  let d := constantDiagrams U C
  obtain ⟨p, hp⟩ := exists_action L b ev
  apply (counit_iff L ev p hp).1
  apply cancel_unit R (η.component b) (η.isPointwiseUnit_component hu b) p (𝟙 U)
    (by infer_instance)
  have h := hp.whisker (𝟙 U) R
  simp only [id_whiskerRight, Category.id_comp, Category.assoc] at h
  have hP := (comp_iff (acted (𝟙 U) (L ≫ R)) ((ev.map R).map d) (acted p R)
    (acted_curry _ _) (G := snd U I ≫ SSet.yonedaEquiv.symm ev.edge ≫ R)
    (by rw [curry_constantDiagrams, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]; rfl)
    (acted_curry _ _)).1 h
  have hn := prism_naturality η (𝟙 U) η.component η.component_yoneda
  have hi : homMk (acted (𝟙 U) (𝟙 C)) = homMk (prismEdge (𝟙 U)) := by
    congr 1
  exact (comp_iff _ _ _ (constant_side U (η.component b)) (acted_curry p R)
    (prismEdge_curry (𝟙 U))).2 (by
      rw [← hP, ← Category.assoc, ← hn, Category.assoc, homMk_comp_homMk (ht.map d),
        Edge.map_id, HomotopyCategory.homMk_id]
      erw [Category.comp_id]
      exact hi)

private def Precomposes {a b x : C _⦋0⦌} (e : Edge a b)
    (r : cylinderMappingFiber b x ⟶ cylinderMappingFiber a x) : Prop :=
  ∀ {V : SSet.{u}} (p : V ⟶ cylinderMappingFiber b x),
    homMk (e.map (constantDiagrams V C)) ≫ homMk (prismEdge p) = homMk (prismEdge (p ≫ r))

private theorem exists_precomposes {a b : C _⦋0⦌} (e : Edge a b) (x : C _⦋0⦌) :
    ∃ r : cylinderMappingFiber b x ⟶ cylinderMappingFiber a x, Precomposes e r := by
  let V := cylinderMappingFiber b x
  obtain ⟨r, hr⟩ := exists_cylinder_composite (snd V I ≫ SSet.yonedaEquiv.symm e.edge)
    (prism(𝟙 V)) (ProductAdjointFamily.const_edge_start e)
    (by rw [ProductAdjointFamily.const_edge_end, prism_start]) (prism_end _)
  refine ⟨r, fun {W} p ↦ ?_⟩
  have h := hr.whisker p (𝟙 C)
  simp only [Category.comp_id] at h
  rw [← Category.assoc, whiskerRight_snd, prism_pre, Category.comp_id, prism_pre] at h
  exact (comp_iff _ _ _ (constant_side W e) (prismEdge_curry p) (prismEdge_curry _)).1 h

private theorem precomposes_cancel {a b x : C _⦋0⦌} {e : Edge a b} {f : Edge b a}
    {r : cylinderMappingFiber b x ⟶ cylinderMappingFiber a x}
    {s : cylinderMappingFiber a x ⟶ cylinderMappingFiber b x}
    (hr : Precomposes e r) (hs : Precomposes f s) (t : f.CompStruct e (Edge.id b)) :
    toKanHomotopyCategory.map r ≫ toKanHomotopyCategory.map s = 𝟙 _ := by
  let V := cylinderMappingFiber b x
  have h := hr (𝟙 V)
  rw [Category.id_comp] at h
  rw [← Functor.map_comp, ← toKanHomotopyCategory.map_id]
  apply prism_eq
  rw [← hs r, ← h, ← Category.assoc, homMk_comp_homMk (t.map (constantDiagrams V C)),
    Edge.map_id, HomotopyCategory.homMk_id, Category.id_comp]

/-- A counit transports across a natural equivalence when the two evaluations
form the specified triangle at the representing object. -/
theorem pointwiseCounit_of_equivalence {L M : C ⟶ C} (H : SSet.Homotopy L M)
    (i : ∀ a : C _⦋0⦌, Edge (L.app (op ⦋0⦌) a) (M.app (op ⦋0⦌) a))
    (hi : ∀ a, SSet.yonedaEquiv.symm (i a).edge = intervalEdge a ≫ H.h)
    (hinv : ∀ a, Nonempty (i a).InvStruct) {x w : C _⦋0⦌}
    (ev : Edge (L.app (op ⦋0⦌) w) x) (ev' : Edge (M.app (op ⦋0⦌) w) x)
    (t : (i w).CompStruct ev' ev)
    (he : IsPointwiseUnit (opFunctor.map L) (y := opObjEquiv.symm w) (opEdge ev)) :
    IsPointwiseUnit (opFunctor.map M) (y := opObjEquiv.symm w) (opEdge ev') := by
  intro z
  obtain ⟨b, rfl⟩ := opObjEquiv.symm.surjective z
  let V := cylinderMappingFiber b w
  let d := constantDiagrams V C
  obtain ⟨p, hp⟩ := exists_action L b ev
  obtain ⟨q, hq⟩ := exists_action M b ev'
  obtain ⟨j⟩ := hinv b
  obtain ⟨r, hr⟩ := exists_precomposes (i b) x
  obtain ⟨s, hs⟩ := exists_precomposes j.inv x
  have hri : IsIso (toKanHomotopyCategory.map r) :=
    ⟨_, precomposes_cancel hr hs j.invHomId, precomposes_cancel hs hr j.homInvId⟩
  have eq : toKanHomotopyCategory.map p = toKanHomotopyCategory.map (q ≫ r) := by
    apply prism_eq
    have h₁ := (comp_iff _ _ _ (acted_curry (𝟙 V) L) (constant_side V ev)
      (prismEdge_curry p)).1 hp
    have h₂ := (comp_iff _ _ _ (acted_curry (𝟙 V) M) (constant_side V ev')
      (prismEdge_curry q)).1 hq
    rw [← h₁, ← hr q, ← h₂, ← Category.assoc, ← prism_naturality H (𝟙 V) i hi,
      Category.assoc, homMk_comp_homMk (t.map d)]
  have hp' := (counit_iff L ev p hp).2 (he (opObjEquiv.symm b))
  rw [eq, Functor.map_comp] at hp'
  exact (counit_iff M ev' q hq).1 (IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map r))

end

end HigherToposTheory.WeakExponentialLimit
