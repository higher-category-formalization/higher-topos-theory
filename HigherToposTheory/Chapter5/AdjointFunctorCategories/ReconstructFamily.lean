module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.HigherMateGate

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory CartesianMonoidalCategory AugmentedSimplexCategory MonoidalCategory
open Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (twistedArrowOrdinal)
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private abbrev I := (Δ[1] : SSet.{u})

private def rawTwistedSimplex {K : SSet.{u}} {d : SimplexCategory}
    (x : (T K).obj (op d)) : stdSimplex.obj (twistedArrowOrdinal.obj d) ⟶ K :=
  SSet.yonedaEquiv.symm (SSet.opObjEquiv x)

private def universalTwistedSimplex (d : SimplexCategory) :
    (T (stdSimplex.obj (twistedArrowOrdinal.obj d) : SSet.{u})).obj (op d) :=
  SSet.opObjEquiv.symm
    (SSet.yonedaEquiv (n := twistedArrowOrdinal.obj d) (𝟙 (stdSimplex.obj (twistedArrowOrdinal.obj d))))

private theorem rawTwistedSimplex_naturality {K : SSet.{u}} {d e : SimplexCategory}
    (f : e ⟶ d) (x : (T K).obj (op d)) :
    rawTwistedSimplex ((T K).map f.op x) =
      stdSimplex.map (twistedArrowOrdinal.map (SimplexCategory.rev.map f)) ≫ rawTwistedSimplex x := by
  apply SSet.yonedaEquiv.injective
  rw [← SSet.yonedaEquiv_naturality]
  simp only [rawTwistedSimplex, Equiv.apply_symm_apply]
  rfl

private theorem universalTwistedSimplex_naturality {d e : SimplexCategory} (f : e ⟶ d) :
    (T _).map f.op (universalTwistedSimplex.{u} d) =
      (Tmap (stdSimplex.map (twistedArrowOrdinal.map (SimplexCategory.rev.map f)))).app _
        (universalTwistedSimplex e) := by
  apply SSet.opObjEquiv.injective
  let θ := twistedArrowOrdinal.map (SimplexCategory.rev.map f)
  change (stdSimplex.obj (twistedArrowOrdinal.obj d)).map θ.op
      (SSet.yonedaEquiv (n := twistedArrowOrdinal.obj d) (𝟙 _)) =
    (stdSimplex.map θ).app (op (twistedArrowOrdinal.obj e))
      (SSet.yonedaEquiv (n := twistedArrowOrdinal.obj e) (𝟙 _))
  have h₁ := SSet.yonedaEquiv_naturality θ (𝟙 (stdSimplex.obj (twistedArrowOrdinal.obj d)))
  have h₂ := SSet.yonedaEquiv_comp (𝟙 (stdSimplex.obj (twistedArrowOrdinal.obj e)))
    (stdSimplex.map θ)
  have h₃ : stdSimplex.{u}.map θ ≫ 𝟙 _ = 𝟙 _ ≫ stdSimplex.map θ :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  exact h₁.trans ((congrArg SSet.yonedaEquiv h₃).trans h₂)

private theorem Tmap_rawTwistedSimplex {K : SSet.{u}} {d : SimplexCategory}
    (x : (T K).obj (op d)) :
    (Tmap (rawTwistedSimplex x)).app _ (universalTwistedSimplex d) = x := by
  apply SSet.opObjEquiv.injective
  change (rawTwistedSimplex x).app (op (twistedArrowOrdinal.obj d))
    (SSet.yonedaEquiv (n := twistedArrowOrdinal.obj d) (𝟙 _)) = SSet.opObjEquiv x
  rw [← SSet.yonedaEquiv_comp, Category.id_comp, rawTwistedSimplex, Equiv.apply_symm_apply]
  rfl

variable {C D K : SSet.{u}} [C.Quasicategory]

/-- Assemble the actual unit cylinder from a paired diagram on an arbitrary
simplicial parameter. Every twisted simplex is evaluated on its original
edgewise-subdivision simplex in the parameter. -/
def pairedCylinder (a : K ⟶ Paired C D) : (C ⊗ T K) ⊗ I ⟶ C where
  app d := TypeCat.ofHom fun z ↦
    (a.app _ (SSet.opObjEquiv z.1.2)).val.unitFamily.h.app d
      ((z.1.1, universalTwistedSimplex d.unop), z.2)
  naturality := by
    rintro ⟨d⟩ ⟨e⟩ f
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨c, x⟩, v⟩
    let θ := twistedArrowOrdinal.map (SimplexCategory.rev.map f.unop)
    let q := (a.app _ (SSet.opObjEquiv x)).val
    let z := ((c, universalTwistedSimplex.{u} d), v)
    have hA := a.naturality_apply θ.op (SSet.opObjEquiv x)
    change a.app _ (SSet.opObjEquiv ((T K).map f x)) =
      (Paired C D).map θ.op (a.app _ (SSet.opObjEquiv x)) at hA
    change (a.app _ (SSet.opObjEquiv ((T K).map f x))).val.unitFamily.h.app (op e)
      ((C.map f c, universalTwistedSimplex e), I.map f v) =
      C.map f (q.unitFamily.h.app (op d) z)
    rw [hA]
    change (((C ◁ Tmap (stdSimplex.map θ)) ▷ I) ≫ q.unitFamily.h).app (op e)
        ((C.map f c, universalTwistedSimplex e), I.map f v) =
      C.map f (q.unitFamily.h.app (op d) z)
    rw [← q.unitFamily.h.naturality_apply f z]
    change q.unitFamily.h.app (op e)
      ((C.map f c, (Tmap (stdSimplex.map θ)).app _ (universalTwistedSimplex e)), I.map f v) =
      q.unitFamily.h.app (op e) ((C.map f c, (T _).map f (universalTwistedSimplex d)), I.map f v)
    have h := universalTwistedSimplex_naturality.{u} f.unop
    dsimp only [unop_op] at h
    rw [Quiver.Hom.op_unop] at h
    erw [h]

theorem pairedCylinder_source (a : K ⟶ Paired C D) :
    IntervalCorrespondence.intervalFace (C ⊗ T K) 0 ≫ pairedCylinder a = fst C (T K) := by
  apply SSet.hom_ext
  rintro ⟨d⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨c,x⟩
  exact congrArg (fun k : C ⊗ _ ⟶ C ↦ k.app (op d) (c, universalTwistedSimplex d))
    (a.app _ (SSet.opObjEquiv x)).val.unitFamily.h₀


theorem pairedCylinder_target (a : K ⟶ Paired C D) :
    IntervalCorrespondence.intervalFace (C ⊗ T K) 1 ≫ pairedCylinder a =
      composite (a ≫ leftEndpoint C D) (a ≫ rightEndpoint C D) := by
  apply SSet.hom_ext
  rintro ⟨d⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨c, x⟩
  let b := rawTwistedSimplex x
  let q := a.app _ (SSet.opObjEquiv x)
  have hq : SSet.yonedaEquiv (b ≫ a) = q := by
    rw [SSet.yonedaEquiv_comp]
    change a.app _ (SSet.yonedaEquiv (rawTwistedSimplex x)) = q
    rw [rawTwistedSimplex, Equiv.apply_symm_apply]
    rfl
  have hl : q.val.left = b ≫ a ≫ leftEndpoint C D := by
    apply SSet.yonedaEquiv.injective
    rw [← leftEndpoint_app_yoneda q, Equiv.apply_symm_apply, ← Category.assoc,
      SSet.yonedaEquiv_comp]
    exact congrArg (fun z : (Paired C D).obj (op (twistedArrowOrdinal.obj d)) ↦ (leftEndpoint C D).app _ z) hq.symm
  have hr : q.val.right = b ≫ a ≫ rightEndpoint C D := by
    apply SSet.yonedaEquiv.injective
    rw [← rightEndpoint_app_yoneda q, Equiv.apply_symm_apply, ← Category.assoc,
      SSet.yonedaEquiv_comp]
    exact congrArg (fun z : (Paired C D).obj (op (twistedArrowOrdinal.obj d)) ↦
      (rightEndpoint C D).app _ z) hq.symm
  have hc := congrArg₂ (fun l r ↦ composite l r) hl hr
  have ht := q.val.unitFamily.h₁.trans
    (hc.trans (composite_naturality (a ≫ leftEndpoint C D) (a ≫ rightEndpoint C D) b))
  have h := congrArg (fun k : C ⊗ _ ⟶ C ↦ k.app (op d) (c, universalTwistedSimplex d)) ht
  refine h.trans ?_
  change (composite _ _).app _ (c, (Tmap b).app _ (universalTwistedSimplex d)) = _
  rw [Tmap_rawTwistedSimplex]

/-- Recover the family from its map to the actual paired simplicial set. -/
def familyOfPairedMap (a : K ⟶ Paired C D) : Families C D K where
  left := a ≫ leftEndpoint C D
  right := a ≫ rightEndpoint C D
  unitFamily :=
    { h := pairedCylinder a
      h₀ := pairedCylinder_source a
      h₁ := pairedCylinder_target a
      rel := by
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        rintro ⟨⟨_, h⟩, _⟩
        exact False.elim h }

theorem familyOfPairedMap_restrict {L : SSet.{u}} (j : L ⟶ K) (a : K ⟶ Paired C D) :
    (familyOfPairedMap a).restrict j = familyOfPairedMap (j ≫ a) := by
  apply Families.ext_of_maps
  · exact (Category.assoc j a (leftEndpoint C D)).symm
  · exact (Category.assoc j a (rightEndpoint C D)).symm
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨c, x⟩, v⟩
    rfl


theorem familyOfPairedMap_yoneda {n : SimplexCategory} (q : (Paired C D).obj (op n)) :
    familyOfPairedMap (SSet.yonedaEquiv.symm q) = q.val := by
  apply Families.ext_of_maps
  · change SSet.yonedaEquiv.symm q ≫ leftEndpoint C D = q.val.left
    rw [← leftEndpoint_app_yoneda q]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · change SSet.yonedaEquiv.symm q ≫ rightEndpoint C D = q.val.right
    rw [← rightEndpoint_app_yoneda q]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · apply SSet.hom_ext
    rintro ⟨d⟩
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨c, x⟩, v⟩
    let b := rawTwistedSimplex x
    have hq : (SSet.yonedaEquiv.symm q).app _ (SSet.opObjEquiv x) =
      (Paired C D).map (stdSimplex.objEquiv (SSet.opObjEquiv x)).op q :=
      SSet.yonedaEquiv_symm_app q _
    change ((SSet.yonedaEquiv.symm q).app _ (SSet.opObjEquiv x)).val.unitFamily.h.app _
      ((c, universalTwistedSimplex d), v) = _
    rw [hq]
    change q.val.unitFamily.h.app _ ((c, (Tmap b).app _ (universalTwistedSimplex d)), v) = _
    rw [Tmap_rawTwistedSimplex]

theorem familyOfPairedMap_face {n : SimplexCategory}
    (a : K ⟶ Paired C D) (i : stdSimplex.obj n ⟶ K) :
    (familyOfPairedMap a).restrict i = (SSet.yonedaEquiv (i ≫ a)).val := by
  rw [familyOfPairedMap_restrict]
  exact (Equiv.symm_apply_apply SSet.yonedaEquiv (i ≫ a)) ▸
    familyOfPairedMap_yoneda (SSet.yonedaEquiv (i ≫ a))


/-- Pointwise universality is detected by any parameter map surjective on
vertices. This applies to the boundary inclusion in positive dimensions. -/
theorem pointwiseUnit_of_restrict_surjective {L : SSet.{u}} (q : Families C D K)
    (j : L ⟶ K) (hj : Function.Surjective (j.app (op ⦋0⦌)))
    (h : (q.restrict j).IsPointwiseUnit) : q.IsPointwiseUnit := by
  intro x
  obtain ⟨y, hy⟩ := hj (SSet.yonedaEquiv x)
  let b := SSet.yonedaEquiv.symm y
  have hb : b ≫ j = x := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, show SSet.yonedaEquiv b = y from Equiv.apply_symm_apply _ _, hy]
  have hB := h b
  change IsUniversalUnit (leftAt (j ≫ q.left) b) (rightAt (j ≫ q.right) b)
    ((q.restrict j).unit b).h at hB
  rw [Families.unit_restrict_h, leftAt_comp, rightAt_comp, hb] at hB
  exact hB

theorem familyOfPairedMap_isPointwiseUnit (a : K ⟶ Paired C D) :
    (familyOfPairedMap a).IsPointwiseUnit := by
  intro x
  have h : ((familyOfPairedMap a).restrict x).IsPointwiseUnit := by
    rw [familyOfPairedMap_face a x]
    exact (SSet.yonedaEquiv (x ≫ a)).property
  have hx := h (𝟙 (Δ[0] : SSet.{u}))
  change IsUniversalUnit (leftAt (x ≫ _) (𝟙 _)) (rightAt (x ≫ _) (𝟙 _))
    (((familyOfPairedMap a).restrict x).unit (𝟙 _)).h at hx
  rw [Families.unit_restrict_h, leftAt_comp, rightAt_comp, Category.id_comp] at hx
  exact hx

end HigherToposTheory.AdjointFunctorCategories
