module

public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter6.MappingSpaceBoundaryCriterion
import HigherToposTheory.Chapter2.SimplicialJoinPushouts
import all HigherToposTheory.Chapter2.StandardHornBoundaryJoin
import all HigherToposTheory.Chapter2.UndercategoryFiberLimits
import HigherToposTheory.Chapter4.Idempotents
import all HigherToposTheory.Chapter6.ConstantConeShapes
import all HigherToposTheory.Chapter6.MappingSpaceBoundaryCriterion

/-!
# Constant cones at truncated objects

Let `w` be a `k`-truncated object of a quasicategory `D`, and let `K` be a simplicial set with a
vertex. The constant cone at `w` is an object of the slice of `D` over the constant diagram
`K ⟶ D` at `w`. We show that this object is `(k - 1)`-truncated
(`isTruncatedObject_constantConeVertex`). When the cotensor `w ^ K` exists, the slice is equivalent
to the slice over `w ^ K`, and the statement says that the constant map `w ⟶ w ^ K` is
`(k - 1)`-truncated.

The proof fills boundaries. The restriction of slices along a monomorphism `L ⟶ K` lifts against
`∂Δ[m + 1] ⟶ Δ[m + 1]` for `m ≥ k + 1`, because a simplex attached to `L` contributes a boundary of
dimension at least `k + 3` with last vertex `w`. For `L = Δ[0]` the constant cone becomes the
identity of `w`, which is a final object.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal boundaryLastVertex)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

variable {D : SSet.{u}} [D.Quasicategory]

private theorem standardHornBoundaryJoinIso_inr_last (m n : ℕ) :
    (standardHornBoundaryJoinIso m n).hom.app (op ⦋0⦌)
      ((simplicialJoinInr (Δ[m + 1] : SSet.{u}) Δ[n]).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm (Fin.last n))) =
      SSet.stdSimplex.obj₀Equiv.symm (Fin.last (m + n + 2)) := by
  change (simplicialJoinInr _ _ ≫ (standardHornBoundaryJoinIso m n).hom).app _ _ = _
  simp only [standardHornBoundaryJoinIso, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom,
    ← Category.assoc, simplicialJoinStdIso_inr, ← CategoryTheory.Functor.map_comp]
  apply SSet.stdSimplex.ext
  intro i
  apply Fin.ext
  change ((joinLeftCofaceOrdinalIso m n).hom.toOrderHom
    ((AugmentedSimplexCategory.inr' ⦋m + 1⦌ ⦋n⦌).toOrderHom (Fin.last n))).val = m + n + 2
  rw [joinLeftCofaceOrdinalIso_val, inr_val, SimplexCategory.len_mk, Fin.val_last]
  omega

/-- Let `w` be `k`-truncated and `m ≥ k + 1`. Then the space of extensions of a simplex
`Δ[m + 1] ⟶ D` to a cone with vertex `w` is equivalent to the space of such extensions of its
boundary. -/
private theorem rlp_undercategoryFiberRestrict_boundary {k : ℤ} {w : D _⦋0⦌}
    (hw : IsTruncatedObject k w) {m : ℕ} (hm : k + 1 ≤ m) (g : (Δ[m + 1] : SSet.{u}) ⟶ D) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (simplicialUndercategoryFiberRestrict g (boundary (m + 1)).ι
        (SSet.const w : (Δ[0] : SSet.{u}) ⟶ D)) := by
  let z : (Δ[0] : SSet.{u}) ⟶ D := SSet.const w
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨r⟩
  refine ⟨fun {t s} sq ↦ ?_⟩
  let T := simplicialUndercategoryFiberHomEquiv g z _ t
  let S := simplicialUndercategoryFiberHomEquiv ((boundary (m + 1)).ι ≫ g) z _ s
  have hTS : simplicialJoinBifunctor.map (𝟙 (∂Δ[m + 1] : SSet.{u}) ×ₘ (boundary r).ι) ≫ S.val =
      simplicialJoinBifunctor.map ((boundary (m + 1)).ι ×ₘ 𝟙 (∂Δ[r] : SSet.{u})) ≫ T.val := by
    refine Eq.trans ?_
      (simplicialUndercategoryFiberHomEquiv_restrict g (boundary (m + 1)).ι rfl z t)
    rw [← fiberHomEquiv_naturality]
    exact congrArg (fun k ↦ (simplicialUndercategoryFiberHomEquiv _ z _ k).val) sq.w.symm
  -- The two cones agree on the common part, and together they form a boundary.
  let W := Subcomplex.range (simplicialJoinBifunctor.map
      ((boundary (m + 1)).ι ×ₘ 𝟙 (Δ[r] : SSet.{u}))) ⊔
    Subcomplex.range (simplicialJoinBifunctor.map (𝟙 (Δ[m + 1] : SSet.{u}) ×ₘ (boundary r).ι))
  have po := simplicialJoin_isPushout (boundary.{u} (m + 1)).ι (boundary.{u} r).ι (Q := W) rfl
  let d := po.desc S.val T.val hTS
  let I := standardHornBoundaryJoinIso.{u} m r
  let e := standardBoundaryJoinArrowIso po (Subcomplex.lift_ι _ _) (Subcomplex.lift_ι _ _)
  have hφ : e.val.hom.left ≫ (boundary (m + r + 2)).ι = W.ι ≫ I.hom := by
    have hw : e.val.hom.left ≫ (boundary (m + r + 2)).ι = W.ι ≫ e.val.hom.right :=
      Arrow.w e.val.hom
    rw [hw, e.property]
  let v : (Δ[r] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (Fin.last r)
  let i := W.lift (simplicialJoinBifunctor.map ((boundary (m + 1)).ι ×ₘ 𝟙 (Δ[r] : SSet.{u})))
    le_sup_left
  have hv : e.val.inv.left.app (op ⦋0⦌) (boundaryLastVertex (m + r + 1)) =
      i.app (op ⦋0⦌) ((simplicialJoinInr (∂Δ[m + 1] : SSet.{u}) (Δ[r] : SSet.{u})).app
        (op ⦋0⦌) v) := by
    apply injective_of_mono ((W.ι ≫ I.hom).app (op ⦋0⦌))
    have hinr : simplicialJoinInr (∂Δ[m + 1] : SSet.{u}) (Δ[r] : SSet.{u}) ≫ i ≫ W.ι ≫ I.hom =
        simplicialJoinInr (Δ[m + 1] : SSet.{u}) Δ[r] ≫ I.hom := by
      rw [← Category.assoc i, Subcomplex.lift_ι, ← Category.assoc, simplicialJoinInr_naturality,
        Category.id_comp]
    have hbd : e.val.inv.left ≫ W.ι ≫ I.hom = (boundary (m + r + 2)).ι := by
      rw [← hφ, ← Category.assoc, Arrow.inv_hom_id_left, Category.id_comp]
    have h₁ := ConcreteCategory.congr_hom (congr_app hbd (op ⦋0⦌)) (boundaryLastVertex (m + r + 1))
    have h₂ := ConcreteCategory.congr_hom (congr_app hinr (op ⦋0⦌)) v
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h₁ h₂ ⊢
    rw [h₁, h₂, standardHornBoundaryJoinIso_inr_last]
    rfl
  have hid : i ≫ d = S.val := po.inl_desc _ _ _
  have hx : (e.val.inv.left ≫ d).app (op ⦋0⦌) (boundaryLastVertex (m + r + 1)) = w := by
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hv, ← ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← NatTrans.comp_app, hid,
      S.property.2.trans (SSet.comp_const _ _)]
    simp
  obtain ⟨G, hG⟩ := isTruncatedObject_iff_exists_boundary_extension.1 hw (m + r + 1)
    (by push_cast; omega) (e.val.inv.left ≫ d) hx
  have hG' : W.ι ≫ I.hom ≫ G = d := by
    rw [← Category.assoc, ← hφ, Category.assoc, hG, ← Category.assoc, Arrow.hom_inv_id_left]
    exact Category.id_comp d
  have h₁ : simplicialJoinBifunctor.map ((boundary (m + 1)).ι ×ₘ 𝟙 (Δ[r] : SSet.{u})) ≫
      I.hom ≫ G = S.val := by
    rw [← hid, ← hG', ← Category.assoc i, Subcomplex.lift_ι]
  have h₂ : simplicialJoinBifunctor.map (𝟙 (Δ[m + 1] : SSet.{u}) ×ₘ (boundary r).ι) ≫
      I.hom ≫ G = T.val := by
    rw [← po.inr_desc S.val T.val hTS]
    refine Eq.trans ?_ (congrArg (_ ≫ ·) hG')
    rw [← Category.assoc _ W.ι, Subcomplex.lift_ι]
  let G' := (simplicialUndercategoryFiberHomEquiv g z (Δ[r] : SSet.{u})).symm ⟨I.hom ≫ G, by
      refine Eq.trans ?_ ((congrArg (simplicialJoinInl _ _ ≫ ·) h₂).trans T.property.1)
      rw [← Category.assoc (simplicialJoinInl _ _) (simplicialJoinBifunctor.map _),
        simplicialJoinInl_naturality, Category.id_comp], by
      refine Eq.trans ?_ ((congrArg (simplicialJoinInr _ _ ≫ ·) h₁).trans S.property.2)
      rw [← Category.assoc (simplicialJoinInr _ _) (simplicialJoinBifunctor.map _),
        simplicialJoinInr_naturality, Category.id_comp]⟩
  refine ⟨⟨G', ?_, ?_⟩⟩
  · apply (simplicialUndercategoryFiberHomEquiv g z _).injective
    apply Subtype.ext
    rw [fiberHomEquiv_naturality, Equiv.apply_symm_apply]
    exact h₂
  · apply (simplicialUndercategoryFiberHomEquiv ((boundary (m + 1)).ι ≫ g) z _).injective
    apply Subtype.ext
    refine (simplicialUndercategoryFiberHomEquiv_restrict g (boundary (m + 1)).ι rfl z G').trans ?_
    rw [Equiv.apply_symm_apply]
    exact h₁

/-- Let `w` be `k`-truncated and `m ≥ k + 1`. For a monomorphism `i : L ⟶ K`, the restriction from
the slice over the constant diagram `K ⟶ D` at `w` to the slice over the constant diagram `L ⟶ D`
lifts against `∂Δ[m + 1] ⟶ Δ[m + 1]`. -/
theorem hasLiftingProperty_boundary_overcategoryRestrict_const {k : ℤ} {w : D _⦋0⦌}
    (hw : IsTruncatedObject k w) {m : ℕ} (hm : k + 1 ≤ m) {L K : SSet.{u}} (i : L ⟶ K) [Mono i]
    (hi : i ≫ (SSet.const w : K ⟶ D) = SSet.const w) :
    HasLiftingProperty (boundary (m + 1)).ι (simplicialOvercategoryRestrict i hi) := by
  let z : (Δ[0] : SSet.{u}) ⟶ D := SSet.const w
  refine ⟨fun {t s} sq ↦ ?_⟩
  let S := simplicialOvercategoryHomEquiv (SSet.const w : L ⟶ D) _ s
  let T := simplicialOvercategoryHomEquiv (SSet.const w : K ⟶ D) _ t
  let g : (Δ[m + 1] : SSet.{u}) ⟶ D := simplicialJoinInl _ _ ≫ S.val
  have hTS : simplicialJoinBifunctor.map (𝟙 (∂Δ[m + 1] : SSet.{u}) ×ₘ i) ≫ T.val =
      simplicialJoinBifunctor.map ((boundary (m + 1)).ι ×ₘ 𝟙 L) ≫ S.val := by
    rw [← simplicialOvercategoryHomEquiv_restrict i hi, ← simplicialOvercategoryHomEquiv_naturality]
    exact congrArg (fun k ↦ (simplicialOvercategoryHomEquiv _ _ k).val) sq.w
  have hT : simplicialJoinInl (∂Δ[m + 1] : SSet.{u}) K ≫ T.val = (boundary (m + 1)).ι ≫ g := by
    have h := congrArg (simplicialJoinInl (∂Δ[m + 1] : SSet.{u}) L ≫ ·) hTS
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, ← Category.assoc,
      simplicialJoinInl_naturality, Category.assoc] at h
    exact h
  let s' := (simplicialUndercategoryFiberHomEquiv g z L).symm
    ⟨S.val, rfl, S.property.trans (SSet.comp_const _ _).symm⟩
  let t' := (simplicialUndercategoryFiberHomEquiv ((boundary (m + 1)).ι ≫ g) z K).symm
    ⟨T.val, hT, T.property.trans (SSet.comp_const _ _).symm⟩
  have sq' : CommSq s' i (simplicialUndercategoryFiberRestrict g (boundary (m + 1)).ι z) t' := by
    refine ⟨?_⟩
    apply (simplicialUndercategoryFiberHomEquiv ((boundary (m + 1)).ι ≫ g) z _).injective
    apply Subtype.ext
    refine (simplicialUndercategoryFiberHomEquiv_restrict g (boundary (m + 1)).ι rfl z s').trans ?_
    rw [fiberHomEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hTS.symm
  have := rlp_undercategoryFiberRestrict_boundary hw hm g i
    (MorphismProperty.monomorphisms.infer_property i)
  let G := simplicialUndercategoryFiberHomEquiv g z K sq'.lift
  have hG₁ : simplicialJoinBifunctor.map (𝟙 (Δ[m + 1] : SSet.{u}) ×ₘ i) ≫ G.val = S.val := by
    rw [← fiberHomEquiv_naturality]
    refine (congrArg (fun k ↦ (simplicialUndercategoryFiberHomEquiv g z _ k).val)
      sq'.fac_left).trans ?_
    rw [Equiv.apply_symm_apply]
  have hG₂ : simplicialJoinBifunctor.map ((boundary (m + 1)).ι ×ₘ 𝟙 K) ≫ G.val = T.val := by
    refine (simplicialUndercategoryFiberHomEquiv_restrict g (boundary (m + 1)).ι rfl z
      sq'.lift).symm.trans ?_
    refine (congrArg (fun k ↦ (simplicialUndercategoryFiberHomEquiv _ z _ k).val)
      sq'.fac_right).trans ?_
    rw [Equiv.apply_symm_apply]
  refine ⟨⟨(simplicialOvercategoryHomEquiv (SSet.const w : K ⟶ D) _).symm
    ⟨G.val, G.property.2.trans (SSet.comp_const _ _)⟩, ?_, ?_⟩⟩
  · apply (simplicialOvercategoryHomEquiv _ _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
    exact hG₂
  · apply (simplicialOvercategoryHomEquiv _ _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_restrict, Equiv.apply_symm_apply]
    exact hG₁

/-- **Constant cones at truncated objects.** Let `w` be a `k`-truncated object of `D` and let `K` be
a simplicial set with a vertex. Then the constant cone at `w` is a `(k - 1)`-truncated object of the
slice of `D` over the constant diagram `K ⟶ D` at `w`. -/
theorem isTruncatedObject_constantConeVertex {k : ℤ} {w : D _⦋0⦌} (hw : IsTruncatedObject k w)
    {K : SSet.{u}} (v : K _⦋0⦌) :
    IsTruncatedObject (C := simplicialOvercategory (SSet.const w : K ⟶ D)) (k - 1)
      (constantConeVertex K w) := by
  let : (simplicialOvercategory (SSet.const w : K ⟶ D)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let E := simplicialOvercategory (SSet.const w : (Δ[0] : SSet.{u}) ⟶ D)
  let : E.Quasicategory := quasicategory_simplicialOvercategory _
  have hi : (SSet.const v : (Δ[0] : SSet.{u}) ⟶ K) ≫ (SSet.const w : K ⟶ D) = SSet.const w :=
    SSet.comp_const _ _
  have : Mono (SSet.const v : (Δ[0] : SSet.{u}) ⟶ K) := stdSimplex.isTerminalObj₀.mono_from _
  let R := simplicialOvercategoryRestrict (SSet.const v : (Δ[0] : SSet.{u}) ⟶ K) hi
  have hR : R.app (op ⦋0⦌) (constantConeVertex K w) = constantConeVertex (Δ[0] : SSet.{u}) w := by
    apply (simplicialOvercategoryVertexEquiv _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
      constantConeVertex, constantConeVertex, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      SSet.comp_const]
  have hfin : IsFinal E (constantConeVertex (Δ[0] : SSet.{u}) w) :=
    isFinal_coneVertex_of_eq (isLimitDiagram_const_of_isWeaklyContractible
      (isWeaklyContractible_stdSimplex ⦋0⦌) w) (SSet.comp_const _ _)
  refine isTruncatedObject_iff_exists_boundary_extension.2 fun m hm f hf ↦ ?_
  obtain ⟨g, hg⟩ := hfin m (f ≫ R) (by
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hf, hR])
  have := hasLiftingProperty_boundary_overcategoryRestrict_const hw (m := m) (by omega)
    (SSet.const v : (Δ[0] : SSet.{u}) ⟶ K) hi
  have sq : CommSq f (boundary (m + 1)).ι R g := ⟨hg.symm⟩
  exact ⟨sq.lift, sq.fac_left⟩

end

end HigherToposTheory
