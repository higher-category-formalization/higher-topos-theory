module

public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter4.CofinalComposition
public import HigherToposTheory.Chapter4.Idempotents

import HigherToposTheory.Chapter1.SimplicialJoinAssociativity
import HigherToposTheory.Chapter2.StrongInitiality
import HigherToposTheory.Chapter2.TrivialKanSimplexLifts
import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.OvercategoryOpposite

/-!
# Coproducts and colimits over disjoint unions

[HTT §4.4.1, Proposition 4.4.1.1, printed pp. 293–294](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=311)
(April 9, 2017) describes coproducts in an ∞-category and proves that a colimit indexed by a
disjoint union `∐_{α ∈ A} K_α` decomposes into individual colimits `X_α = colim(p_α)` followed by
a coproduct `∐_{α ∈ A} X_α`.

* **Discrete simplicial sets and coproducts (§4.4.1).** Following p. 293, a set `A : Type u` is
  identified with the constant simplicial set `nerve (Discrete A)`, which is canonically isomorphic
  to the coproduct `∐ (fun _ : A ↦ Δ[0])` (`discreteNerveIsoCoproduct`). A family `X : A → C _⦋0⦌`
  of objects induces `discreteDiagram X : nerve (Discrete A) ⟶ C`; a coproduct of `{X_α}` is a
  colimit of `discreteDiagram X` (`IsCoproduct`, `IsCoproductDiagram`), and dually a product is a
  limit (`IsProduct`, `IsProductDiagram`).
* **Undercategory fiber-product decomposition over coproducts.** Using
  `simplicialJoinUnderRight_preservesColimitsOfShape`, probes `T ⟶ C_{(∐ B)/}` correspond naturally
  to a base probe `T ⟶ C` together with compatible probes `T ⟶ C_{B_α /}` over `C`
  (`simplicialUndercategoryCoproductHomEquiv`), uniformly for all `A : Type u` (including empty `A`).
  Consequently, a coproduct of maps inducing trivial Kan fibrations on undercategories induces a
  trivial Kan fibration on undercategories
  (`trivialKanFibrations_simplicialUndercategoryRestrict_sigmaMap`).
  Arbitrary coproducts of right anodyne morphisms are right anodyne (`isRightAnodyne_sigmaMap`),
  so the cone-point inclusion `nerve (Discrete A) ⟶ ∐ (K_α ⋆ Δ⁰)` induces a trivial Kan fibration
  on undercategories (`isRightAnodyne_coproductConePoints`).
* **HTT Proposition 4.4.1.1.** Given a quasicategory `C`, a family `p_α : K_α ⟶ C`, and colimit
  diagrams `pBar_α : K_α ⋆ Δ⁰ ⟶ C` extending `p_α` with cone objects `X_α`, we obtain a span of
  trivial Kan fibrations over `C`:
  `C_{(∐ p_α)/} ←φ— C_{(∐ pBar_α)/} —ψ→ C_{X/}`
  (`trivialKanFibrations_coproductColimitLeftMap`, `trivialKanFibrations_coproductColimitRightMap`),
  yielding both the existence equivalence (`exists_isInfinityColimit_sigma_iff`,
  `exists_isInfinityColimit_sigma_of_colimits_iff`) and the exact object-level identification of
  colimits of `∐ p_α` with coproducts of `{X_α}`
  (`isInfinityColimit_coproductColimitSpan_iff`, `exists_isInfinityColimit_sigma_with_vertex_iff`,
  `exists_isInfinityColimit_sigma_with_vertex_of_colimits_iff`).
* **Dual (product decomposition of limits over disjoint unions).** Passing to the opposite
  quasicategory `C.op` via `coproductOpIso` and `discreteNerveOpIso` yields the dual existence
  and object-level identification theorems for limits over disjoint unions and products
  (`exists_isInfinityLimit_sigma_iff`, `exists_isInfinityLimit_sigma_with_vertex_iff`).
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
  (IsInitial IsFinal isInitial_iff_boundary boundaryFirstVertex
   rightFibrations simplicialJoinOpIso simplicialJoinOpIso_inl simplicialJoinOpIso_inr
   stdSimplex_opIso_inv_naturality)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-- Every vertex of the target of a trivial Kan fibration has a preimage. -/
theorem trivialKanFibrations_surjective_zero {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : trivialKanFibrations f) (y : Y _⦋0⦌) :
    ∃ x : X _⦋0⦌, f.app (op ⦋0⦌) x = y :=
  trivialKanFibrations_surjective_app hf (op ⦋0⦌) y

/-! ### Private undercategory, initiality, and opposite-duality infrastructure -/

private theorem trivialKanFibrations_arrow_iso {X₁ Y₁ X₂ Y₂ : SSet.{u}}
    {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂} (eX : X₁ ≅ X₂) (eY : Y₁ ≅ Y₂)
    (hsq : f ≫ eY.hom = eX.hom ≫ g) (hf : trivialKanFibrations f) :
    trivialKanFibrations g := by
  have h : g = eX.inv ≫ f ≫ eY.hom := by
    rw [hsq, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [h]
  have h1 : trivialKanFibrations eX.inv :=
    MorphismProperty.of_isIso (P := trivialKanFibrations) eX.inv
  have h2 : trivialKanFibrations eY.hom :=
    MorphismProperty.of_isIso (P := trivialKanFibrations) eY.hom
  exact trivialKanFibrations.comp_mem _ _ h1 (trivialKanFibrations.comp_mem _ _ hf h2)

private theorem isInitial_iff_of_trivialKanFibrations_aux {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : trivialKanFibrations f) (x : X _⦋0⦌) :
    IsInitial X x ↔ IsInitial Y (f.app (op ⦋0⦌) x) := by
  have hrlp : (monomorphisms SSet.{u}).rlp f := by
    rw [SSet.rlp_monomorphisms]
    exact hf
  constructor
  · intro hx
    apply isInitial_iff_boundary.2
    intro n g hg
    let v₀ : (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}) := SSet.const (boundaryFirstVertex n)
    have : Mono v₀ := by
      rw [NatTrans.mono_iff_mono_app]
      intro d
      rw [mono_iff_injective]
      intro a b _
      apply stdSimplex.ext
      intro k
      exact Subsingleton.elim (α := Fin 1) _ _
    have sq : CommSq (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) v₀ f g := ⟨by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
        SSet.yonedaEquiv_const]
      exact hg.symm⟩
    have : HasLiftingProperty v₀ f := hrlp v₀ (monomorphisms.infer_property v₀)
    have hg'0 : sq.lift.app (op ⦋0⦌) (boundaryFirstVertex n) = x := by
      have h := congrArg SSet.yonedaEquiv sq.fac_left
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
      exact h
    obtain ⟨h, hh⟩ := (isInitial_iff_boundary.1 hx) n sq.lift hg'0
    exact ⟨h ≫ f, by rw [← Category.assoc, hh, sq.fac_right]⟩
  · intro hy
    apply isInitial_iff_boundary.2
    intro n g hg
    have hg' : (g ≫ f).app (op ⦋0⦌) (boundaryFirstVertex n) = f.app (op ⦋0⦌) x :=
      congrArg (f.app (op ⦋0⦌)) hg
    obtain ⟨h, hh⟩ := (isInitial_iff_boundary.1 hy) n (g ≫ f) hg'
    have sq : CommSq g (boundary (n + 1)).ι f h := ⟨hh.symm⟩
    have : HasLiftingProperty (boundary (n + 1)).ι f :=
      hrlp _ (monomorphisms.infer_property _)
    exact ⟨sq.lift, sq.fac_left⟩

private theorem const_vertexEquiv_symm_homEquiv {K C : SSet.{u}}
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    (simplicialUndercategoryHomEquiv (simplicialJoinInl K Δ[0] ≫ f) Δ[0]
      (SSet.const ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ f)).symm
        ⟨f, rfl⟩))).val = f := by
  have hcf_eq :
      (SSet.const ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ f)).symm
        ⟨f, rfl⟩) :
        (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (simplicialJoinInl K Δ[0] ≫ f)) =
        (simplicialUndercategoryHomEquiv (simplicialJoinInl K Δ[0] ≫ f) Δ[0]).symm ⟨f, rfl⟩ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    exact simplicialUndercategoryVertexEquiv_symm_apply _ ⟨f, rfl⟩
  rw [hcf_eq, Equiv.apply_symm_apply]

private def simplicialUndercategoryJoinPointHomEquiv {K C : SSet.{u}}
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (T : SSet.{u}) :
    (T ⟶ simplicialUndercategory f) ≃
      (T ⟶ simplicialUndercategory
        (SSet.const ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ f)).symm
          ⟨f, rfl⟩) :
          (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (simplicialJoinInl K Δ[0] ≫ f))) :=
  let p := simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ f
  let cf : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory p :=
    SSet.const ((simplicialUndercategoryVertexEquiv p).symm ⟨f, rfl⟩)
  have hcf : (simplicialUndercategoryHomEquiv p Δ[0] cf).val = f :=
    const_vertexEquiv_symm_homEquiv f
  (simplicialUndercategoryHomEquiv f T).trans
    { toFun := fun ⟨g, hg⟩ ↦
        let g' : simplicialJoin K (simplicialJoin (Δ[0] : SSet.{u}) T) ⟶ C :=
          (simplicialJoinAssocIso K Δ[0] T).inv ≫ g
        have hg'_K : simplicialJoinInl K (simplicialJoin Δ[0] T) ≫ g' = p := by
          dsimp only [g', p]
          rw [← Category.assoc, inl_simplicialJoinAssocIso_inv, Category.assoc, hg]
        let m : simplicialJoin Δ[0] T ⟶ simplicialUndercategory p :=
          (simplicialUndercategoryHomEquiv p (simplicialJoin Δ[0] T)).symm ⟨g', hg'_K⟩
        have hm : simplicialJoinInl Δ[0] T ≫ m = cf := by
          apply (simplicialUndercategoryHomEquiv p Δ[0]).injective
          apply Subtype.ext
          rw [simplicialUndercategoryHomEquiv_naturality]
          dsimp only [m]
          rw [Equiv.apply_symm_apply, hcf]
          dsimp only [g']
          rw [← Category.assoc, ← inl_simplicialJoinAssocIso_hom, Category.assoc, Category.assoc,
            Iso.hom_inv_id_assoc, hg]
        (simplicialUndercategoryHomEquiv cf T).symm ⟨m, hm⟩
      invFun := fun u ↦
        let m := (simplicialUndercategoryHomEquiv cf T u).val
        let g' := (simplicialUndercategoryHomEquiv p (simplicialJoin Δ[0] T) m).val
        ⟨(simplicialJoinAssocIso K Δ[0] T).hom ≫ g', by
          rw [← Category.assoc, inl_simplicialJoinAssocIso_hom]
          have h1 := simplicialUndercategoryHomEquiv_naturality p (simplicialJoinInl Δ[0] T) m
          rw [(simplicialUndercategoryHomEquiv cf T u).property, hcf] at h1
          exact h1.symm⟩
      left_inv := fun ⟨g, _⟩ ↦ by
        apply Subtype.ext
        simp only [Equiv.apply_symm_apply, Iso.hom_inv_id_assoc]
      right_inv := fun u ↦ by
        apply (simplicialUndercategoryHomEquiv cf T).injective
        apply Subtype.ext
        rw [Equiv.apply_symm_apply]
        apply (simplicialUndercategoryHomEquiv p (simplicialJoin Δ[0] T)).injective
        apply Subtype.ext
        rw [Equiv.apply_symm_apply]
        simp only [Iso.inv_hom_id_assoc] }

private theorem simplicialUndercategoryJoinPointHomEquiv_apply {K C : SSet.{u}}
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) {T : SSet.{u}}
    (x : T ⟶ simplicialUndercategory f) :
    (simplicialUndercategoryHomEquiv
        (SSet.const ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ f)).symm
          ⟨f, rfl⟩) :
          (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (simplicialJoinInl K Δ[0] ≫ f))
        T (simplicialUndercategoryJoinPointHomEquiv f T x)).val =
      (simplicialUndercategoryHomEquiv (simplicialJoinInl K Δ[0] ≫ f) (simplicialJoin Δ[0] T)).symm
        ⟨(simplicialJoinAssocIso K Δ[0] T).inv ≫ (simplicialUndercategoryHomEquiv f T x).val, by
          rw [← Category.assoc, inl_simplicialJoinAssocIso_inv, Category.assoc,
            (simplicialUndercategoryHomEquiv f T x).property]⟩ := by
  dsimp only [simplicialUndercategoryJoinPointHomEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
  rw [Equiv.apply_symm_apply]

private theorem simplicialUndercategoryJoinPointHomEquiv_naturality {K C : SSet.{u}}
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) {T₁ T₂ : SSet.{u}} (α : T₂ ⟶ T₁)
    (x : T₁ ⟶ simplicialUndercategory f) :
    simplicialUndercategoryJoinPointHomEquiv f T₂ (α ≫ x) =
      α ≫ simplicialUndercategoryJoinPointHomEquiv f T₁ x := by
  let p := simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ f
  let cf : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory p :=
    SSet.const ((simplicialUndercategoryVertexEquiv p).symm ⟨f, rfl⟩)
  apply (simplicialUndercategoryHomEquiv cf T₂).injective
  apply Subtype.ext
  rw [simplicialUndercategoryHomEquiv_naturality,
    simplicialUndercategoryJoinPointHomEquiv_apply,
    simplicialUndercategoryJoinPointHomEquiv_apply]
  apply (simplicialUndercategoryHomEquiv p (simplicialJoin Δ[0] T₂)).injective
  apply Subtype.ext
  dsimp only [p]
  rw [Equiv.apply_symm_apply]
  dsimp only
  rw [simplicialUndercategoryHomEquiv_naturality, simplicialUndercategoryHomEquiv_naturality,
    Equiv.apply_symm_apply]
  dsimp only
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  rw [Iso.inv_comp_eq, ← Category.assoc, ← simplicialJoinAssocIso_naturality (𝟙 K) (𝟙 Δ[0]) α,
    simplicialJoin_map_id, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private def simplicialUndercategoryJoinPointIso_aux {K C : SSet.{u}}
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialUndercategory f ≅
      simplicialUndercategory
        (SSet.const ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ f)).symm
          ⟨f, rfl⟩) :
          (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (simplicialJoinInl K Δ[0] ≫ f)) := by
  refine NatIso.ofComponents (fun d ↦ Equiv.toIso (SSet.yonedaEquiv.symm.trans
    ((simplicialUndercategoryJoinPointHomEquiv f Δ[d.unop.len]).trans SSet.yonedaEquiv))) ?_
  intro d₁ d₂ α
  ext x
  let p := simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ f
  let cf : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory p :=
    SSet.const ((simplicialUndercategoryVertexEquiv p).symm ⟨f, rfl⟩)
  change SSet.yonedaEquiv (simplicialUndercategoryJoinPointHomEquiv f Δ[d₂.unop.len]
      (SSet.yonedaEquiv.symm ((simplicialUndercategory f).map α x))) =
    (simplicialUndercategory cf).map α
      (SSet.yonedaEquiv (simplicialUndercategoryJoinPointHomEquiv f Δ[d₁.unop.len]
        (SSet.yonedaEquiv.symm x)))
  have hmap1 : SSet.yonedaEquiv.symm ((simplicialUndercategory f).map α x) =
      stdSimplex.map α.unop ≫ SSet.yonedaEquiv.symm x := by
    apply SSet.yonedaEquiv.injective
    have h := SSet.yonedaEquiv_naturality α.unop (SSet.yonedaEquiv.symm x)
    rw [Quiver.Hom.op_unop] at h
    simpa only [Equiv.apply_symm_apply] using h
  have hmap2 : (simplicialUndercategory cf).map α
      (SSet.yonedaEquiv (simplicialUndercategoryJoinPointHomEquiv f Δ[d₁.unop.len]
        (SSet.yonedaEquiv.symm x))) =
      SSet.yonedaEquiv (stdSimplex.map α.unop ≫
        simplicialUndercategoryJoinPointHomEquiv f Δ[d₁.unop.len] (SSet.yonedaEquiv.symm x)) := by
    have h := SSet.yonedaEquiv_naturality α.unop
      (simplicialUndercategoryJoinPointHomEquiv f Δ[d₁.unop.len] (SSet.yonedaEquiv.symm x))
    rwa [Quiver.Hom.op_unop] at h
  rw [hmap1, hmap2, simplicialUndercategoryJoinPointHomEquiv_naturality]

private theorem simplicialUndercategoryJoinPointIso_hom_projection_aux {K C : SSet.{u}}
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    (simplicialUndercategoryJoinPointIso_aux f).hom ≫
        simplicialUndercategoryProjection
          (SSet.const ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ f)).symm
            ⟨f, rfl⟩) :
            (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (simplicialJoinInl K Δ[0] ≫ f)) =
      simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ f) f
        (simplicialJoinInl K Δ[0]) (𝟙 C) (by rw [Category.comp_id]) := by
  let p := simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ f
  let cf : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory p :=
    SSet.const ((simplicialUndercategoryVertexEquiv p).symm ⟨f, rfl⟩)
  ext d x
  apply SSet.yonedaEquiv.symm.injective
  apply (simplicialUndercategoryHomEquiv p Δ[d.unop.len]).injective
  apply Subtype.ext
  have hL : SSet.yonedaEquiv.symm
      ((simplicialUndercategoryProjection cf).app d
        ((simplicialUndercategoryJoinPointIso_aux f).hom.app d x)) =
      simplicialUndercategoryJoinPointHomEquiv f Δ[d.unop.len] (SSet.yonedaEquiv.symm x) ≫
        simplicialUndercategoryProjection cf := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    rfl
  have hR : SSet.yonedaEquiv.symm
      ((simplicialUndercategoryChange (r := p) f (simplicialJoinInl K Δ[0]) (𝟙 C)
        (by rw [Category.comp_id])).app d x) =
      SSet.yonedaEquiv.symm x ≫
        simplicialUndercategoryChange (r := p) f (simplicialJoinInl K Δ[0]) (𝟙 C)
          (by rw [Category.comp_id]) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  change (simplicialUndercategoryHomEquiv p Δ[d.unop.len]
      (SSet.yonedaEquiv.symm ((simplicialUndercategoryProjection cf).app d
        ((simplicialUndercategoryJoinPointIso_aux f).hom.app d x)))).val =
    (simplicialUndercategoryHomEquiv p Δ[d.unop.len]
      (SSet.yonedaEquiv.symm ((simplicialUndercategoryChange (r := p) f
        (simplicialJoinInl K Δ[0]) (𝟙 C) (by rw [Category.comp_id])).app d x))).val
  rw [hL, hR, simplicialUndercategoryProjection_homEquiv,
    simplicialUndercategoryJoinPointHomEquiv_apply,
    simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply,
    simplicialUndercategoryHomEquiv_change, Category.comp_id, ← Category.assoc]
  congr 1
  rw [Iso.comp_inv_eq]
  exact (mapInl_simplicialJoinAssocIso_hom K Δ[0] Δ[d.unop.len]).symm

private theorem isColimitDiagram_iff_trivialKanFibrations_restrict_aux {K C : SSet.{u}}
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram f ↔
      trivialKanFibrations
        (simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ f) f
          (simplicialJoinInl K Δ[0]) (𝟙 C) (by rw [Category.comp_id])) := by
  rw [IsColimitDiagram, isInfinityColimit_iff_trivialKanFibrations]
  constructor
  · intro h
    refine trivialKanFibrations_arrow_iso
      (simplicialUndercategoryJoinPointIso_aux f).symm (Iso.refl _) ?_ h
    exact (Category.comp_id _).trans
      ((Iso.eq_inv_comp (simplicialUndercategoryJoinPointIso_aux f)).2
        (simplicialUndercategoryJoinPointIso_hom_projection_aux f))
  · intro h
    refine trivialKanFibrations_arrow_iso
      (simplicialUndercategoryJoinPointIso_aux f) (Iso.refl _) ?_ h
    exact (Category.comp_id _).trans
      (simplicialUndercategoryJoinPointIso_hom_projection_aux f).symm

private def simplicialUndercategoryIsoOfIso {K K' C : SSet.{u}}
    (e : K' ≅ K) (p : K ⟶ C) :
    simplicialUndercategory p ≅ simplicialUndercategory (e.hom ≫ p) where
  hom := simplicialUndercategoryChange (r := e.hom ≫ p) p e.hom (𝟙 C) (by rw [Category.comp_id])
  inv := simplicialUndercategoryChange (r := p) (e.hom ≫ p) e.inv (𝟙 C) (by
    rw [Category.comp_id, ← Category.assoc, Iso.inv_hom_id, Category.id_comp])
  hom_inv_id := by
    apply Yoneda.fullyFaithful.map_injective; ext T x
    change (x ≫ _) ≫ _ = x
    apply (simplicialUndercategoryHomEquiv p T.unop).injective; apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change,
      Category.comp_id, Category.comp_id, ← Category.assoc, simplicialJoin_map_comp_map,
      Iso.inv_hom_id, Category.id_comp, simplicialJoin_map_id, Category.id_comp]
  inv_hom_id := by
    apply Yoneda.fullyFaithful.map_injective; ext T x
    change (x ≫ _) ≫ _ = x
    apply (simplicialUndercategoryHomEquiv (e.hom ≫ p) T.unop).injective; apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change,
      Category.comp_id, Category.comp_id, ← Category.assoc, simplicialJoin_map_comp_map,
      Iso.hom_inv_id, Category.id_comp, simplicialJoin_map_id, Category.id_comp]

private theorem simplicialUndercategoryIsoOfIso_projection {K K' C : SSet.{u}}
    (e : K' ≅ K) (p : K ⟶ C) :
    (simplicialUndercategoryIsoOfIso e p).hom ≫ simplicialUndercategoryProjection (e.hom ≫ p) =
      simplicialUndercategoryProjection p :=
  (simplicialUndercategoryChange_projection (r := e.hom ≫ p) p e.hom (𝟙 C)
    (by rw [Category.comp_id])).trans (Category.comp_id _)

private def opOverJoinSimplexIso (K : SSet.{u}) (d : SimplexCategory) :
    (simplicialJoin (SSet.stdSimplex.obj d) K).op ≅
      simplicialJoin K.op (SSet.stdSimplex.obj d) :=
  simplicialJoinOpIso (SSet.stdSimplex.obj d) K ≪≫
    simplicialJoinBifunctor.mapIso ((Iso.refl K.op).prod (SSet.stdSimplex.opIso d))

private theorem opOverJoinSimplexIso_fixed (K : SSet.{u}) (d : SimplexCategory) :
    SSet.opFunctor.map (simplicialJoinInr (SSet.stdSimplex.obj d) K) ≫
        (opOverJoinSimplexIso K d).hom =
      simplicialJoinInl K.op (SSet.stdSimplex.obj d) := by
  have h1 : SSet.opFunctor.map (simplicialJoinInr (SSet.stdSimplex.obj d) K) ≫
      (simplicialJoinOpIso (SSet.stdSimplex.obj d) K).hom =
      simplicialJoinInl K.op (SSet.stdSimplex.obj d).op :=
    simplicialJoinOpIso_inr (SSet.stdSimplex.obj d) K
  have h2 : simplicialJoinInl K.op (SSet.stdSimplex.obj d).op ≫
      simplicialJoinBifunctor.map (𝟙 K.op ×ₘ (stdSimplex.opIso d).hom) =
      simplicialJoinInl K.op (SSet.stdSimplex.obj d) := by
    rw [simplicialJoinInl_naturality, Category.id_comp]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans h2)

private theorem opOverJoinSimplexIso_inv_inl (K : SSet.{u}) (d : SimplexCategory) :
    simplicialJoinInl K.op (SSet.stdSimplex.obj d) ≫ (opOverJoinSimplexIso K d).inv =
      SSet.opFunctor.map (simplicialJoinInr (SSet.stdSimplex.obj d) K) := by
  rw [Iso.comp_inv_eq]
  exact (opOverJoinSimplexIso_fixed K d).symm

private theorem opOverJoinSimplexIso_inv_inr (K : SSet.{u}) (d : SimplexCategory) :
    simplicialJoinInr K.op (SSet.stdSimplex.obj d) ≫ (opOverJoinSimplexIso K d).inv =
      (SSet.stdSimplex.opIso d).inv ≫
        SSet.opFunctor.map (simplicialJoinInl (SSet.stdSimplex.obj d) K) := by
  rw [Iso.comp_inv_eq]
  have h1 : SSet.opFunctor.map (simplicialJoinInl (SSet.stdSimplex.obj d) K) ≫
      (simplicialJoinOpIso (SSet.stdSimplex.obj d) K).hom =
      simplicialJoinInr K.op (SSet.stdSimplex.obj d).op :=
    simplicialJoinOpIso_inl (SSet.stdSimplex.obj d) K
  have h2 : simplicialJoinInr K.op (SSet.stdSimplex.obj d).op ≫
      simplicialJoinBifunctor.map (𝟙 K.op ×ₘ (SSet.stdSimplex.opIso d).hom) =
      (SSet.stdSimplex.opIso d).hom ≫ simplicialJoinInr K.op (SSet.stdSimplex.obj d) :=
    simplicialJoinInr_naturality (𝟙 K.op) (SSet.stdSimplex.opIso d).hom
  have h3 : SSet.opFunctor.map (simplicialJoinInl (SSet.stdSimplex.obj d) K) ≫
      (opOverJoinSimplexIso K d).hom =
      (SSet.stdSimplex.opIso d).hom ≫ simplicialJoinInr K.op (SSet.stdSimplex.obj d) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans h2)
  rw [Category.assoc, h3, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

private def simplicialOvercategoryOpObjEquiv {K C : SSet.{u}} (p : K ⟶ C) (d : SimplexCategory) :
    (simplicialOvercategory p).op.obj (op d) ≃
      (simplicialUndercategory (SSet.opFunctor.map p)).obj (op d) :=
  let opIso := opOverJoinSimplexIso K d
  let opFF := SSet.opEquivalence.fullyFaithfulFunctor
  let mid :
      { g : simplicialJoin (SSet.stdSimplex.obj d) K ⟶ C //
          simplicialJoinInr (SSet.stdSimplex.obj d) K ≫ g = p } ≃
      { h : simplicialJoin K.op (SSet.stdSimplex.obj d) ⟶ C.op //
          simplicialJoinInl K.op (SSet.stdSimplex.obj d) ≫ h = SSet.opFunctor.map p } :=
    { toFun := fun ⟨g, hg⟩ ↦
        ⟨opIso.inv ≫ SSet.opFunctor.map g, by
          rw [← Category.assoc, opOverJoinSimplexIso_inv_inl, ← Functor.map_comp, hg]⟩
      invFun := fun ⟨h, hh⟩ ↦
        ⟨opFF.preimage (opIso.hom ≫ h), by
          apply opFF.map_injective
          rw [Functor.map_comp, opFF.map_preimage]
          change SSet.opFunctor.map (simplicialJoinInr (SSet.stdSimplex.obj d) K) ≫
              opIso.hom ≫ h = SSet.opFunctor.map p
          rw [← Category.assoc, opOverJoinSimplexIso_fixed K d, hh]⟩
      left_inv := fun ⟨g, _⟩ ↦ by
        apply Subtype.ext
        apply opFF.map_injective
        rw [opFF.map_preimage]
        change opIso.hom ≫ opIso.inv ≫ SSet.opFunctor.map g = SSet.opFunctor.map g
        rw [Iso.hom_inv_id_assoc]
      right_inv := fun ⟨h, _⟩ ↦ by
        apply Subtype.ext
        change opIso.inv ≫ SSet.opEquivalence.functor.map (opFF.preimage (opIso.hom ≫ h)) = h
        rw [opFF.map_preimage]
        change opIso.inv ≫ opIso.hom ≫ h = h
        rw [Iso.inv_hom_id_assoc] }
  SSet.opObjEquiv.trans <|
    SSet.yonedaEquiv.symm.trans <|
      (simplicialOvercategoryHomEquiv p (SSet.stdSimplex.obj d)).trans <|
        mid.trans <|
          (simplicialUndercategoryHomEquiv (SSet.opFunctor.map p) (SSet.stdSimplex.obj d)).symm.trans
            SSet.yonedaEquiv

private theorem simplicialOvercategoryOpObjEquiv_apply {K C : SSet.{u}} (p : K ⟶ C)
    (d : SimplexCategory) (x : (simplicialOvercategory p).op.obj (op d)) :
    (simplicialUndercategoryHomEquiv (SSet.opFunctor.map p) (SSet.stdSimplex.obj d)
        (SSet.yonedaEquiv.symm (simplicialOvercategoryOpObjEquiv p d x))).val =
      (opOverJoinSimplexIso K d).inv ≫ SSet.opFunctor.map
        (simplicialOvercategoryHomEquiv p (SSet.stdSimplex.obj d)
          (SSet.yonedaEquiv.symm (SSet.opObjEquiv x))).val := by
  dsimp only [simplicialOvercategoryOpObjEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

private def simplicialOvercategoryOpIso {K C : SSet.{u}} (p : K ⟶ C) :
    (simplicialOvercategory p).op ≅ simplicialUndercategory (SSet.opFunctor.map p) := by
  refine NatIso.ofComponents (fun d ↦ Equiv.toIso (simplicialOvercategoryOpObjEquiv p d.unop)) ?_
  intro d₁ d₂ α
  ext x
  apply SSet.yonedaEquiv.symm.injective
  apply (simplicialUndercategoryHomEquiv (SSet.opFunctor.map p) (SSet.stdSimplex.obj d₂.unop)).injective
  apply Subtype.ext
  change (simplicialUndercategoryHomEquiv (SSet.opFunctor.map p) (SSet.stdSimplex.obj d₂.unop)
      (SSet.yonedaEquiv.symm (simplicialOvercategoryOpObjEquiv p d₂.unop
        ((simplicialOvercategory p).op.map α x)))).val =
    (simplicialUndercategoryHomEquiv (SSet.opFunctor.map p) (SSet.stdSimplex.obj d₂.unop)
      (SSet.yonedaEquiv.symm ((simplicialUndercategory (SSet.opFunctor.map p)).map α
        (simplicialOvercategoryOpObjEquiv p d₁.unop x)))).val
  have hR : SSet.yonedaEquiv.symm ((simplicialUndercategory (SSet.opFunctor.map p)).map α
        (simplicialOvercategoryOpObjEquiv p d₁.unop x)) =
      SSet.stdSimplex.map α.unop ≫
        SSet.yonedaEquiv.symm (simplicialOvercategoryOpObjEquiv p d₁.unop x) := by
    apply SSet.yonedaEquiv.injective
    have h := SSet.yonedaEquiv_naturality α.unop
      (SSet.yonedaEquiv.symm (simplicialOvercategoryOpObjEquiv p d₁.unop x))
    rw [Quiver.Hom.op_unop] at h
    simpa only [Equiv.apply_symm_apply] using h
  rw [simplicialOvercategoryOpObjEquiv_apply, hR, simplicialUndercategoryHomEquiv_naturality,
    simplicialOvercategoryOpObjEquiv_apply]
  have hop : SSet.yonedaEquiv.symm (SSet.opObjEquiv ((simplicialOvercategory p).op.map α x)) =
      SSet.stdSimplex.map (SimplexCategory.rev.map α.unop) ≫
        SSet.yonedaEquiv.symm (SSet.opObjEquiv x) := by
    apply SSet.yonedaEquiv.injective
    have h := SSet.yonedaEquiv_naturality (SimplexCategory.rev.map α.unop)
      (SSet.yonedaEquiv.symm (SSet.opObjEquiv x))
    rw [Equiv.apply_symm_apply] at h ⊢
    exact h
  rw [hop, simplicialOvercategoryHomEquiv_naturality, Functor.map_comp,
    ← Category.assoc, ← Category.assoc]
  congr 1
  let e₁ : (simplicialJoin (SSet.stdSimplex.obj d₁.unop) K).op ≅
      simplicialJoin K.op (SSet.stdSimplex.obj d₁.unop).op :=
    simplicialJoinOpIso (SSet.stdSimplex.obj d₁.unop) K
  let e₂ : (simplicialJoin (SSet.stdSimplex.obj d₂.unop) K).op ≅
      simplicialJoin K.op (SSet.stdSimplex.obj d₂.unop).op :=
    simplicialJoinOpIso (SSet.stdSimplex.obj d₂.unop) K
  have hn : SSet.opFunctor.map (simplicialJoinBifunctor.map
        (SSet.stdSimplex.map (SimplexCategory.rev.map α.unop) ×ₘ 𝟙 K)) ≫ e₁.hom =
      e₂.hom ≫ simplicialJoinBifunctor.map
        (𝟙 K.op ×ₘ SSet.opFunctor.map (SSet.stdSimplex.map (SimplexCategory.rev.map α.unop))) := by
    have h := LeanFormalizations.Quasicategories.simplicialJoinOpIso_naturality
      (SSet.stdSimplex.map (SimplexCategory.rev.map α.unop)) (𝟙 K)
    have hid : SSet.opFunctor.map (𝟙 K) = 𝟙 K.op := SSet.opFunctor.map_id _
    rw [hid] at h
    exact h
  have hinv : e₂.inv ≫ SSet.opFunctor.map (simplicialJoinBifunctor.map
        (SSet.stdSimplex.map (SimplexCategory.rev.map α.unop) ×ₘ 𝟙 K)) =
      simplicialJoinBifunctor.map
        (𝟙 K.op ×ₘ SSet.opFunctor.map (SSet.stdSimplex.map (SimplexCategory.rev.map α.unop))) ≫
      e₁.inv := by
    apply (cancel_mono e₁.hom).1
    rw [Category.assoc, hn, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change (simplicialJoinBifunctor.map (𝟙 K.op ×ₘ (stdSimplex.opIso d₂.unop).inv) ≫ e₂.inv) ≫
      SSet.opFunctor.map (simplicialJoinBifunctor.map
        (SSet.stdSimplex.map (SimplexCategory.rev.map α.unop) ×ₘ 𝟙 K)) =
    simplicialJoinBifunctor.map (𝟙 K.op ×ₘ SSet.stdSimplex.map α.unop) ≫
      simplicialJoinBifunctor.map (𝟙 K.op ×ₘ (stdSimplex.opIso d₁.unop).inv) ≫ e₁.inv
  rw [Category.assoc, hinv, ← Category.assoc, simplicialJoin_map_comp_map, Category.id_comp,
    ← Category.assoc, simplicialJoin_map_comp_map, Category.id_comp,
    stdSimplex_opIso_inv_naturality]

private theorem simplicialOvercategoryOpIso_projection {K C : SSet.{u}} (p : K ⟶ C) :
    (simplicialOvercategoryOpIso p).hom ≫
        simplicialUndercategoryProjection (SSet.opFunctor.map p) =
      SSet.opFunctor.map (simplicialOvercategoryProjection p) := by
  ext d x
  change (simplicialUndercategoryProjection (SSet.opFunctor.map p)).app d
      (simplicialOvercategoryOpObjEquiv p d.unop x) = _
  have h1 : (simplicialUndercategoryProjection (SSet.opFunctor.map p)).app d
      (simplicialOvercategoryOpObjEquiv p d.unop x) =
      SSet.yonedaEquiv
        (simplicialJoinInr K.op (SSet.stdSimplex.obj d.unop) ≫
          (opOverJoinSimplexIso K d.unop).inv ≫
            SSet.opFunctor.map
              (simplicialOvercategoryHomEquiv p (SSet.stdSimplex.obj d.unop)
                (SSet.yonedaEquiv.symm (SSet.opObjEquiv x))).val) := by
    have hproj := simplicialUndercategoryProjection_homEquiv (SSet.opFunctor.map p)
      (SSet.yonedaEquiv.symm (simplicialOvercategoryOpObjEquiv p d.unop x))
    have hleft : SSet.yonedaEquiv
        (SSet.yonedaEquiv.symm (simplicialOvercategoryOpObjEquiv p d.unop x) ≫
          simplicialUndercategoryProjection (SSet.opFunctor.map p)) =
        (simplicialUndercategoryProjection (SSet.opFunctor.map p)).app d
          (simplicialOvercategoryOpObjEquiv p d.unop x) := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [← hleft, hproj, simplicialOvercategoryOpObjEquiv_apply]
  rw [h1, ← Category.assoc, opOverJoinSimplexIso_inv_inr, Category.assoc, ← Functor.map_comp,
    ← simplicialOvercategoryProjection_homEquiv, Functor.map_comp, ← Category.assoc]
  have hyon : SSet.yonedaEquiv ((SSet.stdSimplex.opIso d.unop).inv ≫
      SSet.opFunctor.map (SSet.yonedaEquiv.symm (SSet.opObjEquiv x))) = x := by
    apply SSet.opObjEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    change (SSet.yonedaEquiv.symm (SSet.opObjEquiv x)).app d
      (SSet.opObjEquiv ((SSet.stdSimplex.opIso d.unop).inv.app d
        (stdSimplex.objEquiv.symm (𝟙 d.unop)))) = SSet.opObjEquiv x
    have hid : SSet.opObjEquiv ((SSet.stdSimplex.opIso d.unop).inv.app d
        (stdSimplex.objEquiv.symm (𝟙 d.unop))) = stdSimplex.objEquiv.symm (𝟙 d.unop) := by
      apply stdSimplex.ext
      intro i
      change i.rev.rev = i
      exact Fin.rev_rev i
    rw [hid]
    exact Equiv.apply_symm_apply SSet.yonedaEquiv (SSet.opObjEquiv x)
  rw [SSet.yonedaEquiv_comp, hyon]
  rfl

private theorem op_app_zero_apply {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    (SSet.opFunctor.map f).app (op ⦋0⦌) (SSet.opObjEquiv.symm x) =
      SSet.opObjEquiv.symm (f.app (op ⦋0⦌) x) := rfl

private theorem simplicialOvercategoryOpIso_projection_app_zero {K C : SSet.{u}} (p : K ⟶ C)
    (c : (simplicialOvercategory p) _⦋0⦌) :
    (simplicialUndercategoryProjection (SSet.opFunctor.map p)).app (op ⦋0⦌)
        ((simplicialOvercategoryOpIso p).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm c)) =
      SSet.opObjEquiv.symm ((simplicialOvercategoryProjection p).app (op ⦋0⦌) c) := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (simplicialOvercategoryOpIso_projection p) (op ⦋0⦌))
    (SSet.opObjEquiv.symm c)
  simpa only [NatTrans.comp_app, CategoryTheory.types_comp_apply, op_app_zero_apply] using h

private def ssetOpOpIso (X : SSet.{u}) : X ≅ X.op.op :=
  NatIso.ofComponents
    (fun d ↦ Equiv.toIso ((SSet.opObjEquiv (X := X)).symm.trans (SSet.opObjEquiv (X := X.op)).symm))
    (fun {d₁ d₂} α ↦ by
      ext x
      apply SSet.opObjEquiv.injective
      apply SSet.opObjEquiv.injective
      change X.map α x = X.map (SimplexCategory.rev.map (SimplexCategory.rev.map α.unop)).op x
      rw [SimplexCategory.rev_map_rev_map]; rfl)

private theorem ssetOpOpIso_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    f ≫ (ssetOpOpIso Y).hom = (ssetOpOpIso X).hom ≫ SSet.opFunctor.map (SSet.opFunctor.map f) := by
  ext d x
  apply SSet.opObjEquiv.injective
  apply SSet.opObjEquiv.injective
  rfl

private theorem isFinal_iff_isInitial_op {X : SSet.{u}} (x : X _⦋0⦌) :
    IsFinal X x ↔ IsInitial X.op (SSet.opObjEquiv.symm x) := by
  have h1 := isInitial_iff_isFinal_op (SSet.opObjEquiv.symm x)
  rw [h1]
  let he : X ≅ X.op.op := ssetOpOpIso X
  have hev : he.hom.app (op ⦋0⦌) x = SSet.opObjEquiv.symm (SSet.opObjEquiv.symm x) := rfl
  refine ⟨fun h ↦ hev ▸ IsFinal.map_iso h he, fun h ↦ ?_⟩
  have h' : IsFinal X (he.inv.app (op ⦋0⦌) (he.hom.app (op ⦋0⦌) x)) :=
    IsFinal.map_iso (hev ▸ h) he.symm
  rwa [Iso.hom_inv_id_app_apply] at h'

private theorem isInfinityLimit_iff_isInfinityColimit_op {K C : SSet.{u}}
    (p : K ⟶ C) (c : (simplicialOvercategory p) _⦋0⦌) :
    IsInfinityLimit p c ↔
      IsInfinityColimit (SSet.opFunctor.map p)
        ((simplicialOvercategoryOpIso p).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm c)) := by
  have h1 := isFinal_iff_isInitial_op (X := simplicialOvercategory p) c
  have h2 := isInitial_iff_of_trivialKanFibrations_aux
    (MorphismProperty.of_isIso (P := trivialKanFibrations) (simplicialOvercategoryOpIso p).hom)
    (SSet.opObjEquiv.symm c)
  exact h1.trans h2

/-! ### Discrete simplicial sets and coproduct/product diagrams (HTT §4.4.1) -/

/-- The canonical vertex inclusion `Δ⁰ ⟶ N(Discrete A)` at `a : A`. -/
@[expose]
def discreteNerveVertex (A : Type u) (a : A) : (Δ[0] : SSet.{u}) ⟶ nerve (Discrete A) :=
  SSet.yonedaEquiv.symm ((Functor.const _).obj ⟨a⟩)

/-- Every simplex of `N(Discrete A)` is constant at its 0th vertex. -/
private theorem discreteNerve_obj_eq {A : Type u} {n : ℕ}
    (F : ComposableArrows (Discrete A) n) (i : Fin (n + 1)) :
    F.obj i = F.obj 0 := by
  have f : F.obj 0 ⟶ F.obj i := F.map (homOfLE (Fin.zero_le i))
  exact Discrete.ext (Discrete.eq_of_hom f).symm

/-- The forward map `N(Discrete A) ⟶ ∐_{a : A} Δ⁰` sending every simplex to its 0th vertex
summand. -/
@[expose]
def discreteNerveToCoproduct (A : Type u) :
    nerve (Discrete A) ⟶ ∐ (fun _ : A ↦ (Δ[0] : SSet.{u})) where
  app d := TypeCat.ofHom fun F ↦
    (Sigma.ι (fun _ : A ↦ (Δ[0] : SSet.{u})) (F.obj 0).as).app d
      (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0))
  naturality {d₁ d₂} α := by
    ext F
    change (Sigma.ι (fun _ : A ↦ (Δ[0] : SSet.{u}))
        ((F.obj (α.unop.toOrderHom 0))).as).app d₂ _ =
      ((∐ (fun _ : A ↦ (Δ[0] : SSet.{u}))).map α)
        ((Sigma.ι (fun _ : A ↦ (Δ[0] : SSet.{u})) (F.obj 0).as).app d₁ _)
    have hobj : (F.obj (α.unop.toOrderHom 0)).as = (F.obj 0).as :=
      congrArg Discrete.as (discreteNerve_obj_eq F (α.unop.toOrderHom 0))
    rw [hobj]
    have hnat := ConcreteCategory.congr_hom
      ((Sigma.ι (fun _ : A ↦ (Δ[0] : SSet.{u})) (F.obj 0).as).naturality α)
      (stdSimplex.objEquiv.symm (SimplexCategory.const d₁.unop ⦋0⦌ 0))
    simp only [CategoryTheory.types_comp_apply] at hnat
    rw [← hnat]
    congr 1

/-- **HTT §4.4.1.** Canonical isomorphism identifying the constant simplicial set
`N(Discrete A)` with the coproduct `∐_{a : A} Δ⁰`. -/
@[expose]
def discreteNerveIsoCoproduct (A : Type u) :
    nerve (Discrete A) ≅ ∐ (fun _ : A ↦ (Δ[0] : SSet.{u})) where
  hom := discreteNerveToCoproduct A
  inv := Sigma.desc (discreteNerveVertex A)
  hom_inv_id := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro F
    change ((Sigma.ι (fun _ : A ↦ (Δ[0] : SSet.{u})) (F.obj 0).as ≫
        Sigma.desc (discreteNerveVertex A)).app d)
      (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)) = F
    rw [Sigma.ι_comp_desc]
    refine CategoryTheory.Functor.ext (C := Fin (d.unop.len + 1)) (D := Discrete A)
      (fun i ↦ (discreteNerve_obj_eq F i).symm) (fun _ _ _ ↦ Subsingleton.elim _ _)
  inv_hom_id := by
    apply Sigma.hom_ext
    intro a
    rw [Category.comp_id, ← Category.assoc, Sigma.ι_comp_desc]
    ext d s
    have hs : s = stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0) := by
      apply stdSimplex.ext; intro t; exact Subsingleton.elim (α := Fin 1) _ _
    subst hs
    rfl

@[simp]
theorem discreteNerveIsoCoproduct_inv_comp_ι (A : Type u) (a : A) :
    Sigma.ι (fun _ : A ↦ (Δ[0] : SSet.{u})) a ≫ (discreteNerveIsoCoproduct A).inv =
      discreteNerveVertex A a := by
  change Sigma.ι (fun _ : A ↦ (Δ[0] : SSet.{u})) a ≫ Sigma.desc (discreteNerveVertex A) = _
  exact Sigma.ι_comp_desc (discreteNerveVertex A) a

@[simp]
theorem discreteNerveVertex_comp_hom (A : Type u) (a : A) :
    discreteNerveVertex A a ≫ (discreteNerveIsoCoproduct A).hom =
      Sigma.ι (fun _ : A ↦ (Δ[0] : SSet.{u})) a := by
  rw [← discreteNerveIsoCoproduct_inv_comp_ι, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **HTT §4.4.1.** The diagram `N(Discrete A) ⟶ C` classifying a family of objects
`{X_α}_{α ∈ A}` in `C`. -/
@[expose]
def discreteDiagram {A : Type u} {C : SSet.{u}} (X : A → C _⦋0⦌) :
    nerve (Discrete A) ⟶ C :=
  (discreteNerveIsoCoproduct A).hom ≫ Sigma.desc (fun a ↦ SSet.yonedaEquiv.symm (X a))

theorem discreteNerveVertex_comp_discreteDiagram {A : Type u} {C : SSet.{u}}
    (X : A → C _⦋0⦌) (a : A) :
    discreteNerveVertex A a ≫ discreteDiagram X = SSet.yonedaEquiv.symm (X a) := by
  dsimp only [discreteDiagram]
  rw [← Category.assoc, discreteNerveVertex_comp_hom, Sigma.ι_comp_desc]

theorem discreteDiagram_app_zero {A : Type u} {C : SSet.{u}}
    (X : A → C _⦋0⦌) (a : A) :
    (discreteDiagram X).app (op ⦋0⦌) ((Functor.const _).obj ⟨a⟩) = X a := by
  have h := congrArg SSet.yonedaEquiv (discreteNerveVertex_comp_discreteDiagram X a)
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp] at h
  have hv : SSet.yonedaEquiv (discreteNerveVertex A a) = (Functor.const _).obj ⟨a⟩ :=
    Equiv.apply_symm_apply SSet.yonedaEquiv _
  rwa [hv] at h

/-- **HTT §4.4.1.** A vertex `c` of `C_{X/}` is a coproduct of the family `{X_α}_{α ∈ A}`
when it is a colimit of `discreteDiagram X`. -/
@[expose]
def IsCoproduct {A : Type u} {C : SSet.{u}} (X : A → C _⦋0⦌)
    (c : (simplicialUndercategory (discreteDiagram X)) _⦋0⦌) : Prop :=
  IsInfinityColimit (discreteDiagram X) c

/-- **HTT §4.4.1.** A map `f : N(Discrete A) ⋆ Δ⁰ ⟶ C` is a coproduct diagram when it is a
colimit diagram. -/
@[expose]
def IsCoproductDiagram {A : Type u} {C : SSet.{u}}
    (f : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ C) : Prop :=
  IsColimitDiagram f

/-- **Dual of HTT §4.4.1.** A vertex `c` of `C_{/X}` is a product of the family `{X_α}_{α ∈ A}`
when it is a limit of `discreteDiagram X`. -/
@[expose]
def IsProduct {A : Type u} {C : SSet.{u}} (X : A → C _⦋0⦌)
    (c : (simplicialOvercategory (discreteDiagram X)) _⦋0⦌) : Prop :=
  IsInfinityLimit (discreteDiagram X) c

/-- **Dual of HTT §4.4.1.** A map `f : Δ⁰ ⋆ N(Discrete A) ⟶ C` is a product diagram when it is a
limit diagram. -/
@[expose]
def IsProductDiagram {A : Type u} {C : SSet.{u}}
    (f : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶ C) : Prop :=
  IsLimitDiagram f

/-! ### Coproducts of right anodyne morphisms and undercategories over coproducts -/

/-- Arbitrary small coproducts of right anodyne morphisms are right anodyne. -/
theorem isRightAnodyne_sigmaMap {A : Type u} {X Y : A → SSet.{u}}
    (f : ∀ α : A, X α ⟶ Y α) (hf : ∀ α : A, IsRightAnodyne (f α)) :
    IsRightAnodyne (Limits.Sigma.map f) := by
  intro E B q hq
  refine ⟨fun {u v} hsq ↦ ⟨⟨⟨Sigma.desc fun α ↦ ?_, ?_, ?_⟩⟩⟩⟩
  · have : HasLiftingProperty (f α) q := hf α q hq
    have hsqα : CommSq (Sigma.ι X α ≫ u) (f α) q (Sigma.ι Y α ≫ v) := ⟨by
      rw [Category.assoc, hsq.w, ← Category.assoc, Limits.Sigma.ι_map, Category.assoc]⟩
    exact hsqα.lift
  · apply Sigma.hom_ext
    intro α
    have : HasLiftingProperty (f α) q := hf α q hq
    have hsqα : CommSq (Sigma.ι X α ≫ u) (f α) q (Sigma.ι Y α ≫ v) := ⟨by
      rw [Category.assoc, hsq.w, ← Category.assoc, Limits.Sigma.ι_map, Category.assoc]⟩
    rw [← Category.assoc, Limits.Sigma.ι_map, Category.assoc, Sigma.ι_comp_desc]
    exact hsqα.fac_left
  · apply Sigma.hom_ext
    intro α
    have : HasLiftingProperty (f α) q := hf α q hq
    have hsqα : CommSq (Sigma.ι X α ≫ u) (f α) q (Sigma.ι Y α ≫ v) := ⟨by
      rw [Category.assoc, hsq.w, ← Category.assoc, Limits.Sigma.ι_map, Category.assoc]⟩
    rw [← Category.assoc, Sigma.ι_comp_desc]
    exact hsqα.fac_right

/-- Probes `T ⟶ C_{(∐ B)/}` correspond bijectively to a base probe `g : T ⟶ C` together with
compatible probes `h_α : T ⟶ C_{B_α /}` projecting to `g`. This holds uniformly for every index
type `A : Type u`, including `A = Empty`. -/
def simplicialUndercategoryCoproductHomEquiv {A : Type u} {B : A → SSet.{u}} {C : SSet.{u}}
    (q : ∀ α : A, B α ⟶ C) (T : SSet.{u}) :
    (T ⟶ simplicialUndercategory (Sigma.desc q)) ≃
      { s : (T ⟶ C) × (∀ α : A, T ⟶ simplicialUndercategory (q α)) //
        ∀ α : A, s.2 α ≫ simplicialUndercategoryProjection (q α) = s.1 } := by
  let R := simplicialJoinUnderRight T
  letI : PreservesColimitsOfShape (Discrete A) R :=
    simplicialJoinUnderRight_preservesColimitsOfShape (Discrete A) T
  let hR : IsColimit (R.mapCocone (Cofan.mk (∐ B) (Sigma.ι B))) :=
    isColimitOfPreserves R (coproductIsCoproduct B)
  refine
    { toFun := fun u ↦
        ⟨(u ≫ simplicialUndercategoryProjection (Sigma.desc q),
          fun α ↦ u ≫ simplicialUndercategoryChange (r := q α) (Sigma.desc q) (Sigma.ι B α) (𝟙 C)
            (by rw [Category.comp_id, Sigma.ι_comp_desc])), fun α ↦ by
          rw [Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id]⟩
      invFun := fun s ↦ by
        let D : Cocone (Discrete.functor B ⋙ R) :=
          { pt := Under.mk s.1.1
            ι :=
              { app := fun x ↦
                  Under.homMk (simplicialUndercategoryHomEquiv (q x.as) T (s.1.2 x.as)).val (by
                    change simplicialJoinInr (B x.as) T ≫ _ = s.1.1
                    rw [← simplicialUndercategoryProjection_homEquiv, s.2 x.as])
                naturality := fun x y f ↦ by
                  rcases x with ⟨α⟩; rcases y with ⟨β⟩
                  obtain rfl : α = β := Discrete.eq_of_hom f
                  have hf : f = 𝟙 (Discrete.mk α) := Subsingleton.elim _ _
                  subst hf
                  simp } }
        let l : R.obj (∐ B) ⟶ Under.mk s.1.1 := hR.desc D
        let m : simplicialJoin (∐ B) T ⟶ C := l.right
        have hleft : simplicialJoinInl (∐ B) T ≫ m = Sigma.desc q := by
          apply Sigma.hom_ext
          intro α
          rw [← Category.assoc, ← simplicialJoinInl_naturality (Sigma.ι B α) (𝟙 T),
            Category.assoc]
          have hfac : simplicialJoinBifunctor.map (Sigma.ι B α ×ₘ 𝟙 T) ≫ m =
              (simplicialUndercategoryHomEquiv (q α) T (s.1.2 α)).val :=
            congrArg Under.Hom.right (hR.fac D ⟨α⟩)
          rw [hfac, (simplicialUndercategoryHomEquiv (q α) T (s.1.2 α)).property, Sigma.ι_comp_desc]
        exact (simplicialUndercategoryHomEquiv (Sigma.desc q) T).symm ⟨m, hleft⟩
      left_inv := fun u ↦ by
        apply (simplicialUndercategoryHomEquiv (Sigma.desc q) T).injective
        apply Subtype.ext
        rw [Equiv.apply_symm_apply]
        let D : Cocone (Discrete.functor B ⋙ R) :=
          { pt := Under.mk (u ≫ simplicialUndercategoryProjection (Sigma.desc q))
            ι :=
              { app := fun x ↦
                  Under.homMk
                    (simplicialUndercategoryHomEquiv (q x.as) T
                      (u ≫ simplicialUndercategoryChange (r := q x.as) (Sigma.desc q)
                        (Sigma.ι B x.as) (𝟙 C) (by rw [Category.comp_id, Sigma.ι_comp_desc]))).val
                    (by
                      change simplicialJoinInr (B x.as) T ≫ _ =
                        u ≫ simplicialUndercategoryProjection (Sigma.desc q)
                      rw [← simplicialUndercategoryProjection_homEquiv, Category.assoc,
                        simplicialUndercategoryChange_projection, Category.comp_id])
                naturality := fun x y f ↦ by
                  rcases x with ⟨α⟩; rcases y with ⟨β⟩
                  obtain rfl : α = β := Discrete.eq_of_hom f
                  have hf : f = 𝟙 (Discrete.mk α) := Subsingleton.elim _ _
                  subst hf
                  simp } }
        let rhs : R.obj (∐ B) ⟶ D.pt :=
          Under.homMk (simplicialUndercategoryHomEquiv (Sigma.desc q) T u).val (by
            change simplicialJoinInr (∐ B) T ≫ _ =
              u ≫ simplicialUndercategoryProjection (Sigma.desc q)
            rw [← simplicialUndercategoryProjection_homEquiv])
        have huniq : rhs = hR.desc D := by
          apply hR.uniq D rhs
          rintro ⟨α⟩
          apply Under.UnderMorphism.ext
          change simplicialJoinBifunctor.map (Sigma.ι B α ×ₘ 𝟙 T) ≫
              (simplicialUndercategoryHomEquiv (Sigma.desc q) T u).val =
            (simplicialUndercategoryHomEquiv (q α) T _).val
          rw [simplicialUndercategoryHomEquiv_change, Category.comp_id]
        exact congrArg Under.Hom.right huniq.symm
      right_inv := fun s ↦ by
        apply Subtype.ext
        apply Prod.ext
        · dsimp only
          rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
          exact Under.w (hR.desc _)
        · funext α
          dsimp only
          apply (simplicialUndercategoryHomEquiv (q α) T).injective
          apply Subtype.ext
          rw [simplicialUndercategoryHomEquiv_change, Category.comp_id, Equiv.apply_symm_apply]
          exact congrArg Under.Hom.right (hR.fac _ ⟨α⟩) }

theorem simplicialUndercategoryCoproductHomEquiv_apply_fst {A : Type u} {B : A → SSet.{u}}
    {C T : SSet.{u}} (q : ∀ α : A, B α ⟶ C)
    (u : T ⟶ simplicialUndercategory (Sigma.desc q)) :
    (simplicialUndercategoryCoproductHomEquiv q T u).val.1 =
      u ≫ simplicialUndercategoryProjection (Sigma.desc q) := by rfl

theorem simplicialUndercategoryCoproductHomEquiv_apply_snd {A : Type u} {B : A → SSet.{u}}
    {C T : SSet.{u}} (q : ∀ α : A, B α ⟶ C)
    (u : T ⟶ simplicialUndercategory (Sigma.desc q)) (α : A) :
    (simplicialUndercategoryCoproductHomEquiv q T u).val.2 α =
      u ≫ simplicialUndercategoryChange (r := q α) (Sigma.desc q) (Sigma.ι B α) (𝟙 C)
        (by rw [Category.comp_id, Sigma.ι_comp_desc]) := by rfl

theorem simplicialUndercategoryCoproductHomEquiv_naturality {A : Type u} {B : A → SSet.{u}}
    {C T₁ T₂ : SSet.{u}} (q : ∀ α : A, B α ⟶ C) (t : T₁ ⟶ T₂)
    (u : T₂ ⟶ simplicialUndercategory (Sigma.desc q)) :
    (simplicialUndercategoryCoproductHomEquiv q T₁ (t ≫ u)).val =
      (t ≫ (simplicialUndercategoryCoproductHomEquiv q T₂ u).val.1,
       fun α ↦ t ≫ (simplicialUndercategoryCoproductHomEquiv q T₂ u).val.2 α) := by
  apply Prod.ext
  · dsimp only
    rw [simplicialUndercategoryCoproductHomEquiv_apply_fst,
      simplicialUndercategoryCoproductHomEquiv_apply_fst, Category.assoc]
  · funext α
    dsimp only
    rw [simplicialUndercategoryCoproductHomEquiv_apply_snd,
      simplicialUndercategoryCoproductHomEquiv_apply_snd, Category.assoc]

private theorem sigmaMap_comp_desc {A : Type u} {K L : A → SSet.{u}} {C : SSet.{u}}
    (f : ∀ α : A, K α ⟶ L α) (q : ∀ α : A, L α ⟶ C) :
    Limits.Sigma.map f ≫ Sigma.desc q = Sigma.desc (fun α ↦ f α ≫ q α) := by
  apply Sigma.hom_ext
  intro α
  rw [← Category.assoc, Limits.Sigma.ι_map, Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc]

theorem simplicialUndercategoryCoproductHomEquiv_change {A : Type u} {K L : A → SSet.{u}}
    {C T : SSet.{u}} (f : ∀ α : A, K α ⟶ L α) (q : ∀ α : A, L α ⟶ C)
    (u : T ⟶ simplicialUndercategory (Sigma.desc q)) :
    (simplicialUndercategoryCoproductHomEquiv (fun α ↦ f α ≫ q α) T
        (u ≫ simplicialUndercategoryChange (r := Sigma.desc (fun α ↦ f α ≫ q α))
          (Sigma.desc q) (Limits.Sigma.map f) (𝟙 C)
          (by rw [Category.comp_id, sigmaMap_comp_desc]))).val =
      ((simplicialUndercategoryCoproductHomEquiv q T u).val.1,
       fun α ↦ (simplicialUndercategoryCoproductHomEquiv q T u).val.2 α ≫
         simplicialUndercategoryChange (r := f α ≫ q α) (q α) (f α) (𝟙 C)
           (by rw [Category.comp_id])) := by
  apply Prod.ext
  · dsimp only
    rw [simplicialUndercategoryCoproductHomEquiv_apply_fst,
      simplicialUndercategoryCoproductHomEquiv_apply_fst, Category.assoc,
      simplicialUndercategoryChange_projection, Category.comp_id]
  · funext α
    dsimp only
    rw [simplicialUndercategoryCoproductHomEquiv_apply_snd,
      simplicialUndercategoryCoproductHomEquiv_apply_snd]
    apply (simplicialUndercategoryHomEquiv (f α ≫ q α) T).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change,
      simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change]
    simp only [Category.comp_id]
    rw [← Category.assoc, ← Category.assoc, simplicialJoin_map_comp_map,
      simplicialJoin_map_comp_map, Category.id_comp, Limits.Sigma.ι_map]

/-- If each restriction `C_{q_α /} ⟶ C_{(f_α ≫ q_α)/}` is a trivial Kan fibration, then the
amalgamated restriction `C_{(∐ q_α)/} ⟶ C_{(∐ (f_α ≫ q_α))/}` is a trivial Kan fibration. -/
theorem trivialKanFibrations_simplicialUndercategoryRestrict_sigmaMap
    {A : Type u} {K L : A → SSet.{u}} {C : SSet.{u}}
    (f : ∀ α : A, K α ⟶ L α) (q : ∀ α : A, L α ⟶ C)
    (htriv : ∀ α : A, trivialKanFibrations
      (simplicialUndercategoryChange (r := f α ≫ q α) (q α) (f α) (𝟙 C)
        (by rw [Category.comp_id]))) :
    trivialKanFibrations
      (simplicialUndercategoryChange (r := Sigma.desc (fun α ↦ f α ≫ q α))
        (Sigma.desc q) (Limits.Sigma.map f) (𝟙 C)
        (by rw [Category.comp_id, sigmaMap_comp_desc])) := by
  rw [trivialKanFibrations_iff]
  intro n
  refine ⟨fun {u v} hsq ↦ ?_⟩
  let su := simplicialUndercategoryCoproductHomEquiv q (boundary n) u
  let sv := simplicialUndercategoryCoproductHomEquiv (fun α ↦ f α ≫ q α) Δ[n] v
  have hcomm : (su.val.1, fun α ↦ su.val.2 α ≫
      simplicialUndercategoryChange (r := f α ≫ q α) (q α) (f α) (𝟙 C) (by rw [Category.comp_id])) =
      ((boundary n).ι ≫ sv.val.1, fun α ↦ (boundary n).ι ≫ sv.val.2 α) := by
    have h1 := simplicialUndercategoryCoproductHomEquiv_change f q u
    have h2 := simplicialUndercategoryCoproductHomEquiv_naturality (fun α ↦ f α ≫ q α)
      (boundary n).ι v
    rw [← h1, hsq.w, h2]
  have hbase : su.val.1 = (boundary n).ι ≫ sv.val.1 := congrArg Prod.fst hcomm
  have hα : ∀ α : A,
      su.val.2 α ≫ simplicialUndercategoryChange (r := f α ≫ q α) (q α) (f α) (𝟙 C)
        (by rw [Category.comp_id]) = (boundary n).ι ≫ sv.val.2 α :=
    fun α ↦ congrFun (congrArg Prod.snd hcomm) α
  have hlift : ∀ α : A, ∃ lα : Δ[n] ⟶ simplicialUndercategory (q α),
      (boundary n).ι ≫ lα = su.val.2 α ∧
      lα ≫ simplicialUndercategoryChange (r := f α ≫ q α) (q α) (f α) (𝟙 C)
        (by rw [Category.comp_id]) = sv.val.2 α := by
    intro α
    have : HasLiftingProperty (boundary n).ι
        (simplicialUndercategoryChange (r := f α ≫ q α) (q α) (f α) (𝟙 C)
          (by rw [Category.comp_id])) := (trivialKanFibrations_iff _).1 (htriv α) n
    have hsqα : CommSq (su.val.2 α) (boundary n).ι
        (simplicialUndercategoryChange (r := f α ≫ q α) (q α) (f α) (𝟙 C)
          (by rw [Category.comp_id])) (sv.val.2 α) := ⟨hα α⟩
    exact ⟨hsqα.lift, hsqα.fac_left, hsqα.fac_right⟩
  choose l hl_left hl_right using hlift
  have hl_proj : ∀ α : A, l α ≫ simplicialUndercategoryProjection (q α) = sv.val.1 := by
    intro α
    have hp := (simplicialUndercategoryChange_projection (r := f α ≫ q α) (q α) (f α) (𝟙 C)
      (by rw [Category.comp_id])).trans (Category.comp_id _)
    rw [← hp, ← Category.assoc, hl_right α, sv.property α]
  let w : Δ[n] ⟶ simplicialUndercategory (Sigma.desc q) :=
    (simplicialUndercategoryCoproductHomEquiv q Δ[n]).symm ⟨(sv.val.1, l), hl_proj⟩
  refine ⟨⟨⟨w, ?_, ?_⟩⟩⟩
  · apply (simplicialUndercategoryCoproductHomEquiv q (boundary n)).injective
    apply Subtype.ext
    rw [simplicialUndercategoryCoproductHomEquiv_naturality]
    dsimp only [w]
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · exact hbase.symm
    · funext α; exact hl_left α
  · apply (simplicialUndercategoryCoproductHomEquiv (fun α ↦ f α ≫ q α) Δ[n]).injective
    apply Subtype.ext
    rw [simplicialUndercategoryCoproductHomEquiv_change]
    dsimp only [w]
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · rfl
    · funext α; exact hl_right α

/-- The inclusion of the cone points `N(Discrete A) ⟶ ∐_{α ∈ A} (K_α ⋆ Δ⁰)` is right anodyne. -/
theorem isRightAnodyne_coproductConePoints {A : Type u} (K : A → SSet.{u}) :
    IsRightAnodyne
      ((discreteNerveIsoCoproduct A).hom ≫
        Limits.Sigma.map (fun α : A ↦ simplicialJoinInr (K α) (Δ[0] : SSet.{u}))) := by
  have h1 : IsRightAnodyne (discreteNerveIsoCoproduct A).hom := by
    intro _ _ _ _
    infer_instance
  have h2 : IsRightAnodyne
      (Limits.Sigma.map (fun α : A ↦ simplicialJoinInr (K α) (Δ[0] : SSet.{u}))) :=
    isRightAnodyne_sigmaMap _ (fun α ↦ isRightAnodyne_simplicialRightConePoint (K α))
  rw [isRightAnodyne_iff_rightAnodyneExtensions] at h1 h2 ⊢
  exact rightFibrations.llp.comp_mem _ _ h1 h2

/-! ### HTT Proposition 4.4.1.1: Coproduct decomposition of colimits over disjoint unions -/

/-- The cone-point object of a diagram `pBar : K ⋆ Δ⁰ ⟶ C`. -/
@[expose]
def rightConePoint {K C : SSet.{u}} (pBar : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) : C _⦋0⦌ :=
  SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ pBar)

/-- The cone-point inclusion into the coproduct of cones `∐ (K_α ⋆ Δ⁰)` restricts `∐ pBar_α`
to `discreteDiagram (fun α ↦ rightConePoint (pBar α))`. -/
theorem coproductConePoints_comp_desc {A : Type u} {K : A → SSet.{u}} {C : SSet.{u}}
    (pBar : ∀ α : A, simplicialJoin (K α) (Δ[0] : SSet.{u}) ⟶ C) :
    ((discreteNerveIsoCoproduct A).hom ≫
        Limits.Sigma.map (fun α : A ↦ simplicialJoinInr (K α) (Δ[0] : SSet.{u}))) ≫
      Sigma.desc pBar =
    discreteDiagram (fun α ↦ rightConePoint (pBar α)) := by
  dsimp only [discreteDiagram]
  rw [Category.assoc, sigmaMap_comp_desc]
  congr 1
  apply Sigma.hom_ext
  intro α
  rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc]
  exact (Equiv.symm_apply_apply SSet.yonedaEquiv (simplicialJoinInr (K α) Δ[0] ≫ pBar α)).symm

/-- Left leg `φ : C_{(∐ pBar_α)/} ⟶ C_{(∐ p_α)/}` of the HTT Proposition 4.4.1.1 undercategory
span. -/
@[expose]
def coproductColimitLeftMap {A : Type u} {K : A → SSet.{u}} {C : SSet.{u}}
    (p : ∀ α : A, K α ⟶ C)
    (pBar : ∀ α : A, simplicialJoin (K α) (Δ[0] : SSet.{u}) ⟶ C)
    (hrest : ∀ α : A, simplicialJoinInl (K α) (Δ[0] : SSet.{u}) ≫ pBar α = p α) :
    simplicialUndercategory (Sigma.desc pBar) ⟶ simplicialUndercategory (Sigma.desc p) :=
  simplicialUndercategoryChange (r := Sigma.desc p) (Sigma.desc pBar)
    (Limits.Sigma.map (fun α ↦ simplicialJoinInl (K α) (Δ[0] : SSet.{u}))) (𝟙 C) (by
      rw [Category.comp_id, sigmaMap_comp_desc]
      congr 1; funext α; exact hrest α)

/-- Right leg `ψ : C_{(∐ pBar_α)/} ⟶ C_{X/}` of the HTT Proposition 4.4.1.1 undercategory span. -/
@[expose]
def coproductColimitRightMap {A : Type u} {K : A → SSet.{u}} {C : SSet.{u}}
    (pBar : ∀ α : A, simplicialJoin (K α) (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialUndercategory (Sigma.desc pBar) ⟶
      simplicialUndercategory (discreteDiagram (fun α ↦ rightConePoint (pBar α))) :=
  simplicialUndercategoryChange (r := discreteDiagram (fun α ↦ rightConePoint (pBar α)))
    (Sigma.desc pBar)
    ((discreteNerveIsoCoproduct A).hom ≫
      Limits.Sigma.map (fun α : A ↦ simplicialJoinInr (K α) (Δ[0] : SSet.{u})))
    (𝟙 C) (by rw [Category.comp_id, coproductConePoints_comp_desc])

theorem coproductColimitLeftMap_projection {A : Type u} {K : A → SSet.{u}} {C : SSet.{u}}
    (p : ∀ α : A, K α ⟶ C)
    (pBar : ∀ α : A, simplicialJoin (K α) (Δ[0] : SSet.{u}) ⟶ C)
    (hrest : ∀ α : A, simplicialJoinInl (K α) (Δ[0] : SSet.{u}) ≫ pBar α = p α) :
    coproductColimitLeftMap p pBar hrest ≫ simplicialUndercategoryProjection (Sigma.desc p) =
      simplicialUndercategoryProjection (Sigma.desc pBar) :=
  (simplicialUndercategoryChange_projection (r := Sigma.desc p) (Sigma.desc pBar) _ (𝟙 C) _).trans
    (Category.comp_id _)

theorem coproductColimitRightMap_projection {A : Type u} {K : A → SSet.{u}} {C : SSet.{u}}
    (pBar : ∀ α : A, simplicialJoin (K α) (Δ[0] : SSet.{u}) ⟶ C) :
    coproductColimitRightMap pBar ≫
        simplicialUndercategoryProjection (discreteDiagram (fun α ↦ rightConePoint (pBar α))) =
      simplicialUndercategoryProjection (Sigma.desc pBar) :=
  (simplicialUndercategoryChange_projection
    (r := discreteDiagram (fun α ↦ rightConePoint (pBar α))) (Sigma.desc pBar) _ (𝟙 C) _).trans
    (Category.comp_id _)

/-- When each `pBar_α` is a colimit diagram extending `p_α`, the left leg
`φ : C_{(∐ pBar_α)/} ⟶ C_{(∐ p_α)/}` is a trivial Kan fibration. -/
theorem trivialKanFibrations_coproductColimitLeftMap {A : Type u} {K : A → SSet.{u}} {C : SSet.{u}}
    (p : ∀ α : A, K α ⟶ C)
    (pBar : ∀ α : A, simplicialJoin (K α) (Δ[0] : SSet.{u}) ⟶ C)
    (hrest : ∀ α : A, simplicialJoinInl (K α) (Δ[0] : SSet.{u}) ≫ pBar α = p α)
    (hcolim : ∀ α : A, IsColimitDiagram (pBar α)) :
    trivialKanFibrations (coproductColimitLeftMap p pBar hrest) := by
  have hp_eq : p = fun α ↦ simplicialJoinInl (K α) (Δ[0] : SSet.{u}) ≫ pBar α := by
    funext α; exact (hrest α).symm
  subst hp_eq
  exact trivialKanFibrations_simplicialUndercategoryRestrict_sigmaMap
    (fun α ↦ simplicialJoinInl (K α) (Δ[0] : SSet.{u})) pBar
    (fun α ↦ (isColimitDiagram_iff_trivialKanFibrations_restrict_aux (pBar α)).1 (hcolim α))

/-- In a quasicategory `C`, the right leg `ψ : C_{(∐ pBar_α)/} ⟶ C_{X/}` is always a trivial Kan
fibration. -/
theorem trivialKanFibrations_coproductColimitRightMap {A : Type u} {K : A → SSet.{u}}
    {C : SSet.{u}} [C.Quasicategory]
    (pBar : ∀ α : A, simplicialJoin (K α) (Δ[0] : SSet.{u}) ⟶ C) :
    trivialKanFibrations (coproductColimitRightMap pBar) := by
  have h1 := trivialKanFibrations_simplicialUndercategoryRestrict
    ((discreteNerveIsoCoproduct A).hom ≫
      Limits.Sigma.map (fun α : A ↦ simplicialJoinInr (K α) (Δ[0] : SSet.{u})))
    (isRightAnodyne_coproductConePoints K) (Sigma.desc pBar)
  have heq : ((discreteNerveIsoCoproduct A).hom ≫
      Limits.Sigma.map (fun α : A ↦ simplicialJoinInr (K α) (Δ[0] : SSet.{u}))) ≫ Sigma.desc pBar =
      discreteDiagram (fun α ↦ rightConePoint (pBar α)) := coproductConePoints_comp_desc pBar
  have hcast : ∀ {r₁ r₂ : nerve (Discrete A) ⟶ C} (hr : r₁ = r₂)
      (h₁ : ((discreteNerveIsoCoproduct A).hom ≫
        Limits.Sigma.map (fun α : A ↦ simplicialJoinInr (K α) (Δ[0] : SSet.{u}))) ≫
          Sigma.desc pBar = r₁)
      (h₂ : ((discreteNerveIsoCoproduct A).hom ≫
        Limits.Sigma.map (fun α : A ↦ simplicialJoinInr (K α) (Δ[0] : SSet.{u}))) ≫
          Sigma.desc pBar = r₂),
      trivialKanFibrations
        (simplicialUndercategoryChange (r := r₁) (Sigma.desc pBar) _ (𝟙 C)
          (by rw [Category.comp_id, h₁])) →
      trivialKanFibrations
        (simplicialUndercategoryChange (r := r₂) (Sigma.desc pBar) _ (𝟙 C)
          (by rw [Category.comp_id, h₂])) := by
    intro r₁ r₂ hr _ _ h; subst hr; exact h
  exact hcast heq rfl heq h1

/-- **HTT Proposition 4.4.1.1 (span comparison).** For every vertex `c` of `C_{(∐ pBar_α)/}`, its
image under `φ` is a colimit of `∐ p_α` iff its image under `ψ` is a coproduct of `{X_α}` (with
the same underlying object in `C`). -/
theorem isInfinityColimit_coproductColimitSpan_iff {A : Type u} {K : A → SSet.{u}}
    {C : SSet.{u}} [C.Quasicategory]
    (p : ∀ α : A, K α ⟶ C)
    (pBar : ∀ α : A, simplicialJoin (K α) (Δ[0] : SSet.{u}) ⟶ C)
    (hrest : ∀ α : A, simplicialJoinInl (K α) (Δ[0] : SSet.{u}) ≫ pBar α = p α)
    (hcolim : ∀ α : A, IsColimitDiagram (pBar α))
    (c : (simplicialUndercategory (Sigma.desc pBar)) _⦋0⦌) :
    IsInfinityColimit (Sigma.desc p) ((coproductColimitLeftMap p pBar hrest).app (op ⦋0⦌) c) ↔
      IsCoproduct (fun α ↦ rightConePoint (pBar α))
        ((coproductColimitRightMap pBar).app (op ⦋0⦌) c) := by
  have hL := isInitial_iff_of_trivialKanFibrations_aux
    (trivialKanFibrations_coproductColimitLeftMap p pBar hrest hcolim) c
  have hR := isInitial_iff_of_trivialKanFibrations_aux
    (trivialKanFibrations_coproductColimitRightMap pBar) c
  exact hL.symm.trans hR

/-- **HTT Proposition 4.4.1.1 (object-level identification).** For every object `Y` of an
∞-category `C`, `Y` is the cone object of a colimit of `∐_{α ∈ A} p_α` if and only if `Y` is the
cone object of a coproduct of the individual colimit objects `{X_α}_{α ∈ A}`. -/
theorem exists_isInfinityColimit_sigma_with_vertex_iff {A : Type u} {K : A → SSet.{u}}
    {C : SSet.{u}} [C.Quasicategory]
    (p : ∀ α : A, K α ⟶ C)
    (pBar : ∀ α : A, simplicialJoin (K α) (Δ[0] : SSet.{u}) ⟶ C)
    (hrest : ∀ α : A, simplicialJoinInl (K α) (Δ[0] : SSet.{u}) ≫ pBar α = p α)
    (hcolim : ∀ α : A, IsColimitDiagram (pBar α))
    (Y : C _⦋0⦌) :
    (∃ c, IsInfinityColimit (Sigma.desc p) c ∧
        (simplicialUndercategoryProjection (Sigma.desc p)).app (op ⦋0⦌) c = Y) ↔
      (∃ d, IsCoproduct (fun α ↦ rightConePoint (pBar α)) d ∧
        (simplicialUndercategoryProjection
          (discreteDiagram (fun α ↦ rightConePoint (pBar α)))).app (op ⦋0⦌) d = Y) := by
  have htrivL := trivialKanFibrations_coproductColimitLeftMap p pBar hrest hcolim
  have htrivR := trivialKanFibrations_coproductColimitRightMap pBar
  have hprojL := fun c ↦ ConcreteCategory.congr_hom
    (congrArg (fun t ↦ t.app (op ⦋0⦌)) (coproductColimitLeftMap_projection p pBar hrest)) c
  have hprojR := fun c ↦ ConcreteCategory.congr_hom
    (congrArg (fun t ↦ t.app (op ⦋0⦌)) (coproductColimitRightMap_projection pBar)) c
  constructor
  · rintro ⟨c, hc, hcY⟩
    obtain ⟨cBar, hcBar⟩ := trivialKanFibrations_surjective_zero htrivL c
    refine ⟨(coproductColimitRightMap pBar).app (op ⦋0⦌) cBar, ?_, ?_⟩
    · rw [← isInfinityColimit_coproductColimitSpan_iff p pBar hrest hcolim cBar, hcBar]
      exact hc
    · have h1 := hprojR cBar
      have h2 := hprojL cBar
      change (simplicialUndercategoryProjection _).app (op ⦋0⦌)
        ((coproductColimitRightMap pBar).app (op ⦋0⦌) cBar) = _ at h1
      change (simplicialUndercategoryProjection _).app (op ⦋0⦌)
        ((coproductColimitLeftMap p pBar hrest).app (op ⦋0⦌) cBar) = _ at h2
      rw [h1, ← h2, hcBar, hcY]
  · rintro ⟨d, hd, hdY⟩
    obtain ⟨cBar, hcBar⟩ := trivialKanFibrations_surjective_zero htrivR d
    refine ⟨(coproductColimitLeftMap p pBar hrest).app (op ⦋0⦌) cBar, ?_, ?_⟩
    · rw [isInfinityColimit_coproductColimitSpan_iff p pBar hrest hcolim cBar, hcBar]
      exact hd
    · have h1 := hprojL cBar
      have h2 := hprojR cBar
      change (simplicialUndercategoryProjection _).app (op ⦋0⦌)
        ((coproductColimitLeftMap p pBar hrest).app (op ⦋0⦌) cBar) = _ at h1
      change (simplicialUndercategoryProjection _).app (op ⦋0⦌)
        ((coproductColimitRightMap pBar).app (op ⦋0⦌) cBar) = _ at h2
      rw [h1, ← h2, hcBar, hdY]

/-- **HTT Proposition 4.4.1.1 (existence).** In an ∞-category `C`, the amalgamated diagram
`∐_{α ∈ A} p_α : ∐ K_α ⟶ C` has a colimit if and only if the family `{X_α}_{α ∈ A}` of
individual colimits has a coproduct in `C`. -/
theorem exists_isInfinityColimit_sigma_iff {A : Type u} {K : A → SSet.{u}}
    {C : SSet.{u}} [C.Quasicategory]
    (p : ∀ α : A, K α ⟶ C)
    (pBar : ∀ α : A, simplicialJoin (K α) (Δ[0] : SSet.{u}) ⟶ C)
    (hrest : ∀ α : A, simplicialJoinInl (K α) (Δ[0] : SSet.{u}) ≫ pBar α = p α)
    (hcolim : ∀ α : A, IsColimitDiagram (pBar α)) :
    (∃ c, IsInfinityColimit (Sigma.desc p) c) ↔
      (∃ d, IsCoproduct (fun α ↦ rightConePoint (pBar α)) d) := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨d, hd, _⟩ := (exists_isInfinityColimit_sigma_with_vertex_iff p pBar hrest hcolim
      ((simplicialUndercategoryProjection (Sigma.desc p)).app (op ⦋0⦌) c)).1 ⟨c, hc, rfl⟩
    exact ⟨d, hd⟩
  · rintro ⟨d, hd⟩
    obtain ⟨c, hc, _⟩ := (exists_isInfinityColimit_sigma_with_vertex_iff p pBar hrest hcolim
      ((simplicialUndercategoryProjection
        (discreteDiagram (fun α ↦ rightConePoint (pBar α)))).app (op ⦋0⦌) d)).2 ⟨d, hd, rfl⟩
    exact ⟨c, hc⟩

/-- **HTT Proposition 4.4.1.1 (vertex form, object-level identification).** Given colimit
cocones `c_α` of each `p_α` with underlying objects `X_α`, an object `Y` of `C` is a colimit of
`∐ p_α` iff `Y` is a coproduct of `{X_α}`. -/
theorem exists_isInfinityColimit_sigma_with_vertex_of_colimits_iff {A : Type u} {K : A → SSet.{u}}
    {C : SSet.{u}} [C.Quasicategory]
    (p : ∀ α : A, K α ⟶ C)
    (c : ∀ α : A, (simplicialUndercategory (p α)) _⦋0⦌)
    (hcolim : ∀ α : A, IsInfinityColimit (p α) (c α))
    (Y : C _⦋0⦌) :
    (∃ d, IsInfinityColimit (Sigma.desc p) d ∧
        (simplicialUndercategoryProjection (Sigma.desc p)).app (op ⦋0⦌) d = Y) ↔
      (∃ d, IsCoproduct
          (fun α ↦ (simplicialUndercategoryProjection (p α)).app (op ⦋0⦌) (c α)) d ∧
        (simplicialUndercategoryProjection
          (discreteDiagram
            (fun α ↦ (simplicialUndercategoryProjection (p α)).app (op ⦋0⦌) (c α)))).app
          (op ⦋0⦌) d = Y) := by
  let pBar : ∀ α : A, simplicialJoin (K α) (Δ[0] : SSet.{u}) ⟶ C :=
    fun α ↦ (simplicialUndercategoryVertexEquiv (p α) (c α)).val
  have hrest : ∀ α : A, simplicialJoinInl (K α) (Δ[0] : SSet.{u}) ≫ pBar α = p α :=
    fun α ↦ (simplicialUndercategoryVertexEquiv (p α) (c α)).property
  have hcolim' : ∀ α : A, IsColimitDiagram (pBar α) :=
    fun α ↦ (isInfinityColimit_iff_isColimitDiagram (p α) (c α)).1 (hcolim α)
  have hpt : (fun α ↦ rightConePoint (pBar α)) =
      (fun α ↦ (simplicialUndercategoryProjection (p α)).app (op ⦋0⦌) (c α)) := by
    funext α
    dsimp only [rightConePoint, pBar]
    have hc_symm : SSet.yonedaEquiv.symm (c α) =
        (simplicialUndercategoryHomEquiv (p α) Δ[0]).symm
          (simplicialUndercategoryVertexEquiv (p α) (c α)) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← simplicialUndercategoryVertexEquiv_symm_apply,
        Equiv.symm_apply_apply]
    have h1 : (simplicialUndercategoryVertexEquiv (p α) (c α)).val =
        (simplicialUndercategoryHomEquiv (p α) Δ[0] (SSet.yonedaEquiv.symm (c α))).val := by
      rw [hc_symm, Equiv.apply_symm_apply]
    rw [h1, ← simplicialUndercategoryProjection_homEquiv, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
  rw [← hpt]
  exact exists_isInfinityColimit_sigma_with_vertex_iff p pBar hrest hcolim' Y

/-- **HTT Proposition 4.4.1.1 (vertex form, existence).** -/
theorem exists_isInfinityColimit_sigma_of_colimits_iff {A : Type u} {K : A → SSet.{u}}
    {C : SSet.{u}} [C.Quasicategory]
    (p : ∀ α : A, K α ⟶ C)
    (c : ∀ α : A, (simplicialUndercategory (p α)) _⦋0⦌)
    (hcolim : ∀ α : A, IsInfinityColimit (p α) (c α)) :
    (∃ d, IsInfinityColimit (Sigma.desc p) d) ↔
      (∃ d, IsCoproduct
        (fun α ↦ (simplicialUndercategoryProjection (p α)).app (op ⦋0⦌) (c α)) d) := by
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨e, he, _⟩ := (exists_isInfinityColimit_sigma_with_vertex_of_colimits_iff p c hcolim
      ((simplicialUndercategoryProjection (Sigma.desc p)).app (op ⦋0⦌) d)).1 ⟨d, hd, rfl⟩
    exact ⟨e, he⟩
  · rintro ⟨e, he⟩
    obtain ⟨d, hd, _⟩ := (exists_isInfinityColimit_sigma_with_vertex_of_colimits_iff p c hcolim
      ((simplicialUndercategoryProjection _).app (op ⦋0⦌) e)).2 ⟨e, he, rfl⟩
    exact ⟨d, hd⟩

/-! ### Dual of HTT Proposition 4.4.1.1: Product decomposition of limits over disjoint unions -/

private theorem opFunctor_ι_comp_coproductOpHom {A : Type u} (K : A → SSet.{u}) (α : A) :
    SSet.opFunctor.map (Sigma.ι K α) ≫
        (SSet.opFunctor.map (Sigma.desc fun β ↦
            (ssetOpOpIso (K β)).hom ≫ SSet.opFunctor.map (Sigma.ι (fun γ ↦ (K γ).op) β)) ≫
          (ssetOpOpIso (∐ fun γ ↦ (K γ).op)).inv) =
      Sigma.ι (fun γ ↦ (K γ).op) α := by
  rw [← Category.assoc, ← SSet.opFunctor.map_comp, Sigma.ι_comp_desc,
    SSet.opFunctor.map_comp, Category.assoc]
  have hnat : SSet.opFunctor.map (SSet.opFunctor.map (Sigma.ι (fun γ ↦ (K γ).op) α)) ≫
      (ssetOpOpIso (∐ fun γ ↦ (K γ).op)).inv =
      (ssetOpOpIso (K α).op).inv ≫ Sigma.ι (fun γ ↦ (K γ).op) α := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (ssetOpOpIso_naturality (Sigma.ι (fun γ ↦ (K γ).op) α)).symm
  rw [hnat, ← Category.assoc]
  have hop : SSet.opFunctor.map (ssetOpOpIso (K α)).hom ≫ (ssetOpOpIso (K α).op).inv = 𝟙 (K α).op := by
    ext d x
    apply SSet.opObjEquiv.injective
    rfl
  rw [hop, Category.id_comp]

/-- Simplicial opposite commutes with arbitrary small coproducts. -/
def coproductOpIso {A : Type u} (K : A → SSet.{u}) :
    (∐ K).op ≅ ∐ (fun α : A ↦ (K α).op) where
  hom :=
    SSet.opFunctor.map (Sigma.desc fun α ↦
        (ssetOpOpIso (K α)).hom ≫ SSet.opFunctor.map (Sigma.ι (fun β ↦ (K β).op) α)) ≫
      (ssetOpOpIso (∐ fun β ↦ (K β).op)).inv
  inv := Sigma.desc fun α ↦ SSet.opFunctor.map (Sigma.ι K α)
  hom_inv_id := by
    apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
    change SSet.opFunctor.map _ = SSet.opFunctor.map (𝟙 (∐ K).op)
    apply (cancel_epi (ssetOpOpIso (∐ K)).hom).1
    apply Sigma.hom_ext
    intro α
    rw [SSet.opFunctor.map_id, Category.comp_id, ← Category.assoc,
      ssetOpOpIso_naturality (Sigma.ι K α), Category.assoc, ← SSet.opFunctor.map_comp,
      ← Category.assoc, opFunctor_ι_comp_coproductOpHom, Sigma.ι_comp_desc,
      ← ssetOpOpIso_naturality (Sigma.ι K α)]
  inv_hom_id := by
    apply Sigma.hom_ext
    intro α
    rw [Category.comp_id, ← Category.assoc, Sigma.ι_comp_desc]
    exact opFunctor_ι_comp_coproductOpHom K α

theorem coproductOpIso_ι_hom {A : Type u} (K : A → SSet.{u}) (α : A) :
    SSet.opFunctor.map (Sigma.ι K α) ≫ (coproductOpIso K).hom =
      Sigma.ι (fun β ↦ (K β).op) α :=
  opFunctor_ι_comp_coproductOpHom K α

private def constDiscreteSimplex (A : Type u) (d : SimplexCategoryᵒᵖ)
    (G : (nerve (Discrete A)).obj d) : (nerve (Discrete A)).obj d :=
  (Functor.const _).obj (G.obj 0)

/-- The opposite of a discrete simplicial set `N(Discrete A)` is canonically isomorphic to
`N(Discrete A)`. -/
def discreteNerveOpIso (A : Type u) :
    (nerve (Discrete A)).op ≅ nerve (Discrete A) :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun F ↦ constDiscreteSimplex A d (SSet.opObjEquiv F)
      invFun := fun G ↦ SSet.opObjEquiv.symm (constDiscreteSimplex A d G)
      left_inv := fun F ↦ by
        apply SSet.opObjEquiv.injective
        rw [Equiv.apply_symm_apply]
        refine CategoryTheory.Functor.ext (C := Fin (d.unop.len + 1)) (D := Discrete A)
          (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        exact (discreteNerve_obj_eq (SSet.opObjEquiv F) i).symm
      right_inv := fun G ↦ by
        dsimp only
        rw [Equiv.apply_symm_apply]
        refine CategoryTheory.Functor.ext (C := Fin (d.unop.len + 1)) (D := Discrete A)
          (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        exact (discreteNerve_obj_eq G i).symm })
    (fun {d₁ d₂} α ↦ by
      ext F i
      change ((SSet.opObjEquiv F).obj ((SimplexCategory.rev.map α.unop).toOrderHom 0)).as =
        ((SSet.opObjEquiv F).obj 0).as
      exact congrArg Discrete.as (discreteNerve_obj_eq (SSet.opObjEquiv F) _))

theorem discreteNerveOpIso_inv_comp_op_discreteDiagram {A : Type u} {C : SSet.{u}}
    (X : A → C _⦋0⦌) :
    (discreteNerveOpIso A).inv ≫ SSet.opFunctor.map (discreteDiagram X) =
      discreteDiagram (fun α ↦ SSet.opObjEquiv.symm (X α)) := by
  have h1 : ∀ a : A, discreteNerveVertex A a ≫ (discreteNerveOpIso A).inv =
      (SSet.stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (discreteNerveVertex A a) := by
    intro a
    ext d s
    apply SSet.opObjEquiv.injective
    refine CategoryTheory.Functor.ext (C := Fin (d.unop.len + 1)) (D := Discrete A)
      (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    rfl
  rw [← Iso.cancel_iso_hom_left (discreteNerveIsoCoproduct A).symm]
  apply Sigma.hom_ext
  intro a
  dsimp only [Iso.symm_hom]
  rw [← Category.assoc, ← Category.assoc, discreteNerveIsoCoproduct_inv_comp_ι,
    ← Category.assoc, discreteNerveIsoCoproduct_inv_comp_ι,
    discreteNerveVertex_comp_discreteDiagram]
  rw [h1 a, Category.assoc, ← Functor.map_comp, discreteNerveVertex_comp_discreteDiagram]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply SSet.opObjEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  change (SSet.yonedaEquiv.symm (X a)).app (op ⦋0⦌)
    (SSet.opObjEquiv ((SSet.stdSimplex.opIso ⦋0⦌).inv.app (op ⦋0⦌)
      (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))) = X a
  have hid : SSet.opObjEquiv ((SSet.stdSimplex.opIso ⦋0⦌).inv.app (op ⦋0⦌)
      (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) = stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
    apply stdSimplex.ext; intro i; exact Subsingleton.elim (α := Fin 1) _ _
  rw [hid]
  exact Equiv.apply_symm_apply SSet.yonedaEquiv (X a)

/-- Abstract transfer of existence of a limit with a given cone vertex across an isomorphism
between `(C_{/p}).op` and `(C.op)_{q/}` commuting with the projections to `C.op`. -/
private theorem exists_isInfinityLimit_iff_exists_isInfinityColimit_of_opIso
    {K K' C : SSet.{u}} {p : K ⟶ C} {q : K' ⟶ C.op}
    (eIso : (simplicialOvercategory p).op ≅ simplicialUndercategory q)
    (hproj : eIso.hom ≫ simplicialUndercategoryProjection q =
      SSet.opFunctor.map (simplicialOvercategoryProjection p))
    (Y : C _⦋0⦌) :
    (∃ c, IsInfinityLimit p c ∧ (simplicialOvercategoryProjection p).app (op ⦋0⦌) c = Y) ↔
      (∃ c', IsInfinityColimit q c' ∧
        (simplicialUndercategoryProjection q).app (op ⦋0⦌) c' = SSet.opObjEquiv.symm Y) := by
  have htriv : trivialKanFibrations eIso.hom :=
    MorphismProperty.of_isIso (P := trivialKanFibrations) eIso.hom
  have hproj0 : ∀ c : (simplicialOvercategory p) _⦋0⦌,
      (simplicialUndercategoryProjection q).app (op ⦋0⦌)
        (eIso.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm c)) =
      SSet.opObjEquiv.symm ((simplicialOvercategoryProjection p).app (op ⦋0⦌) c) := by
    intro c
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hproj (op ⦋0⦌)) (SSet.opObjEquiv.symm c)
  constructor
  · rintro ⟨c, hc, hcY⟩
    refine ⟨eIso.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm c), ?_, ?_⟩
    · have h1 := (isFinal_iff_isInitial_op (X := simplicialOvercategory p) c).1 hc
      exact (isInitial_iff_of_trivialKanFibrations_aux htriv _).1 h1
    · rw [hproj0 c, hcY]
  · rintro ⟨c', hc', hc'Y⟩
    let c : (simplicialOvercategory p) _⦋0⦌ := SSet.opObjEquiv (eIso.inv.app (op ⦋0⦌) c')
    have hec : eIso.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm c) = c' := by
      dsimp only [c]
      rw [Equiv.symm_apply_apply]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app eIso.inv_hom_id (op ⦋0⦌)) c'
    refine ⟨c, ?_, ?_⟩
    · apply (isFinal_iff_isInitial_op (X := simplicialOvercategory p) c).2
      apply (isInitial_iff_of_trivialKanFibrations_aux htriv _).2
      rwa [hec]
    · apply SSet.opObjEquiv.symm.injective
      rw [← hproj0 c, hec, hc'Y]

/-- Helper transferring existence of a limit with a given cone vertex across an isomorphism of
diagram shapes and simplicial opposite. -/
private theorem exists_isInfinityLimit_iff_exists_isInfinityColimit_op_iso
    {K K' C : SSet.{u}} (e : K.op ≅ K') (p : K ⟶ C) (q : K' ⟶ C.op)
    (hq : e.inv ≫ SSet.opFunctor.map p = q) (Y : C _⦋0⦌) :
    (∃ c, IsInfinityLimit p c ∧ (simplicialOvercategoryProjection p).app (op ⦋0⦌) c = Y) ↔
      (∃ c', IsInfinityColimit q c' ∧
        (simplicialUndercategoryProjection q).app (op ⦋0⦌) c' = SSet.opObjEquiv.symm Y) := by
  subst hq
  let e1 := simplicialOvercategoryOpIso p
  let e2 := simplicialUndercategoryIsoOfIso e.symm (SSet.opFunctor.map p)
  refine exists_isInfinityLimit_iff_exists_isInfinityColimit_of_opIso (e1 ≪≫ e2) ?_ Y
  change e1.hom ≫ e2.hom ≫ simplicialUndercategoryProjection (e.symm.hom ≫ SSet.opFunctor.map p) = _
  rw [simplicialUndercategoryIsoOfIso_projection, simplicialOvercategoryOpIso_projection]

/-- **Dual of HTT Proposition 4.4.1.1 (object-level identification).** Given limit cones `c_α` of
each `p_α : K_α ⟶ C` with underlying objects `X_α`, an object `Y` of an ∞-category `C` is the
cone object of a limit of `∐_{α ∈ A} p_α` if and only if `Y` is the cone object of a product of
`{X_α}_{α ∈ A}`. -/
theorem exists_isInfinityLimit_sigma_with_vertex_iff {A : Type u} {K : A → SSet.{u}}
    {C : SSet.{u}} [C.Quasicategory]
    (p : ∀ α : A, K α ⟶ C)
    (c : ∀ α : A, (simplicialOvercategory (p α)) _⦋0⦌)
    (hlim : ∀ α : A, IsInfinityLimit (p α) (c α))
    (Y : C _⦋0⦌) :
    (∃ d, IsInfinityLimit (Sigma.desc p) d ∧
        (simplicialOvercategoryProjection (Sigma.desc p)).app (op ⦋0⦌) d = Y) ↔
      (∃ d, IsProduct
          (fun α ↦ (simplicialOvercategoryProjection (p α)).app (op ⦋0⦌) (c α)) d ∧
        (simplicialOvercategoryProjection
          (discreteDiagram
            (fun α ↦ (simplicialOvercategoryProjection (p α)).app (op ⦋0⦌) (c α)))).app
          (op ⦋0⦌) d = Y) := by
  have : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let pOp : ∀ α : A, (K α).op ⟶ C.op := fun α ↦ SSet.opFunctor.map (p α)
  let cOp : ∀ α : A, (simplicialUndercategory (pOp α)) _⦋0⦌ :=
    fun α ↦ (simplicialOvercategoryOpIso (p α)).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm (c α))
  have hcolimOp : ∀ α : A, IsInfinityColimit (pOp α) (cOp α) :=
    fun α ↦ (isInfinityLimit_iff_isInfinityColimit_op (p α) (c α)).1 (hlim α)
  have hconeOp : (fun α ↦ (simplicialUndercategoryProjection (pOp α)).app (op ⦋0⦌) (cOp α)) =
      (fun α ↦ SSet.opObjEquiv.symm ((simplicialOvercategoryProjection (p α)).app (op ⦋0⦌) (c α))) := by
    funext α
    exact simplicialOvercategoryOpIso_projection_app_zero (p α) (c α)
  have hsigmaOp : (coproductOpIso K).inv ≫ SSet.opFunctor.map (Sigma.desc p) =
      Sigma.desc pOp := by
    apply Sigma.hom_ext; intro α
    calc Sigma.ι (fun β ↦ (K β).op) α ≫ (coproductOpIso K).inv ≫ SSet.opFunctor.map (Sigma.desc p)
        = (SSet.opFunctor.map (Sigma.ι K α) ≫ (coproductOpIso K).hom) ≫
            (coproductOpIso K).inv ≫ SSet.opFunctor.map (Sigma.desc p) := by
          rw [coproductOpIso_ι_hom]
      _ = SSet.opFunctor.map (Sigma.ι K α ≫ Sigma.desc p) := by
          rw [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp]
      _ = SSet.opFunctor.map (p α) := by rw [Sigma.ι_comp_desc]
      _ = Sigma.ι (fun β ↦ (K β).op) α ≫ Sigma.desc pOp := (Sigma.ι_comp_desc pOp α).symm
  have hdiscOp : (discreteNerveOpIso A).inv ≫
      SSet.opFunctor.map (discreteDiagram
        (fun α ↦ (simplicialOvercategoryProjection (p α)).app (op ⦋0⦌) (c α))) =
      discreteDiagram (fun α ↦ (simplicialUndercategoryProjection (pOp α)).app (op ⦋0⦌) (cOp α)) := by
    rw [hconeOp]
    exact discreteNerveOpIso_inv_comp_op_discreteDiagram _
  have hL := exists_isInfinityLimit_iff_exists_isInfinityColimit_op_iso
    (coproductOpIso K) (Sigma.desc p) (Sigma.desc pOp) hsigmaOp Y
  have hR := exists_isInfinityLimit_iff_exists_isInfinityColimit_op_iso
    (discreteNerveOpIso A)
    (discreteDiagram (fun α ↦ (simplicialOvercategoryProjection (p α)).app (op ⦋0⦌) (c α)))
    (discreteDiagram (fun α ↦ (simplicialUndercategoryProjection (pOp α)).app (op ⦋0⦌) (cOp α)))
    hdiscOp Y
  exact hL.trans ((exists_isInfinityColimit_sigma_with_vertex_of_colimits_iff pOp cOp hcolimOp
    (SSet.opObjEquiv.symm Y)).trans hR.symm)

/-- **Dual of HTT Proposition 4.4.1.1 (existence).** In an ∞-category `C`, the amalgamated
diagram `∐_{α ∈ A} p_α : ∐ K_α ⟶ C` has a limit if and only if the family `{X_α}_{α ∈ A}` of
individual limits has a product in `C`. -/
theorem exists_isInfinityLimit_sigma_iff {A : Type u} {K : A → SSet.{u}}
    {C : SSet.{u}} [C.Quasicategory]
    (p : ∀ α : A, K α ⟶ C)
    (c : ∀ α : A, (simplicialOvercategory (p α)) _⦋0⦌)
    (hlim : ∀ α : A, IsInfinityLimit (p α) (c α)) :
    (∃ d, IsInfinityLimit (Sigma.desc p) d) ↔
      (∃ d, IsProduct
        (fun α ↦ (simplicialOvercategoryProjection (p α)).app (op ⦋0⦌) (c α)) d) := by
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨e, he, _⟩ := (exists_isInfinityLimit_sigma_with_vertex_iff p c hlim
      ((simplicialOvercategoryProjection (Sigma.desc p)).app (op ⦋0⦌) d)).1 ⟨d, hd, rfl⟩
    exact ⟨e, he⟩
  · rintro ⟨e, he⟩
    obtain ⟨d, hd, _⟩ := (exists_isInfinityLimit_sigma_with_vertex_iff p c hlim
      ((simplicialOvercategoryProjection _).app (op ⦋0⦌) e)).2 ⟨e, he, rfl⟩
    exact ⟨d, hd⟩

end

end HigherToposTheory
