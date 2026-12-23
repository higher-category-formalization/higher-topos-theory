module

public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import all Mathlib.AlgebraicTopology.SimplexCategory.Basic

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev ordinal := SemiSimplexCategory.toSimplexCategory

private theorem image_len_lt_of_not_epi {d q : SimplexCategory}
    (f : d ⟶ q) (hf : ¬Epi f) : (image f).len < q.len := by
  apply SimplexCategory.len_lt_of_mono (image.ι f)
  intro h
  apply hf
  have h' : IsIso (image.ι f) := (SimplexCategory.isIso_iff_of_mono (image.ι f)).2
    (congrArg SimplexCategory.len h.symm)
  rw [← image.fac f]
  infer_instance

private theorem properFace_not_epi {p q : SemiSimplexCategory}
    (k : p ⟶ q) (h : p.len < q.len) : ¬Epi (ordinal.map k) :=
  fun _he ↦ (not_le_of_gt h) (SimplexCategory.len_le_of_epi (ordinal.map k))

/-- A proper injective simplex operator realizes an actual face of
the standard simplex boundary. -/
def fatBarBoundaryFace {p q : SemiSimplexCategory} (k : p ⟶ q) (hk : p.len < q.len) :
    (Δ[p.len] : SSet.{u}) ⟶ (∂Δ[q.len] : SSet.{u}) :=
  Subcomplex.lift (stdSimplex.map (ordinal.map k)) (by
    rintro d s ⟨t, rfl⟩
    change ¬Function.Surjective ((SSet.stdSimplex.objEquiv t ≫ ordinal.map k).toOrderHom)
    rw [← SimplexCategory.epi_iff_surjective]
    exact fun h ↦ properFace_not_epi k hk (epi_of_epi (SSet.stdSimplex.objEquiv t) (ordinal.map k)))

variable {q : SemiSimplexCategory} {Y : SSet.{u}}

abbrev ProperFaceFamily (q : SemiSimplexCategory) (Y : SSet.{u}) :=
  ∀ (p : SemiSimplexCategory), p.len < q.len → (p ⟶ q) → ((Δ[p.len] : SSet.{u}) ⟶ Y)

abbrev ProperFaceCompatible (f : ProperFaceFamily q Y) : Prop :=
  ∀ {p r : SemiSimplexCategory} (hp : p.len < q.len) (hr : r.len < q.len) (i : p ⟶ r) (j : r ⟶ q),
    stdSimplex.map (SemiSimplexCategory.toSimplexCategory.map i) ≫ f r hr j = f p hp (i ≫ j)

private def boundaryFaceApp (f : ProperFaceFamily q Y)
    {d : SimplexCategoryᵒᵖ} (θ : d.unop ⟶ ordinal.obj q) (hθ : ¬Epi θ) : Y.obj d :=
  let p := ⦋(image θ).len⦌ₛ
  let h : ordinal.obj p = image θ := SimplexCategory.ext rfl
  let m : ordinal.obj p ⟶ ordinal.obj q := eqToHom h ≫ image.ι θ
  let e : d.unop ⟶ ordinal.obj p := factorThruImage θ ≫ eqToHom h.symm
  (f p (image_len_lt_of_not_epi θ hθ) (SemiSimplexCategory.homOfMono m)).app d (SSet.stdSimplex.objEquiv.symm e)

private theorem boundaryFaceApp_factor (f : ProperFaceFamily q Y) (hf : ProperFaceCompatible f)
    {d : SimplexCategoryᵒᵖ} (θ : d.unop ⟶ ordinal.obj q) (hθ : ¬Epi θ)
    {r : SemiSimplexCategory} (hr : r.len < q.len) (j : r ⟶ q) (a : d.unop ⟶ ordinal.obj r)
    (ha : a ≫ ordinal.map j = θ) :
    boundaryFaceApp f θ hθ = (f r hr j).app d (SSet.stdSimplex.objEquiv.symm a) := by
  let p := ⦋(image θ).len⦌ₛ
  let hp : p.len < q.len := image_len_lt_of_not_epi θ hθ
  let h : ordinal.obj p = image θ := SimplexCategory.ext rfl
  let m : ordinal.obj p ⟶ ordinal.obj q := eqToHom h ≫ image.ι θ
  let e : d.unop ⟶ ordinal.obj p := factorThruImage θ ≫ eqToHom h.symm
  let M : MonoFactorisation θ := ⟨ordinal.obj r, ordinal.map j, a, ha⟩
  let l : ordinal.obj p ⟶ ordinal.obj r := eqToHom h ≫ image.lift M
  let i : p ⟶ r := SemiSimplexCategory.homOfMono l
  have h₁ : ordinal.map i = l := SemiSimplexCategory.toSimplexCategory_map_homOfMono l
  have h₂ : i ≫ j = SemiSimplexCategory.homOfMono m := by
    apply ordinal.map_injective
    rw [Functor.map_comp, h₁, SemiSimplexCategory.toSimplexCategory_map_homOfMono]
    change (eqToHom h ≫ image.lift M) ≫ M.m = eqToHom h ≫ image.ι θ
    rw [Category.assoc, image.lift_fac]
  have h₃ : e ≫ l = a := by
    change (factorThruImage θ ≫ eqToHom h.symm) ≫ eqToHom h ≫ image.lift M = M.e
    rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, image.fac_lift]
  have hc := hf hp hr i j
  rw [h₁, h₂] at hc
  change (f p hp (SemiSimplexCategory.homOfMono m)).app d (SSet.stdSimplex.objEquiv.symm e) = _
  rw [← hc]
  change (f r hr j).app d ((stdSimplex.map l).app d (SSet.stdSimplex.objEquiv.symm e)) = _
  rw [← SSet.stdSimplex.objEquiv_symm_comp, h₃]
  rfl

/-- The actual simplex boundary is glued by all of its proper injective
faces. The image factorization gives the coherent simplicial operator
used by the recursor at each simplex. -/
def fatBarBoundaryDesc (f : ProperFaceFamily q Y) (hf : ProperFaceCompatible f) :
    (∂Δ[q.len] : SSet.{u}) ⟶ Y where
  app d := ↾fun z ↦ boundaryFaceApp f (SSet.stdSimplex.objEquiv z.val) (by
    rw [SimplexCategory.epi_iff_surjective]
    exact z.property)
  naturality d e k := by
    apply ConcreteCategory.hom_ext
    intro z
    let θ : d.unop ⟶ ordinal.obj q := SSet.stdSimplex.objEquiv z.val
    let p := ⦋(image θ).len⦌ₛ
    let hθ : ¬Epi θ := by
      rw [SimplexCategory.epi_iff_surjective]
      exact z.property
    let hp : p.len < q.len := image_len_lt_of_not_epi θ hθ
    let h : ordinal.obj p = image θ := SimplexCategory.ext rfl
    let m : ordinal.obj p ⟶ ordinal.obj q := eqToHom h ≫ image.ι θ
    let a : d.unop ⟶ ordinal.obj p := factorThruImage θ ≫ eqToHom h.symm
    let j : p ⟶ q := SemiSimplexCategory.homOfMono m
    have hj : a ≫ ordinal.map j = θ := by
      rw [SemiSimplexCategory.toSimplexCategory_map_homOfMono]
      change (factorThruImage θ ≫ eqToHom h.symm) ≫ eqToHom h ≫ image.ι θ = θ
      rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, image.fac]
    have ht : (k.unop ≫ a) ≫ ordinal.map j = k.unop ≫ θ := by rw [Category.assoc, hj]
    have ht' : ¬Epi (k.unop ≫ θ) := fun _h ↦ hθ (epi_of_epi k.unop θ)
    change boundaryFaceApp f (k.unop ≫ θ) ht' = Y.map k ((f p hp j).app d (SSet.stdSimplex.objEquiv.symm a))
    rw [boundaryFaceApp_factor f hf _ _ hp j _ ht]
    rw [← SSet.stdSimplex.map_objEquiv_symm]
    exact ConcreteCategory.congr_hom ((f p hp j).naturality k) _

/-- The boundary recursor recovers every proper face. -/
theorem fatBarBoundaryDesc_face (f : ProperFaceFamily q Y) (hf : ProperFaceCompatible f)
    {p : SemiSimplexCategory} (k : p ⟶ q) (hk : p.len < q.len) :
    fatBarBoundaryFace k hk ≫ fatBarBoundaryDesc f hf = f p hk k := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro z
  let θ : d.unop ⟶ ordinal.obj p := SSet.stdSimplex.objEquiv z
  have ht : ¬Epi (θ ≫ ordinal.map k) := fun _h ↦ properFace_not_epi k hk (epi_of_epi θ _)
  change boundaryFaceApp f (θ ≫ ordinal.map k) ht = (f p hk k).app d z
  exact (boundaryFaceApp_factor f hf _ _ hk k θ rfl).trans
    (congrArg ((f p hk k).app d) (Equiv.symm_apply_apply _ z))

/-- Proper faces jointly detect maps out of the actual boundary. -/
theorem fatBarBoundary_hom_ext {f g : (∂Δ[q.len] : SSet.{u}) ⟶ Y}
    (h : ∀ (p : SemiSimplexCategory) (hp : p.len < q.len) (k : p ⟶ q),
      fatBarBoundaryFace k hp ≫ f = fatBarBoundaryFace k hp ≫ g) : f = g := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro z
  let θ : d.unop ⟶ ordinal.obj q := SSet.stdSimplex.objEquiv z.val
  have hθ : ¬Epi θ := by
    rw [SimplexCategory.epi_iff_surjective]
    exact z.property
  let p := ⦋(image θ).len⦌ₛ
  let hp : p.len < q.len := image_len_lt_of_not_epi θ hθ
  let he : ordinal.obj p = image θ := SimplexCategory.ext rfl
  let m : ordinal.obj p ⟶ ordinal.obj q := eqToHom he ≫ image.ι θ
  let j : p ⟶ q := SemiSimplexCategory.homOfMono m
  let a : d.unop ⟶ ordinal.obj p := factorThruImage θ ≫ eqToHom he.symm
  let v := SSet.stdSimplex.objEquiv.symm a
  have ha : a ≫ ordinal.map j = θ := by
    rw [SemiSimplexCategory.toSimplexCategory_map_homOfMono]
    change (factorThruImage θ ≫ eqToHom he.symm) ≫ eqToHom he ≫ image.ι θ = θ
    rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, image.fac]
  have hz : (fatBarBoundaryFace j hp).app d v = z := by
    apply Subtype.ext
    change SSet.stdSimplex.objEquiv.symm (a ≫ ordinal.map j) = z.val
    rw [ha]
    exact Equiv.symm_apply_apply _ z.val
  exact (congrArg (f.app d) hz).symm.trans ((ConcreteCategory.congr_hom
    (NatTrans.congr_app (h p hp j) d) v).trans (congrArg (g.app d) hz))

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
