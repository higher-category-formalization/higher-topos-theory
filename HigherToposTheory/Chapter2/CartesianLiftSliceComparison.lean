module
public import HigherToposTheory.Chapter1.SimplicialJoin
public import HigherToposTheory.Chapter2.OvercategoryChangeBasic
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality
public import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity

/-!
# The iterated target slice of an edge

A prerequisite for HTT Remark 2.4.1.9 (April 9, 2017, printed p. 119).
The construction identifies the iterated target slice with the overcategory
of the edge and checks the target restriction and source-repeating
degeneracy. It does not yet identify the strict-fiber pullback or prove
finality in that fiber.
-/

public section

open CategoryTheory
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.CartesianLiftSliceComparison

noncomputable section

private theorem cartesianLiftLastVertex :
    simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      SSet.stdSimplex.δ (0 : Fin 2) := by
  rw [simplicialJoinStdIso_inr]
  congr 1
  ext i
  fin_cases i
  rfl

private def cartesianLiftBookAssoc (T : SSet.{u}) :
    simplicialJoin (simplicialJoin T Δ[0]) Δ[0] ≅ simplicialJoin T (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) :=
  LeanFormalizations.Quasicategories.simplicialJoinAssociator T Δ[0] Δ[0]

private def cartesianLiftReassociate (T : SSet.{u}) :
    simplicialJoin (simplicialJoin T Δ[0]) Δ[0] ≅ simplicialJoin T Δ[1] :=
  cartesianLiftBookAssoc T ≪≫
    simplicialJoinBifunctor.mapIso ((Iso.refl T).prod (simplicialJoinStdIso 0 0))

/-- The reassociation restricts to the edge formed by the last two blocks. -/
private theorem cartesianLiftReassociate_edge (T : SSet.{u}) :
    simplicialJoinBifunctor.map (simplicialJoinInr T Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (cartesianLiftReassociate T).hom =
    (simplicialJoinStdIso 0 0).hom ≫ simplicialJoinInr T Δ[1] := by
  change _ ≫ ((cartesianLiftBookAssoc T).hom ≫ simplicialJoinBifunctor.map
    (𝟙 T ×ₘ (simplicialJoinStdIso 0 0).hom)) = _
  have h : simplicialJoinBifunctor.map (simplicialJoinInr T Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (cartesianLiftBookAssoc T).hom =
        simplicialJoinInr T (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) :=
    LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator T Δ[0] Δ[0]
  rw [← Category.assoc, h]
  exact simplicialJoinInr_naturality (𝟙 T) (simplicialJoinStdIso 0 0).hom

/-- Dropping the middle point keeps the target of the comparison edge. -/
private theorem cartesianLiftReassociate_target (T : SSet.{u}) :
    simplicialJoinBifunctor.map (simplicialJoinInl T Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (cartesianLiftReassociate T).hom =
    simplicialJoinBifunctor.map (𝟙 T ×ₘ SSet.stdSimplex.δ (0 : Fin 2)) := by
  change _ ≫ ((cartesianLiftBookAssoc T).hom ≫ simplicialJoinBifunctor.map
    (𝟙 T ×ₘ (simplicialJoinStdIso 0 0).hom)) = _
  have h : simplicialJoinBifunctor.map (simplicialJoinInl T Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (cartesianLiftBookAssoc T).hom =
        simplicialJoinBifunctor.map (𝟙 T ×ₘ simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]) :=
    LeanFormalizations.Quasicategories.simplicialJoinMapInl_comp_associator T Δ[0] Δ[0]
  rw [← Category.assoc, h, ← Functor.map_comp, prod_comp, Category.id_comp, cartesianLiftLastVertex]

/-- Restricting to the last vertex of the nested probe restricts to the target
of the edge after the reassociation. -/
private theorem cartesianLiftReassociate_last (T : SSet.{u}) :
    simplicialJoinInr (simplicialJoin T Δ[0]) Δ[0] ≫ (cartesianLiftReassociate T).hom =
      SSet.stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInr T Δ[1] := by
  have h :
      simplicialJoinInr (simplicialJoin T Δ[0]) Δ[0] =
        simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫
          simplicialJoinBifunctor.map (simplicialJoinInr T Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
    rw [simplicialJoinInr_naturality, Category.id_comp]
  rw [h, Category.assoc, cartesianLiftReassociate_edge, ← Category.assoc, cartesianLiftLastVertex]

def cartesianLiftSlicePoint {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (SSet.stdSimplex.δ (0 : Fin 2) ≫ e) :=
  (simplicialOvercategoryHomEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ e) Δ[0]).symm
    ⟨(simplicialJoinStdIso 0 0).hom ≫ e, by
      rw [← Category.assoc, cartesianLiftLastVertex]⟩

/-- The actual Book overcategory over an edge represents the twice curried
overcategory at its corresponding vertex in the target slice. -/
def cartesianLiftNestedSliceHomEquiv {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X)
    (T : SSet.{u}) :
    (T ⟶ simplicialOvercategory (cartesianLiftSlicePoint e)) ≃ (T ⟶ simplicialOvercategory e) := by
  let x := SSet.stdSimplex.δ (0 : Fin 2) ≫ e
  let a := cartesianLiftSlicePoint e
  let E := cartesianLiftReassociate T
  let H := simplicialOvercategoryHomEquiv x (simplicialJoin T Δ[0])
  let j := simplicialJoinStdIso.{u} 0 0
  let b := simplicialJoinBifunctor.map (simplicialJoinInr T Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u}))
  have eb : b ≫ E.hom = j.hom ≫ simplicialJoinInr T Δ[1] := cartesianLiftReassociate_edge T
  have ebi : simplicialJoinInr T Δ[1] ≫ E.inv = j.inv ≫ b := by
    calc
      simplicialJoinInr T Δ[1] ≫ E.inv = j.inv ≫ (j.hom ≫ simplicialJoinInr T Δ[1]) ≫ E.inv := by simp
      _ = j.inv ≫ b := by rw [← eb]; simp
  have ha : (simplicialOvercategoryHomEquiv x Δ[0] a).val = j.hom ≫ e := by
    change ((simplicialOvercategoryHomEquiv x Δ[0])
      ((simplicialOvercategoryHomEquiv x Δ[0]).symm ⟨_, _⟩)).val = _
    rw [Equiv.apply_symm_apply]
  let middle : {f : simplicialJoin T Δ[0] ⟶ simplicialOvercategory x //
      simplicialJoinInr T Δ[0] ≫ f = a} ≃
      {g : simplicialJoin T Δ[1] ⟶ X // simplicialJoinInr T Δ[1] ≫ g = e} := ?comparison
  refine (simplicialOvercategoryHomEquiv a T).trans (middle.trans (simplicialOvercategoryHomEquiv e T).symm)
  refine
    { toFun := fun f ↦ ⟨E.inv ≫ (H f.val).val, ?_⟩
      invFun := fun g ↦ ⟨H.symm ⟨E.hom ≫ g.val, ?_⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have hf : b ≫ (H f.val).val = j.hom ≫ e := by
      exact (simplicialOvercategoryHomEquiv_naturality x (simplicialJoinInr T Δ[0]) f.val).symm.trans
        (by rw [f.property]; exact ha)
    rw [← Category.assoc, ebi, Category.assoc, hf, j.inv_hom_id_assoc]
  · rw [← Category.assoc, cartesianLiftReassociate_last, Category.assoc, g.property]
  · apply (simplicialOvercategoryHomEquiv x Δ[0]).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, ha]
    change b ≫ ((H (H.symm ⟨_, _⟩)).val) = _
    rw [Equiv.apply_symm_apply, ← Category.assoc, eb, Category.assoc, g.property]
  · intro f
    apply Subtype.ext
    apply H.injective
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply, E.hom_inv_id_assoc]
  · intro g
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply, E.inv_hom_id_assoc]

private theorem cartesianLiftReassociate_natural {T U : SSet.{u}} (g : T ⟶ U) :
    simplicialJoinBifunctor.map
      (simplicialJoinBifunctor.map (g ×ₘ 𝟙 (Δ[0] : SSet.{u})) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (cartesianLiftReassociate U).hom =
      (cartesianLiftReassociate T).hom ≫ simplicialJoinBifunctor.map (g ×ₘ 𝟙 (Δ[1] : SSet.{u})) := by
  have h' :
      simplicialJoinBifunctor.map
        (simplicialJoinBifunctor.map (g ×ₘ 𝟙 (Δ[0] : SSet.{u})) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          (cartesianLiftBookAssoc U).hom =
        (cartesianLiftBookAssoc T).hom ≫
          simplicialJoinBifunctor.map (g ×ₘ
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u}))) :=
    LeanFormalizations.Quasicategories.simplicialJoinAssociator_naturality g (𝟙 Δ[0]) (𝟙 Δ[0])
  have hid : simplicialJoinBifunctor.map (𝟙 (Δ[0], Δ[0])) =
      𝟙 (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) := simplicialJoinBifunctor.map_id _
  rw [← prod_id, hid] at h'
  change _ ≫ ((cartesianLiftBookAssoc U).hom ≫ simplicialJoinBifunctor.map
    (𝟙 U ×ₘ (simplicialJoinStdIso 0 0).hom)) =
      ((cartesianLiftBookAssoc T).hom ≫ simplicialJoinBifunctor.map
        (𝟙 T ×ₘ (simplicialJoinStdIso 0 0).hom)) ≫ _
  rw [← Category.assoc, h', Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
    prod_comp, prod_comp, Category.comp_id, Category.id_comp, Category.comp_id, Category.id_comp]

private theorem cartesianLiftReassociate_inv_natural {T U : SSet.{u}} (g : T ⟶ U) :
    (cartesianLiftReassociate T).inv ≫
      simplicialJoinBifunctor.map
        (simplicialJoinBifunctor.map (g ×ₘ 𝟙 (Δ[0] : SSet.{u})) ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
      simplicialJoinBifunctor.map (g ×ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
        (cartesianLiftReassociate U).inv := by
  apply (cancel_mono (cartesianLiftReassociate U).hom).mp
  rw [Category.assoc, Category.assoc, cartesianLiftReassociate_natural,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

private theorem cartesianLiftNestedSliceHomEquiv_val {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X)
    (T : SSet.{u}) (f : T ⟶ simplicialOvercategory (cartesianLiftSlicePoint e)) :
    (simplicialOvercategoryHomEquiv e T (cartesianLiftNestedSliceHomEquiv e T f)).val =
      (cartesianLiftReassociate T).inv ≫
        (simplicialOvercategoryHomEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ e) (simplicialJoin T Δ[0])
          (simplicialOvercategoryHomEquiv (cartesianLiftSlicePoint e) T f).val).val := by
  unfold cartesianLiftNestedSliceHomEquiv
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

theorem cartesianLiftNestedSliceHomEquiv_naturality {X T U : SSet.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ X) (g : T ⟶ U) (f : U ⟶ simplicialOvercategory (cartesianLiftSlicePoint e)) :
    cartesianLiftNestedSliceHomEquiv e T (g ≫ f) = g ≫ cartesianLiftNestedSliceHomEquiv e U f := by
  apply (simplicialOvercategoryHomEquiv e T).injective
  apply Subtype.ext
  rw [cartesianLiftNestedSliceHomEquiv_val,
    simplicialOvercategoryHomEquiv_naturality (cartesianLiftSlicePoint e) g f,
    simplicialOvercategoryHomEquiv_naturality e g (cartesianLiftNestedSliceHomEquiv e U f),
    cartesianLiftNestedSliceHomEquiv_val, simplicialOvercategoryHomEquiv_naturality,
    ← Category.assoc, cartesianLiftReassociate_inv_natural, Category.assoc]

/-- Iterating the overcategory at the vertex classified by an edge gives the
Book overcategory over that edge. -/
def cartesianLiftNestedSliceIso {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    simplicialOvercategory (cartesianLiftSlicePoint e) ≅ simplicialOvercategory e := by
  let A := simplicialOvercategory (cartesianLiftSlicePoint e)
  let B := simplicialOvercategory e
  let F := cartesianLiftNestedSliceHomEquiv e A (𝟙 A)
  let G := (cartesianLiftNestedSliceHomEquiv e B).symm (𝟙 B)
  have hG : cartesianLiftNestedSliceHomEquiv e B G = 𝟙 B := Equiv.apply_symm_apply _ _
  refine ⟨F, G, ?_, ?_⟩
  · apply (cartesianLiftNestedSliceHomEquiv e A).injective
    rw [cartesianLiftNestedSliceHomEquiv_naturality e F G, hG, Category.comp_id]
  · have h := cartesianLiftNestedSliceHomEquiv_naturality e G (𝟙 A)
    rw [Category.comp_id, hG] at h
    exact h.symm

/-- The actual target-extension leg of the isomorphism is restriction to
the target face of the edge. -/
theorem cartesianLiftNestedSliceHomEquiv_target {X T : SSet.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ X) (f : T ⟶ simplicialOvercategory (cartesianLiftSlicePoint e)) :
    simplicialJoinBifunctor.map (𝟙 T ×ₘ SSet.stdSimplex.δ (0 : Fin 2)) ≫
      (simplicialOvercategoryHomEquiv e T (cartesianLiftNestedSliceHomEquiv e T f)).val =
    (simplicialOvercategoryHomEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ e) T
      (simplicialJoinInl T Δ[0] ≫ (simplicialOvercategoryHomEquiv (cartesianLiftSlicePoint e) T f).val)).val := by
  rw [cartesianLiftNestedSliceHomEquiv_val, simplicialOvercategoryHomEquiv_naturality,
    ← cartesianLiftReassociate_target, Category.assoc, Iso.hom_inv_id_assoc]

private theorem cartesianLiftReassociate_inv_inl (T : SSet.{u}) :
    simplicialJoinInl T Δ[1] ≫ (cartesianLiftReassociate T).inv =
      simplicialJoinInl T Δ[0] ≫ simplicialJoinInl (simplicialJoin T Δ[0]) Δ[0] := by
  rw [Iso.comp_inv_eq]
  have h : simplicialJoinInl (simplicialJoin T Δ[0]) Δ[0] ≫ (cartesianLiftBookAssoc T).hom =
      simplicialJoinBifunctor.map (𝟙 T ×ₘ simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0]) :=
    LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator T Δ[0] Δ[0]
  change _ = (_ ≫ _) ≫ ((cartesianLiftBookAssoc T).hom ≫ simplicialJoinBifunctor.map
    (𝟙 T ×ₘ (simplicialJoinStdIso 0 0).hom))
  rw [Category.assoc, ← Category.assoc (simplicialJoinInl _ _) (cartesianLiftBookAssoc T).hom, h,
    ← Functor.map_comp, prod_comp, Category.id_comp, simplicialJoinInl_naturality, Category.id_comp]

/-- The constant point of the iterated slice over e is the source-repeating
degenerate triangle s₀e, not the target-repeating triangle s₁e. -/
private theorem cartesianLiftPointCollapse :
    (cartesianLiftReassociate (Δ[0] : SSet.{u})).inv ≫
      simplicialJoinBifunctor.map
        (SSet.stdSimplex.isTerminalObj₀.from (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ×ₘ
          𝟙 (Δ[0] : SSet.{u})) ≫ (simplicialJoinStdIso 0 0).hom =
    (simplicialJoinStdIso 0 1).hom ≫ SSet.stdSimplex.map (SimplexCategory.σ 0) := by
  let J : SSet.{u} := Δ[0]
  let j := simplicialJoinStdIso.{u} 0 0
  let u := SSet.stdSimplex.isTerminalObj₀.from (simplicialJoin J J)
  have src : simplicialJoinInl J J ≫ j.hom = SSet.stdSimplex.δ (1 : Fin 2) := by
    dsimp [j]
    rw [simplicialJoinStdIso_inl]
    congr 1
    ext i
    fin_cases i
    rfl
  apply LeanFormalizations.Quasicategories.simplicialJoinStd_hom_ext
  · change simplicialJoinInl J Δ[1] ≫ (cartesianLiftReassociate J).inv ≫
        simplicialJoinBifunctor.map (u ×ₘ 𝟙 J) ≫ j.hom = simplicialJoinInl J Δ[1] ≫
        (simplicialJoinStdIso 0 1).hom ≫ SSet.stdSimplex.map (SimplexCategory.σ 0)
    rw [← Category.assoc (simplicialJoinInl J Δ[1]), cartesianLiftReassociate_inv_inl,
      Category.assoc, ← Category.assoc (simplicialJoinInl (simplicialJoin J J) J),
      simplicialJoinInl_naturality]
    simp only [Category.assoc]
    rw [← Category.assoc (simplicialJoinInl J J) u,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (simplicialJoinInl J J ≫ u) (𝟙 J), Category.id_comp,
      src, ← Category.assoc, simplicialJoinStdIso_inl,
      ← Functor.map_comp]
    change SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) = _
    apply congrArg SSet.stdSimplex.map
    ext i
    fin_cases i
    rfl
  · change simplicialJoinInr J Δ[1] ≫ (cartesianLiftReassociate J).inv ≫
        simplicialJoinBifunctor.map (u ×ₘ 𝟙 J) ≫ j.hom = simplicialJoinInr J Δ[1] ≫
        (simplicialJoinStdIso 0 1).hom ≫ SSet.stdSimplex.map (SimplexCategory.σ 0)
    have he : simplicialJoinInr J Δ[1] ≫ (cartesianLiftReassociate J).inv =
        j.inv ≫ simplicialJoinBifunctor.map (simplicialJoinInr J J ×ₘ 𝟙 J) := by
      rw [Iso.comp_inv_eq, Category.assoc, cartesianLiftReassociate_edge, j.inv_hom_id_assoc]
    rw [← Category.assoc (simplicialJoinInr J Δ[1]), he, Category.assoc,
      ← Category.assoc (simplicialJoinBifunctor.map (simplicialJoinInr J J ×ₘ 𝟙 J)),
      ← Functor.map_comp, prod_comp,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (simplicialJoinInr J J ≫ u) (𝟙 J), Category.id_comp,
      ← prod_id, simplicialJoinBifunctor.map_id, Category.id_comp, j.inv_hom_id,
      ← Category.assoc, simplicialJoinStdIso_inr, ← Functor.map_comp, ← SSet.stdSimplex.map_id]
    congr 1
    ext i
    fin_cases i <;> rfl

/-- The canonical isomorphism realizes the natural probe equivalence. -/
theorem cartesianLiftNestedSliceIso_hom_comp {X T : SSet.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ X) (f : T ⟶ simplicialOvercategory (cartesianLiftSlicePoint e)) :
    f ≫ (cartesianLiftNestedSliceIso e).hom = cartesianLiftNestedSliceHomEquiv e T f := by
  change f ≫ cartesianLiftNestedSliceHomEquiv e _ (𝟙 _) = _
  symm
  simpa only [Category.comp_id] using cartesianLiftNestedSliceHomEquiv_naturality e f (𝟙 _)

def cartesianLiftDoubleSlicePoint {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (cartesianLiftSlicePoint e) :=
  (simplicialOvercategoryHomEquiv (cartesianLiftSlicePoint e) Δ[0]).symm
    ⟨SSet.stdSimplex.isTerminalObj₀.from _ ≫ cartesianLiftSlicePoint e, by
      rw [← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext
        (_ ≫ SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _), Category.id_comp]⟩

/-- Under the canonical isomorphism the constant point in the double slice
corresponds to the actual source-repeating degeneracy of the edge. -/
theorem cartesianLiftNestedSliceIso_constant {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    (simplicialOvercategoryHomEquiv e Δ[0]
      (cartesianLiftDoubleSlicePoint e ≫ (cartesianLiftNestedSliceIso e).hom)).val =
      (simplicialJoinStdIso 0 1).hom ≫ SSet.stdSimplex.map (SimplexCategory.σ 0) ≫ e := by
  rw [cartesianLiftNestedSliceIso_hom_comp, cartesianLiftNestedSliceHomEquiv_val]
  unfold cartesianLiftDoubleSlicePoint
  rw [Equiv.apply_symm_apply, simplicialOvercategoryHomEquiv_naturality]
  unfold cartesianLiftSlicePoint
  rw [Equiv.apply_symm_apply]
  simpa only [Category.assoc] using (congrArg (fun k => k ≫ e) cartesianLiftPointCollapse)

/-- Change the ambient simplicial set in the target slice of an edge, with
its target written as the target of the postcomposed edge. -/
def cartesianLiftTargetSliceChange {X Y : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) (p : X ⟶ Y) :
    simplicialOvercategory (SSet.stdSimplex.δ (0 : Fin 2) ≫ e) ⟶
      simplicialOvercategory (SSet.stdSimplex.δ (0 : Fin 2) ≫ (e ≫ p)) :=
  simplicialOvercategoryChange (SSet.stdSimplex.δ (0 : Fin 2) ≫ e) (𝟙 _) p (by
    rw [Category.id_comp, Category.assoc])

private theorem cartesianLiftTargetSliceChange_homEquiv {X Y T : SSet.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ X) (p : X ⟶ Y)
    (f : T ⟶ simplicialOvercategory (SSet.stdSimplex.δ (0 : Fin 2) ≫ e)) :
    (simplicialOvercategoryHomEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ (e ≫ p)) T
      (f ≫ cartesianLiftTargetSliceChange e p)).val =
      (simplicialOvercategoryHomEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ e) T f).val ≫ p := by
  rw [cartesianLiftTargetSliceChange, simplicialOvercategoryHomEquiv_change,
    ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- Ambient postcomposition sends the chosen vertex in the target slice to
the vertex classified by the postcomposed edge. -/
theorem cartesianLiftSlicePoint_postcomp {X Y : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) (p : X ⟶ Y) :
    cartesianLiftSlicePoint e ≫ cartesianLiftTargetSliceChange e p =
      cartesianLiftSlicePoint (e ≫ p) := by
  apply (simplicialOvercategoryHomEquiv _ Δ[0]).injective
  apply Subtype.ext
  rw [cartesianLiftTargetSliceChange_homEquiv]
  unfold cartesianLiftSlicePoint
  simp only [Equiv.apply_symm_apply, Category.assoc]

/-- Change the ambient simplicial set in the iterated target slice. -/
def cartesianLiftNestedSliceChange {X Y : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) (p : X ⟶ Y) :
    simplicialOvercategory (cartesianLiftSlicePoint e) ⟶
      simplicialOvercategory (cartesianLiftSlicePoint (e ≫ p)) :=
  simplicialOvercategoryChange (cartesianLiftSlicePoint e) (𝟙 _) (cartesianLiftTargetSliceChange e p)
    (by rw [Category.id_comp, cartesianLiftSlicePoint_postcomp])

private theorem cartesianLiftNestedSliceChange_homEquiv {X Y T : SSet.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ X) (p : X ⟶ Y) (f : T ⟶ simplicialOvercategory (cartesianLiftSlicePoint e)) :
    (simplicialOvercategoryHomEquiv (cartesianLiftSlicePoint (e ≫ p)) T
      (f ≫ cartesianLiftNestedSliceChange e p)).val =
      (simplicialOvercategoryHomEquiv (cartesianLiftSlicePoint e) T f).val ≫ cartesianLiftTargetSliceChange e p := by
  rw [cartesianLiftNestedSliceChange, simplicialOvercategoryHomEquiv_change,
    ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]

private theorem cartesianLiftNestedSliceHomEquiv_ambient {X Y T : SSet.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ X) (p : X ⟶ Y) (f : T ⟶ simplicialOvercategory (cartesianLiftSlicePoint e)) :
    cartesianLiftNestedSliceHomEquiv (e ≫ p) T (f ≫ cartesianLiftNestedSliceChange e p) =
      cartesianLiftNestedSliceHomEquiv e T f ≫ simplicialOvercategoryPostcomp e p := by
  apply (simplicialOvercategoryHomEquiv (e ≫ p) T).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_postcomp, cartesianLiftNestedSliceHomEquiv_val,
    cartesianLiftNestedSliceHomEquiv_val, cartesianLiftNestedSliceChange_homEquiv,
    cartesianLiftTargetSliceChange_homEquiv, Category.assoc]

/-- The iterated-slice comparison is natural in the ambient simplicial set,
for the actual Book postcomposition map on the slice over the edge. -/
theorem cartesianLiftNestedSliceIso_ambient {X Y : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) (p : X ⟶ Y) :
    cartesianLiftNestedSliceChange e p ≫ (cartesianLiftNestedSliceIso (e ≫ p)).hom =
      (cartesianLiftNestedSliceIso e).hom ≫ simplicialOvercategoryPostcomp e p := by
  rw [cartesianLiftNestedSliceIso_hom_comp]
  have h := cartesianLiftNestedSliceIso_hom_comp e (𝟙 (simplicialOvercategory (cartesianLiftSlicePoint e)))
  rw [Category.id_comp] at h
  rw [h]
  simpa only [Category.id_comp] using
    cartesianLiftNestedSliceHomEquiv_ambient e p (𝟙 (simplicialOvercategory (cartesianLiftSlicePoint e)))

end
end HigherToposTheory.CartesianLiftSliceComparison
end
