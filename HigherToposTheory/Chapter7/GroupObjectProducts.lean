module

public import HigherToposTheory.Chapter6.ProductDiagramLegs
public import HigherToposTheory.Chapter7.PointedGroupObjects

import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import HigherToposTheory.Chapter7.ProductFiniteLimits

/-!
# Product characterization and finite-product functoriality of group objects

Formalization of [HTT Proposition 7.2.2.4, Corollary 7.2.2.5, and Corollary
7.2.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=743) (April 9, 2017, printed p. 725,
PDF p. 743):

1. **HTT Proposition 7.2.2.4** (`faceProductDiagram`,
   `isLimitDiagram_faceSquareDiagram_iff_isProductDiagram`,
   `isGroupObject_iff_isFinal_and_isProductDiagram`):
   - A simplicial object `U : SimplicialObjectIn X` is a group object (`IsGroupObject U`) if and
     only if `U₀` is final in `X` and for every decomposition `[n] = S ∪ T` with `S ∩ T = {s}`,
     the restricted two-point cone `faceProductDiagram U S T s h` exhibits `U_n` as a binary
     product of `U(S)` and `U(T)` in `X`.
   - The proof identifies `nerve SimplicialObjectRestriction.FaceCospan` with
     `simplicialJoin (nerve (Discrete (ULift Bool))) Δ[0]` and applies
     `isLimitDiagram_join_final_iff` together with
     `SimplicialObjectRestriction.faceSquareDiagram_corner`.
2. **HTT Corollary 7.2.2.5** (`PreservesFiniteProducts`,
   `PreservesFiniteProducts.isFinal_map`, `IsGroupObject.comp_of_preservesFiniteProducts`,
   `groupObjectsMap`):
   - Every finite-product-preserving functor `f : X ⟶ Y` sends final vertices to final vertices
     (via `PEmpty`) and sends group objects in `X` to group objects in `Y`, yielding a functor
     `groupObjectsMap f hf : groupObjects X ⟶ groupObjects Y` compatible with postcomposition on
     `simplicialObjectCategory`.
3. **HTT Corollary 7.2.2.6** (`AdmitsFiniteProducts`, `IsStableUnderFiniteProducts`,
   `isProductDiagram_fullSubcategory_ι_iff`, `isGroupObject_comp_fullSubcategory_ι_iff`,
   `isGroupObject_lift_fullSubcategory_iff`):
   - When a quasicategory `X` admits finite products and a full subcategory
     `Y = fullSubcategory X P` is closed under finite products, the inclusion `Y.ι : Y ⟶ X`
     preserves and reflects finite product cones and final vertices, `Y` admits finite products,
     and `U : SimplicialObjectIn Y` satisfies `IsGroupObject U` iff `IsGroupObject (U ≫ Y.ι)`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
  (IsFinal simplicialJoin simplicialJoinInl simplicialJoinInr simplicialJoinInl_naturality
   simplicialJoinInr_naturality simplicialJoinBifunctor nerveJoinIso nerveJoinIso_inl
   nerveJoinIso_inr)
open scoped CategoryTheory.Join CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

namespace GroupObjectProducts

noncomputable section

/-! ### Section 1: The two-point face-product cone and HTT Proposition 7.2.2.4 -/

private abbrev PairBaseCat : Type u := Discrete (ULift.{u} Bool)
private abbrev PointCat : Type u := ULift.{u} (Fin 1)

private def joinPairPointToFaceCospan :
    Join PairBaseCat.{u} PointCat.{u} ⥤ SimplicialObjectRestriction.FaceCospan.{u} where
  obj x :=
    match x with
    | .left ⟨⟨false⟩⟩ => AsSmall.up.obj WalkingCospan.left
    | .left ⟨⟨true⟩⟩ => AsSmall.up.obj WalkingCospan.right
    | .right _ => AsSmall.up.obj WalkingCospan.one
  map {x y} f :=
    match x, y, f with
    | .left bx, .left by', f => by
      have h : bx = by' := Discrete.ext (ULift.down f).eq
      subst h
      exact 𝟙 _
    | .right _, .right _, _ => 𝟙 _
    | .left ⟨⟨false⟩⟩, .right _, _ => AsSmall.up.map (WidePullbackShape.Hom.term WalkingPair.left)
    | .left ⟨⟨true⟩⟩, .right _, _ => AsSmall.up.map (WidePullbackShape.Hom.term WalkingPair.right)
    | .right _, .left _, f => (f : PEmpty).elim
  map_id x := by
    cases x with
    | left b =>
      rcases b with ⟨⟨b⟩⟩
      cases b <;> rfl
    | right _ => rfl
  map_comp {x y z} f g := by
    have : Quiver.IsThin SimplicialObjectRestriction.FaceCospan.{u} :=
      fun _ _ ↦ inferInstanceAs (Subsingleton (ULift (_ ⟶ _ : Type)))
    exact Subsingleton.elim _ _

private def faceCospanToJoinPairPoint :
    SimplicialObjectRestriction.FaceCospan.{u} ⥤ Join PairBaseCat.{u} PointCat.{u} where
  obj x :=
    match AsSmall.down.obj x with
    | .some .left => .left (Discrete.mk (ULift.up false))
    | .some .right => .left (Discrete.mk (ULift.up true))
    | .none => .right (ULift.up 0)
  map {x y} f := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    let f' : WidePullbackShape.Hom x y := f.down
    cases f' with
    | id _ => exact 𝟙 _
    | term j =>
      cases j
      · exact Join.edge (Discrete.mk (ULift.up false)) (ULift.up 0)
      · exact Join.edge (Discrete.mk (ULift.up true)) (ULift.up 0)
  map_id x := by
    rcases x with ⟨_ | (_ | _)⟩ <;> rfl
  map_comp {x y z} f g := by
    have : Quiver.IsThin (Join PairBaseCat.{u} PointCat.{u}) := by
      intro a b
      cases a <;> cases b <;> change Subsingleton (Join.Hom _ _) <;> unfold Join.Hom <;>
        infer_instance
    exact Subsingleton.elim _ _

private def joinPairPointIsoFaceCospanCat :
    Cat.of (Join PairBaseCat.{u} PointCat.{u}) ≅
      Cat.of SimplicialObjectRestriction.FaceCospan.{u} where
  hom := joinPairPointToFaceCospan.{u}.toCatHom
  inv := faceCospanToJoinPairPoint.{u}.toCatHom
  hom_inv_id := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun {x y} f ↦ ?_)
    · cases x with
      | left b =>
        rcases b with ⟨⟨_ | _⟩⟩ <;> rfl
      | right p =>
        rcases p with ⟨p⟩
        have hp : p = 0 := Subsingleton.elim _ _
        subst hp; rfl
    · have : Quiver.IsThin (Join PairBaseCat.{u} PointCat.{u}) := by
        intro a b
        cases a <;> cases b <;> change Subsingleton (Join.Hom _ _) <;> unfold Join.Hom <;>
          infer_instance
      exact Subsingleton.elim _ _
  inv_hom_id := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun {x y} f ↦ ?_)
    · rcases x with ⟨_ | (_ | _)⟩ <;> rfl
    · have : Quiver.IsThin SimplicialObjectRestriction.FaceCospan.{u} :=
        fun _ _ ↦ inferInstanceAs (Subsingleton (ULift (_ ⟶ _ : Type)))
      exact Subsingleton.elim _ _

/-- Canonical isomorphism `N(Discrete (ULift Bool)) ⋆ Δ⁰ ≅ N(FaceCospan)` identifying the two
discrete vertices with `WalkingCospan.left` (`false`) and `WalkingCospan.right` (`true`) and the
right cone point with `WalkingCospan.one`. -/
def pairJoinPointIsoFaceCospan :
    simplicialJoin (nerve (Discrete (ULift.{u} Bool))) (Δ[0] : SSet.{u}) ≅
      nerve SimplicialObjectRestriction.FaceCospan.{u} :=
  simplicialJoinBifunctor.mapIso ((Iso.refl _).prod (stdSimplex.isoNerve.{u} 0)) ≪≫
    (nerveJoinIso PairBaseCat.{u} PointCat.{u}).symm ≪≫
    nerveFunctor.mapIso joinPairPointIsoFaceCospanCat.{u}

private theorem pointNerveIso_hom_eq :
    (stdSimplex.isoNerve.{u} 0).hom =
      SSet.const (nerveVertex (ULift.up (0 : Fin 1))) := by
  apply (cancel_mono (stdSimplex.isoNerve.{u} 0).inv).1
  exact stdSimplex.isTerminalObj₀.hom_ext _ _

set_option backward.isDefEq.respectTransparency false in
private theorem simplicialJoinInr_pairJoinPointIsoFaceCospan :
    simplicialJoinInr (nerve PairBaseCat.{u}) (Δ[0] : SSet.{u}) ≫
      pairJoinPointIsoFaceCospan.{u}.hom =
      SSet.const (nerveVertex (AsSmall.up.obj WalkingCospan.one)) := by
  calc
    simplicialJoinInr (nerve PairBaseCat.{u}) (Δ[0] : SSet.{u}) ≫
        pairJoinPointIsoFaceCospan.{u}.hom
      = (simplicialJoinInr (nerve PairBaseCat.{u}) (Δ[0] : SSet.{u}) ≫
          simplicialJoinBifunctor.map
            (𝟙 (nerve PairBaseCat.{u}) ×ₘ (stdSimplex.isoNerve.{u} 0).hom)) ≫
          (nerveJoinIso PairBaseCat.{u} PointCat.{u}).inv ≫
          nerveMap joinPairPointToFaceCospan.{u} := by
        dsimp only [pairJoinPointIsoFaceCospan, Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom,
          Iso.refl_hom, Iso.symm_hom]
        simp only [Category.assoc]
        rfl
    _ = (stdSimplex.isoNerve.{u} 0).hom ≫
          (simplicialJoinInr (nerve PairBaseCat.{u}) (nerve PointCat.{u}) ≫
          (nerveJoinIso PairBaseCat.{u} PointCat.{u}).inv) ≫
          nerveMap joinPairPointToFaceCospan.{u} := by
        rw [simplicialJoinInr_naturality]
        simp only [Category.assoc]
    _ = (stdSimplex.isoNerve.{u} 0).hom ≫
          nerveMap (Join.inclRight PairBaseCat.{u} PointCat.{u}) ≫
          nerveMap joinPairPointToFaceCospan.{u} := by
        exact congrArg
          ((stdSimplex.isoNerve.{u} 0).hom ≫ · ≫ nerveMap joinPairPointToFaceCospan.{u})
          (nerveJoinIso_inr PairBaseCat.{u} PointCat.{u})
    _ = SSet.const (nerveVertex (AsSmall.up.obj WalkingCospan.one)) := by
        rw [pointNerveIso_hom_eq, ← Category.assoc, SSet.const_comp, SSet.const_comp]
        rfl

set_option backward.isDefEq.respectTransparency false in
private theorem isLimitDiagram_precomp_iso_iff {K K' E : SSet.{u}} (e : K' ≅ K)
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ E) :
    IsLimitDiagram q ↔
      IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ q) := by
  let q' := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ q
  let d₁ := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q
  let d₂ := simplicialJoinInr (Δ[0] : SSet.{u}) K' ≫ q'
  have hd : e.hom ≫ d₁ = d₂ := by
    dsimp only [d₁, d₂, q']
    rw [← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality, Category.assoc]
  let φ := simplicialOvercategoryChange d₁ e.hom (𝟙 E) (by rw [Category.comp_id, hd])
  let ψ := simplicialOvercategoryChange d₂ e.inv (𝟙 E)
    (by rw [Category.comp_id, ← hd, Iso.inv_hom_id_assoc])
  have hφψ : φ ≫ ψ = 𝟙 _ := by
    apply (simplicialOvercategoryHomEquiv d₁ _).injective
    apply Subtype.ext
    have h1 := (simplicialOvercategoryHomEquiv_change d₂ e.inv (𝟙 E)
      (by rw [Category.comp_id, ← hd, Iso.inv_hom_id_assoc]) φ).trans (by rw [Category.comp_id])
    have h2 := (simplicialOvercategoryHomEquiv_change d₁ e.hom (𝟙 E)
      (by rw [Category.comp_id, hd]) (𝟙 _)).trans (by rw [Category.comp_id])
    rw [Category.id_comp] at h2
    rw [h1, h2, ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, Iso.inv_hom_id]
    have hid : simplicialJoinBifunctor.map (𝟙 (simplicialOvercategory d₁) ×ₘ 𝟙 K) = 𝟙 _ := by
      rw [← prod_id]
      exact CategoryTheory.Functor.map_id simplicialJoinBifunctor (simplicialOvercategory d₁, K)
    rw [hid, Category.id_comp]
  have hψφ : ψ ≫ φ = 𝟙 _ := by
    apply (simplicialOvercategoryHomEquiv d₂ _).injective
    apply Subtype.ext
    have h1 := (simplicialOvercategoryHomEquiv_change d₁ e.hom (𝟙 E)
      (by rw [Category.comp_id, hd]) ψ).trans (by rw [Category.comp_id])
    have h2 := (simplicialOvercategoryHomEquiv_change d₂ e.inv (𝟙 E)
      (by rw [Category.comp_id, ← hd, Iso.inv_hom_id_assoc]) (𝟙 _)).trans (by rw [Category.comp_id])
    rw [Category.id_comp] at h2
    rw [h1, h2, ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, Iso.hom_inv_id]
    have hid : simplicialJoinBifunctor.map (𝟙 (simplicialOvercategory d₂) ×ₘ 𝟙 K') = 𝟙 _ := by
      rw [← prod_id]
      exact CategoryTheory.Functor.map_id simplicialJoinBifunctor (simplicialOvercategory d₂, K')
    rw [hid, Category.id_comp]
  let iso : simplicialOvercategory d₁ ≅ simplicialOvercategory d₂ := ⟨φ, ψ, hφψ, hψφ⟩
  let v := (simplicialOvercategoryVertexEquiv d₁).symm ⟨q, rfl⟩
  let v' := (simplicialOvercategoryVertexEquiv d₂).symm ⟨q', rfl⟩
  have hφv : iso.hom.app (op ⦋0⦌) v = v' := by
    apply (simplicialOvercategoryVertexEquiv d₂).injective
    apply Subtype.ext
    have hy : SSet.yonedaEquiv.symm (φ.app (op ⦋0⦌) v) = SSet.yonedaEquiv.symm v ≫ φ := by
      apply SSet.yonedaEquiv.injective; simp
    have h1 := (simplicialOvercategoryHomEquiv_change d₁ e.hom (𝟙 E)
      (by rw [Category.comp_id, hd]) (SSet.yonedaEquiv.symm v)).trans (by rw [Category.comp_id])
    have hv : (simplicialOvercategoryHomEquiv d₁ Δ[0] (SSet.yonedaEquiv.symm v)).val = q := by
      rw [← simplicialOvercategoryVertexEquiv_apply_val]
      exact congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv d₁) ⟨q, rfl⟩)
    have hv' : (simplicialOvercategoryVertexEquiv d₂ v').val = q' :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv d₂) ⟨q', rfl⟩)
    calc (simplicialOvercategoryVertexEquiv d₂ (iso.hom.app (op ⦋0⦌) v)).val
        = (simplicialOvercategoryHomEquiv d₂ Δ[0] (SSet.yonedaEquiv.symm (φ.app (op ⦋0⦌) v))).val :=
          simplicialOvercategoryVertexEquiv_apply_val _ _
      _ = (simplicialOvercategoryHomEquiv d₂ Δ[0] (SSet.yonedaEquiv.symm v ≫ φ)).val := by rw [hy]
      _ = q' := by rw [h1, hv]
      _ = (simplicialOvercategoryVertexEquiv d₂ v').val := hv'.symm
  have hL : IsLimitDiagram q ↔ IsFinal (simplicialOvercategory d₁) v := by
    have h := isInfinityLimit_iff_isLimitDiagram d₁ v
    have hvq : (simplicialOvercategoryVertexEquiv d₁ v).val = q :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv d₁) ⟨q, rfl⟩)
    rw [hvq] at h; exact h.symm
  have hR : IsLimitDiagram q' ↔ IsFinal (simplicialOvercategory d₂) v' := by
    have h := isInfinityLimit_iff_isLimitDiagram d₂ v'
    have hvq' : (simplicialOvercategoryVertexEquiv d₂ v').val = q' :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv d₂) ⟨q', rfl⟩)
    rw [hvq'] at h; exact h.symm
  rw [hL, hR, ← hφv]
  exact ⟨fun h ↦ h.map_iso iso, fun h ↦ by
    have h' := h.map_iso iso.symm
    change IsFinal (simplicialOvercategory d₁) (iso.inv.app (op ⦋0⦌) (iso.hom.app (op ⦋0⦌) v)) at h'
    rwa [Iso.hom_inv_id_app_apply] at h'⟩

/-- The two-point product cone `U(S) ← U_n → U(T)` obtained by restricting the face square
`SimplicialObjectRestriction.faceSquareDiagram U S T s h` to the two vertices `left` (`false`,
corresponding to `S`) and `right` (`true`, corresponding to `T`) of `FaceCospan`. -/
@[expose] def faceProductDiagram {X : SSet.{u}} (U : SimplicialObjectIn X)
    {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (h : S ∩ T = {s}) :
    simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete (ULift.{u} Bool))) ⟶ X :=
  simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        (simplicialJoinInl (nerve (Discrete (ULift.{u} Bool))) (Δ[0] : SSet.{u}) ≫
          pairJoinPointIsoFaceCospan.{u}.hom)) ≫
    SimplicialObjectRestriction.faceSquareDiagram U S T s h

/-- Postcomposition commutes with `faceProductDiagram`. -/
theorem faceProductDiagram_comp {X Y : SSet.{u}} (U : SimplicialObjectIn X) (f : X ⟶ Y)
    {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (h : S ∩ T = {s}) :
    faceProductDiagram (U ≫ f) S T s h = faceProductDiagram U S T s h ≫ f := by
  simp only [faceProductDiagram, SimplicialObjectRestriction.faceSquareDiagram_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- When `U₀` is final in `X`, the face square `faceSquareDiagram U S T s h` is a pullback
(limit diagram) if and only if the restricted two-point cone `faceProductDiagram U S T s h` is a
binary product diagram. -/
theorem isLimitDiagram_faceSquareDiagram_iff_isProductDiagram {X : SSet.{u}}
    (U : SimplicialObjectIn X) (hFin : IsFinal X (SSet.yonedaEquiv (U.degree 0)))
    {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (h : S ∩ T = {s}) :
    IsLimitDiagram (SimplicialObjectRestriction.faceSquareDiagram U S T s h) ↔
      IsProductDiagram (faceProductDiagram U S T s h) := by
  let q := simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ pairJoinPointIsoFaceCospan.{u}.hom) ≫
    SimplicialObjectRestriction.faceSquareDiagram U S T s h
  have h1 : IsLimitDiagram (SimplicialObjectRestriction.faceSquareDiagram U S T s h) ↔
      IsLimitDiagram q :=
    isLimitDiagram_precomp_iso_iff pairJoinPointIsoFaceCospan.{u} _
  have hCorner : SSet.yonedaEquiv
      (simplicialJoinInr (nerve PairBaseCat.{u}) (Δ[0] : SSet.{u}) ≫
        simplicialJoinInr (Δ[0] : SSet.{u})
          (simplicialJoin (nerve PairBaseCat.{u}) (Δ[0] : SSet.{u})) ≫ q) =
      SSet.yonedaEquiv (U.degree 0) := by
    dsimp only [q]
    rw [← Category.assoc (simplicialJoinInr (Δ[0] : SSet.{u}) _),
      simplicialJoinInr_naturality, ← Category.assoc, ← Category.assoc,
      simplicialJoinInr_pairJoinPointIsoFaceCospan, SSet.const_comp, SSet.const_comp,
      SSet.yonedaEquiv_const]
    have hfc := SimplicialObjectRestriction.faceSquareDiagram_corner U S T s h
    rw [← SimplicialObjectIn.yonedaEquiv_degree U 0] at hfc
    exact hfc
  have h2 : IsLimitDiagram q ↔
      IsLimitDiagram (simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ simplicialJoinInl (nerve PairBaseCat.{u}) (Δ[0] : SSet.{u})) ≫ q) :=
    isLimitDiagram_join_final_iff q (hCorner.symm ▸ hFin)
  have hq_eq : simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ simplicialJoinInl (nerve PairBaseCat.{u}) (Δ[0] : SSet.{u})) ≫ q =
      faceProductDiagram U S T s h := by
    dsimp only [q, faceProductDiagram]
    rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp]
  rw [hq_eq] at h2
  exact h1.trans h2

/-- **HTT Proposition 7.2.2.4.** Characterization of group objects via binary products: a
simplicial object `U : SimplicialObjectIn X` satisfies `IsGroupObject U` iff:
1. the degree-`0` vertex `U₀` is final in `X`, and
2. for every covering `S ∪ T = Finset.univ` in `Fin (n + 1)` with singleton overlap `S ∩ T = {s}`,
   the restricted cone `faceProductDiagram U S T s h` is a product diagram in `X`. -/
theorem isGroupObject_iff_isFinal_and_isProductDiagram {X : SSet.{u}}
    (U : SimplicialObjectIn X) :
    IsGroupObject U ↔
      IsFinal X (SSet.yonedaEquiv (U.degree 0)) ∧
        ∀ (n : ℕ) (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)),
          S ∪ T = Finset.univ → ∀ h : S ∩ T = {s},
            IsProductDiagram (faceProductDiagram U S T s h) := by
  rw [isGroupObject_iff, isGroupoidObject_iff_faceSquare]
  constructor
  · rintro ⟨hGpd, hFin⟩
    refine ⟨hFin, fun n S T s hST h ↦ ?_⟩
    exact (isLimitDiagram_faceSquareDiagram_iff_isProductDiagram U hFin S T s h).1
      (hGpd n S T s hST h)
  · rintro ⟨hFin, hProd⟩
    refine ⟨fun n S T s hST h ↦ ?_, hFin⟩
    exact (isLimitDiagram_faceSquareDiagram_iff_isProductDiagram U hFin S T s h).2
      (hProd n S T s hST h)

/-! ### Section 2: Finite-product preservation and HTT Corollary 7.2.2.5 -/

/-- A simplicial set `X` admits finite products when every finite discrete diagram in `X` admits
a product limit cone. -/
@[expose] def AdmitsFiniteProducts (X : SSet.{u}) : Prop :=
  ∀ (A : Type u) [Finite A] (d : nerve (Discrete A) ⟶ X),
    ∃ q : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶ X,
      simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (Discrete A)) ≫ q = d ∧ IsProductDiagram q

/-- A functor `f : X ⟶ Y` preserves finite products when postcomposition with `f` carries every
finite product diagram in `X` to a product diagram in `Y`. -/
@[expose] def PreservesFiniteProducts {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  ∀ (A : Type u) [Finite A]
    (q : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶ X),
    IsProductDiagram q → IsProductDiagram (q ≫ f)

private def isInitialNervePEmpty : IsInitial (nerve (Discrete PEmpty.{u + 1})) :=
  IsInitial.ofUniqueHom
    (fun Y ↦
      { app := fun _ ↦ ↾fun c ↦ (c.obj 0).as.elim
        naturality := fun _ _ _ ↦ by
          apply ConcreteCategory.hom_ext
          intro c
          exact (c.obj 0).as.elim })
    (fun _ _ ↦ by
      apply SSet.hom_ext
      intro _
      apply ConcreteCategory.hom_ext
      intro c
      exact (c.obj 0).as.elim)

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_simplicialOvercategoryProjection_pempty {X : SSet.{u}}
    (d : nerve (Discrete PEmpty.{u + 1}) ⟶ X) :
    IsIso (simplicialOvercategoryProjection d) := by
  let eBot : nerve (Discrete PEmpty.{u + 1}) ≅ ⊥_ SSet.{u} :=
    isInitialNervePEmpty.uniqueUpToIso initialIsInitial
  have hInlIso (T : SSet.{u}) : IsIso (simplicialJoinInl T (nerve (Discrete PEmpty.{u + 1}))) := by
    let : IsIso (simplicialJoinInl T (⊥_ SSet.{u})) :=
      LeanFormalizations.Quasicategories.isIso_simplicialJoinInl_initial T
    have hEq : simplicialJoinInl T (nerve (Discrete PEmpty.{u + 1})) =
        simplicialJoinInl T (⊥_ SSet.{u}) ≫
          simplicialJoinBifunctor.map (𝟙 T ×ₘ eBot.inv) := by
      rw [simplicialJoinInl_naturality, Category.id_comp]
    rw [hEq]
    have : IsIso (simplicialJoinBifunctor.map (𝟙 T ×ₘ eBot.inv)) :=
      inferInstanceAs (IsIso (simplicialJoinBifunctor.mapIso ((Iso.refl T).prod eBot.symm)).hom)
    exact IsIso.comp_isIso
  have := hInlIso X
  have := hInlIso (simplicialOvercategory d)
  let inv : X ⟶ simplicialOvercategory d :=
    (simplicialOvercategoryHomEquiv d X).symm
      ⟨inv (simplicialJoinInl X (nerve (Discrete PEmpty.{u + 1}))),
        isInitialNervePEmpty.hom_ext _ _⟩
  refine ⟨⟨inv, ?_, ?_⟩⟩
  · apply (simplicialOvercategoryHomEquiv d _).injective
    apply Subtype.ext
    apply (cancel_epi (simplicialJoinInl (simplicialOvercategory d)
      (nerve (Discrete PEmpty.{u + 1})))).1
    rw [← simplicialOvercategoryProjection_homEquiv, ← simplicialOvercategoryProjection_homEquiv,
      Category.id_comp, Category.assoc]
    have hinv : inv ≫ simplicialOvercategoryProjection d = 𝟙 X := by
      rw [simplicialOvercategoryProjection_homEquiv]
      dsimp only [inv]
      rw [Equiv.apply_symm_apply, IsIso.hom_inv_id]
    rw [hinv, Category.comp_id]
  · rw [simplicialOvercategoryProjection_homEquiv]
    dsimp only [inv]
    rw [Equiv.apply_symm_apply, IsIso.hom_inv_id]

set_option backward.isDefEq.respectTransparency false in
/-- An empty product diagram `Δ⁰ ⋆ N(Discrete PEmpty) ⟶ X` is a product (limit) diagram if and
only if its cone point is final in `X`. -/
theorem isProductDiagram_pempty_iff_isFinal {X : SSet.{u}}
    (q : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete PEmpty.{u + 1})) ⟶ X) :
    IsProductDiagram q ↔ IsFinal X (limitConeApex q) := by
  let d : nerve (Discrete PEmpty.{u + 1}) ⟶ X :=
    simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (Discrete PEmpty.{u + 1})) ≫ q
  have hIso : IsIso (simplicialOvercategoryProjection d) :=
    isIso_simplicialOvercategoryProjection_pempty d
  let e : simplicialOvercategory d ≅ X := asIso (simplicialOvercategoryProjection d)
  let v := (simplicialOvercategoryVertexEquiv d).symm ⟨q, rfl⟩
  have hLim : IsProductDiagram q ↔ IsFinal (simplicialOvercategory d) v := by
    have h := isInfinityLimit_iff_isLimitDiagram d v
    have hvq : (simplicialOvercategoryVertexEquiv d v).val = q :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv d) ⟨q, rfl⟩)
    rw [hvq] at h
    exact h.symm
  have hProj : e.hom.app (op ⦋0⦌) v = limitConeApex q := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp]
    change SSet.yonedaEquiv.symm v ≫ simplicialOvercategoryProjection d = _
    rw [simplicialOvercategoryProjection_homEquiv]
    have hvq : (simplicialOvercategoryHomEquiv d Δ[0] (SSet.yonedaEquiv.symm v)).val = q := by
      rw [← simplicialOvercategoryVertexEquiv_apply_val]
      exact congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv d) ⟨q, rfl⟩)
    rw [hvq, Equiv.symm_apply_apply]
  rw [hLim, ← hProj]
  exact ⟨fun h ↦ h.map_iso e, fun h ↦ by
    have h' := h.map_iso e.symm
    change IsFinal (simplicialOvercategory d) (e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) v)) at h'
    rwa [Iso.hom_inv_id_app_apply] at h'⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every functor preserving finite products preserves final objects (empty products). -/
theorem PreservesFiniteProducts.isFinal_map {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : PreservesFiniteProducts f) {t : X _⦋0⦌} (ht : IsFinal X t) :
    IsFinal Y (f.app (op ⦋0⦌) t) := by
  let q : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete PEmpty.{u + 1})) ⟶ X := SSet.const t
  have hApex : limitConeApex q = t := by
    change SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ SSet.const t) = t
    rw [SSet.comp_const, SSet.yonedaEquiv_const]
  have hq : IsProductDiagram q := (isProductDiagram_pempty_iff_isFinal q).2 (hApex.symm ▸ ht)
  have hqf : IsProductDiagram (q ≫ f) := hf PEmpty.{u + 1} q hq
  have hApexF : limitConeApex (q ≫ f) = f.app (op ⦋0⦌) t := by
    change SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ SSet.const t ≫ f) = _
    rw [SSet.const_comp, SSet.comp_const, SSet.yonedaEquiv_const]
  exact hApexF ▸ (isProductDiagram_pempty_iff_isFinal (q ≫ f)).1 hqf

/-- **HTT Corollary 7.2.2.5 (on objects).** Any functor `f : X ⟶ Y` preserving finite products
carries every group object of `X` to a group object of `Y`. -/
theorem IsGroupObject.comp_of_preservesFiniteProducts {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : PreservesFiniteProducts f) {U : SimplicialObjectIn X} (hU : IsGroupObject U) :
    IsGroupObject (U ≫ f) := by
  rw [isGroupObject_iff_isFinal_and_isProductDiagram] at hU ⊢
  refine ⟨?_, fun n S T s hST h ↦ ?_⟩
  · have hdeg : SSet.yonedaEquiv (SimplicialObjectIn.degree (U ≫ f) 0) =
        f.app (op ⦋0⦌) (SSet.yonedaEquiv (U.degree 0)) := by
      rw [SimplicialObjectIn.yonedaEquiv_degree, SimplicialObjectIn.yonedaEquiv_degree]
      rfl
    rw [hdeg]
    exact hf.isFinal_map hU.1
  · rw [faceProductDiagram_comp]
    exact hf (ULift.{u} Bool) (faceProductDiagram U S T s h) (hU.2 n S T s hST h)

/-- **HTT Corollary 7.2.2.5 (induced functor on `Grp`).** A functor `f : X ⟶ Y` preserving finite
products induces a functor `groupObjects X ⟶ groupObjects Y` compatible with postcomposition on
`simplicialObjectCategory`. -/
def groupObjectsMap {X Y : SSet.{u}} (f : X ⟶ Y) (hf : PreservesFiniteProducts f) :
    (groupObjects X : SSet.{u}) ⟶ (groupObjects Y : SSet.{u}) :=
  Subcomplex.lift ((groupObjects X).ι ≫ (ihom (simplexCategoryNerve.{u}).op).map f) (by
    refine range_le_fullSubcategory_of_vertices _ _ fun v ↦ ?_
    have hv : IsGroupObject (simplicialObjectVertexEquiv X v.val) :=
      (mem_groupObjects_obj_zero_iff v.val).1 v.property
    change IsGroupObject (simplicialObjectVertexEquiv Y
      (((ihom (simplexCategoryNerve.{u}).op).map f).app (op ⦋0⦌) v.val))
    have hcomp : simplicialObjectVertexEquiv Y
        (((ihom (simplexCategoryNerve.{u}).op).map f).app (op ⦋0⦌) v.val) =
        simplicialObjectVertexEquiv X v.val ≫ f := by
      have hy : SSet.yonedaEquiv.symm
          (((ihom (simplexCategoryNerve.{u}).op).map f).app (op ⦋0⦌) v.val) =
          SSet.yonedaEquiv.symm v.val ≫ (ihom (simplexCategoryNerve.{u}).op).map f := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      dsimp only [simplicialObjectVertexEquiv, Equiv.coe_fn_mk]
      rw [hy, MonoidalClosed.uncurry_natural_right, Category.assoc]
    rw [hcomp]
    exact IsGroupObject.comp_of_preservesFiniteProducts hf hv)

/-- The induced functor `groupObjectsMap f hf` commutes with the inclusions into simplicial
objects. -/
theorem groupObjectsMap_comp_ι {X Y : SSet.{u}} (f : X ⟶ Y) (hf : PreservesFiniteProducts f) :
    groupObjectsMap f hf ≫ (groupObjects Y).ι =
      (groupObjects X).ι ≫ (ihom (simplexCategoryNerve.{u}).op).map f :=
  Subcomplex.lift_ι _ _

/-! ### Section 3: Full subcategories stable under finite products and HTT Corollary 7.2.2.6 -/

/-- A full subcategory `P` of `X` is stable under finite products when the apex of every finite
product diagram in `X` whose base vertices satisfy `P` also satisfies `P`. -/
@[expose] def IsStableUnderFiniteProducts {X : SSet.{u}}
    (P : ObjectProperty X.HomotopyCategory) : Prop :=
  ∀ (A : Type u) [Finite A]
    (q : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶ X),
    IsProductDiagram q →
    (∀ a : A, P (SSet.HomotopyCategory.mk
      ((simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (Discrete A)) ≫ q).app (op ⦋0⦌)
        (discreteVertex a)))) →
    P (SSet.HomotopyCategory.mk (limitConeApex q))

set_option backward.isDefEq.respectTransparency false in
private theorem isLimitDiagram_postcomp_of_same_base {K C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D)
    {q r : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C}
    (hbase : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ r = simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q)
    (hq : IsLimitDiagram q) (hr : IsLimitDiagram r) (hrF : IsLimitDiagram (r ≫ F)) :
    IsLimitDiagram (q ≫ F) := by
  let p := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  let : (simplicialOvercategory (p ≫ F)).Quasicategory :=
    quasicategory_simplicialOvercategory (p ≫ F)
  let vq : (simplicialOvercategory p) _⦋0⦌ := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
  let vr : (simplicialOvercategory p) _⦋0⦌ := (simplicialOvercategoryVertexEquiv p).symm ⟨r, hbase⟩
  have hvr_val : (simplicialOvercategoryVertexEquiv p vr).val = r :=
    congrArg Subtype.val ((simplicialOvercategoryVertexEquiv p).apply_symm_apply ⟨r, hbase⟩)
  have hvq_val : (simplicialOvercategoryVertexEquiv p vq).val = q :=
    congrArg Subtype.val ((simplicialOvercategoryVertexEquiv p).apply_symm_apply ⟨q, rfl⟩)
  have hvq : IsFinal (simplicialOvercategory p) vq := by
    change IsInfinityLimit p vq
    rw [isInfinityLimit_iff_isLimitDiagram, hvq_val]
    exact hq
  have hvr : IsFinal (simplicialOvercategory p) vr := by
    change IsInfinityLimit p vr
    rw [isInfinityLimit_iff_isLimitDiagram, hvr_val]
    exact hr
  obtain ⟨htq⟩ := ((SimplicialMap.isHFinal_iff_isFinal vq).2 hvq).isTerminal_homotopyCategory
  obtain ⟨htr⟩ := ((SimplicialMap.isHFinal_iff_isFinal vr).2 hvr).isTerminal_homotopyCategory
  let e : SSet.HomotopyCategory.mk vr ≅ SSet.HomotopyCategory.mk vq := htr.uniqueUpToIso htq
  let post : simplicialOvercategory p ⟶ simplicialOvercategory (p ≫ F) :=
    simplicialOvercategoryPostcomp p F
  let eF : SSet.HomotopyCategory.mk (post.app (op ⦋0⦌) vr) ≅
      SSet.HomotopyCategory.mk (post.app (op ⦋0⦌) vq) :=
    (mapHomotopyCategory post).mapIso e
  have hpost_val (u : (simplicialOvercategory p) _⦋0⦌) :
      (simplicialOvercategoryVertexEquiv (p ≫ F) (post.app (op ⦋0⦌) u)).val =
        (simplicialOvercategoryVertexEquiv p u).val ≫ F := by
    have h1 : SSet.yonedaEquiv.symm (post.app (op ⦋0⦌) u) = SSet.yonedaEquiv.symm u ≫ post := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [simplicialOvercategoryVertexEquiv_apply_val, simplicialOvercategoryVertexEquiv_apply_val,
      h1, simplicialOvercategoryHomEquiv_postcomp]
  have hvrF : IsFinal (simplicialOvercategory (p ≫ F)) (post.app (op ⦋0⦌) vr) := by
    change IsInfinityLimit (p ≫ F) (post.app (op ⦋0⦌) vr)
    rw [isInfinityLimit_iff_isLimitDiagram, hpost_val vr, hvr_val]
    exact hrF
  have hvqF : IsFinal (simplicialOvercategory (p ≫ F)) (post.app (op ⦋0⦌) vq) :=
    (SimplicialMap.isHFinal_iff_isFinal _).1
      ((SimplicialMap.isHFinal_iff_of_homotopyCategoryIso eF).1
        ((SimplicialMap.isHFinal_iff_isFinal _).2 hvrF))
  have hlim : IsInfinityLimit (p ≫ F) (post.app (op ⦋0⦌) vq) := hvqF
  rw [isInfinityLimit_iff_isLimitDiagram, hpost_val vq, hvq_val] at hlim
  exact hlim

set_option backward.isDefEq.respectTransparency false in
/-- In a quasicategory `X` admitting finite products, the inclusion of any full subcategory
`Y = fullSubcategory X P` stable under finite products preserves and reflects all finite product
diagrams. -/
theorem isProductDiagram_fullSubcategory_ι_iff {X : SSet.{u}} [X.Quasicategory]
    (hX : AdmitsFiniteProducts X) {P : ObjectProperty X.HomotopyCategory}
    (hP : IsStableUnderFiniteProducts P) {A : Type u} [Finite A]
    (q : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶
      (fullSubcategory X P : SSet.{u})) :
    IsProductDiagram (q ≫ (fullSubcategory X P).ι) ↔ IsProductDiagram q := by
  let : (fullSubcategory X P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
  constructor
  · exact isLimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι P) q
  · intro hq
    let dY : nerve (Discrete A) ⟶ (fullSubcategory X P : SSet.{u}) :=
      simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (Discrete A)) ≫ q
    obtain ⟨rX, hrX_base, hrX_lim⟩ := hX A (dY ≫ (fullSubcategory X P).ι)
    have hrX_mem : ∀ a : A, P (SSet.HomotopyCategory.mk
        ((simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (Discrete A)) ≫ rX).app (op ⦋0⦌)
          (discreteVertex a))) := by
      intro a
      rw [hrX_base]
      exact (mem_fullSubcategory_obj_zero P _).1 (dY.app (op ⦋0⦌) (discreteVertex a)).property
    have hrX_apex : P (SSet.HomotopyCategory.mk (limitConeApex rX)) :=
      hP A rX hrX_lim hrX_mem
    have hrX_range : Subcomplex.range rX ≤ fullSubcategory X P := by
      refine simplicialJoin_range_le_fullSubcategory P rX ?_ ?_
      · apply range_le_fullSubcategory_of_vertices
        intro v
        have hv : v = stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
          apply stdSimplex.obj₀Equiv.injective
          exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
        subst hv
        exact hrX_apex
      · apply range_le_fullSubcategory_of_vertices
        intro v
        have hv : v = discreteVertex (v.obj 0).as :=
          CategoryTheory.Functor.ext (fun i ↦ by fin_cases i; rfl)
            (fun i j f ↦ by
              have hij : i = j := Subsingleton.elim (α := Fin 1) _ _
              subst hij
              obtain rfl : f = 𝟙 i := Subsingleton.elim _ _
              simp)
        rw [hv]
        exact hrX_mem (v.obj 0).as
    let r : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶
        (fullSubcategory X P : SSet.{u}) :=
      Subcomplex.lift rX hrX_range
    have hr_ι : r ≫ (fullSubcategory X P).ι = rX := Subcomplex.lift_ι rX hrX_range
    have hr_base : simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (Discrete A)) ≫ r = dY := by
      apply (cancel_mono (fullSubcategory X P).ι).1
      rw [Category.assoc, hr_ι, hrX_base]
    have hr_lim : IsProductDiagram r :=
      isLimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι P) r (hr_ι.symm ▸ hrX_lim)
    exact isLimitDiagram_postcomp_of_same_base (fullSubcategory X P).ι hr_base hq hr_lim
      (hr_ι.symm ▸ hrX_lim)

/-- The inclusion of a full subcategory stable under finite products (in a quasicategory admitting
finite products) preserves finite products. -/
theorem preservesFiniteProducts_fullSubcategory_ι {X : SSet.{u}} [X.Quasicategory]
    (hX : AdmitsFiniteProducts X) {P : ObjectProperty X.HomotopyCategory}
    (hP : IsStableUnderFiniteProducts P) :
    PreservesFiniteProducts (fullSubcategory X P).ι :=
  fun _ _ q hq ↦ (isProductDiagram_fullSubcategory_ι_iff hX hP q).2 hq

/-- A full subcategory stable under finite products (in a quasicategory admitting finite products)
itself admits finite products. -/
theorem admitsFiniteProducts_fullSubcategory {X : SSet.{u}} [X.Quasicategory]
    (hX : AdmitsFiniteProducts X) {P : ObjectProperty X.HomotopyCategory}
    (hP : IsStableUnderFiniteProducts P) :
    AdmitsFiniteProducts (fullSubcategory X P : SSet.{u}) := by
  let : (fullSubcategory X P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
  intro A _ d
  obtain ⟨rX, hrX_base, hrX_lim⟩ := hX A (d ≫ (fullSubcategory X P).ι)
  have hrX_mem : ∀ a : A, P (SSet.HomotopyCategory.mk
      ((simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (Discrete A)) ≫ rX).app (op ⦋0⦌)
        (discreteVertex a))) := by
    intro a
    rw [hrX_base]
    exact (mem_fullSubcategory_obj_zero P _).1 (d.app (op ⦋0⦌) (discreteVertex a)).property
  have hrX_range : Subcomplex.range rX ≤ fullSubcategory X P := by
    refine simplicialJoin_range_le_fullSubcategory P rX ?_ ?_
    · apply range_le_fullSubcategory_of_vertices
      intro v
      have hv : v = stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
        apply stdSimplex.obj₀Equiv.injective
        exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      subst hv
      exact hP A rX hrX_lim hrX_mem
    · apply range_le_fullSubcategory_of_vertices
      intro v
      have hv : v = discreteVertex (v.obj 0).as :=
        CategoryTheory.Functor.ext (fun i ↦ by fin_cases i; rfl)
          (fun i j f ↦ by
            have hij : i = j := Subsingleton.elim (α := Fin 1) _ _
            subst hij
            obtain rfl : f = 𝟙 i := Subsingleton.elim _ _
            exact (CategoryTheory.Functor.map_id v i).trans (by simp))
      rw [hv]
      exact hrX_mem (v.obj 0).as
  refine ⟨Subcomplex.lift rX hrX_range, ?_, ?_⟩
  · apply (cancel_mono (fullSubcategory X P).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, hrX_base]
  · exact isLimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι P) _
      ((Subcomplex.lift_ι rX hrX_range).symm ▸ hrX_lim)

set_option backward.isDefEq.respectTransparency false in
/-- In a quasicategory admitting finite products, an object of a full subcategory stable under
finite products is final in the subcategory if and only if it is final in the ambient
quasicategory. -/
theorem isFinal_fullSubcategory_ι_iff {X : SSet.{u}} [X.Quasicategory]
    (hX : AdmitsFiniteProducts X) {P : ObjectProperty X.HomotopyCategory}
    (hP : IsStableUnderFiniteProducts P) (y : (fullSubcategory X P : SSet.{u}) _⦋0⦌) :
    IsFinal (fullSubcategory X P : SSet.{u}) y ↔
      IsFinal X ((fullSubcategory X P).ι.app (op ⦋0⦌) y) := by
  let q : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete PEmpty.{u + 1})) ⟶
      (fullSubcategory X P : SSet.{u}) := SSet.const y
  have hApex : limitConeApex q = y := by
    change SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ SSet.const y) = y
    rw [SSet.comp_const, SSet.yonedaEquiv_const]
  have hApexι : limitConeApex (q ≫ (fullSubcategory X P).ι) =
      (fullSubcategory X P).ι.app (op ⦋0⦌) y := by
    change SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ SSet.const y ≫ (fullSubcategory X P).ι) = _
    rw [SSet.const_comp, SSet.comp_const, SSet.yonedaEquiv_const]
  rw [← hApexι, ← isProductDiagram_pempty_iff_isFinal (q ≫ (fullSubcategory X P).ι),
    isProductDiagram_fullSubcategory_ι_iff hX hP q, isProductDiagram_pempty_iff_isFinal q, hApex]

/-- **HTT Corollary 7.2.2.6.** In a quasicategory `X` admitting finite products, whenever a full
subcategory `Y = fullSubcategory X P` is closed under finite products, a simplicial object
`U : SimplicialObjectIn Y` satisfies `IsGroupObject U` iff `IsGroupObject (U ≫ Y.ι)`. -/
theorem isGroupObject_comp_fullSubcategory_ι_iff {X : SSet.{u}} [X.Quasicategory]
    (hX : AdmitsFiniteProducts X) {P : ObjectProperty X.HomotopyCategory}
    (hP : IsStableUnderFiniteProducts P)
    (U : SimplicialObjectIn (fullSubcategory X P : SSet.{u})) :
    IsGroupObject U ↔ IsGroupObject (U ≫ (fullSubcategory X P).ι) := by
  rw [isGroupObject_iff_isFinal_and_isProductDiagram,
    isGroupObject_iff_isFinal_and_isProductDiagram]
  have hdeg : SSet.yonedaEquiv (SimplicialObjectIn.degree (U ≫ (fullSubcategory X P).ι) 0) =
      (fullSubcategory X P).ι.app (op ⦋0⦌) (SSet.yonedaEquiv (U.degree 0)) := by
    rw [SimplicialObjectIn.yonedaEquiv_degree, SimplicialObjectIn.yonedaEquiv_degree]
    rfl
  rw [hdeg, isFinal_fullSubcategory_ι_iff hX hP]
  refine and_congr_right fun _ ↦ ?_
  refine forall_congr' fun n ↦ forall_congr' fun S ↦ forall_congr' fun T ↦
    forall_congr' fun s ↦ forall_congr' fun _ ↦ forall_congr' fun h ↦ ?_
  rw [faceProductDiagram_comp]
  exact (isProductDiagram_fullSubcategory_ι_iff hX hP (faceProductDiagram U S T s h)).symm

/-- **HTT Corollary 7.2.2.6 (lifted-diagram form).** When `X` admits finite products and
`Y = fullSubcategory X P` is closed under finite products, any `U : SimplicialObjectIn X`
factoring through `Y` satisfies `IsGroupObject (Subcomplex.lift U hU) ↔ IsGroupObject U`. -/
theorem isGroupObject_lift_fullSubcategory_iff {X : SSet.{u}} [X.Quasicategory]
    (hX : AdmitsFiniteProducts X) {P : ObjectProperty X.HomotopyCategory}
    (hP : IsStableUnderFiniteProducts P) {U : SimplicialObjectIn X}
    (hU : Subcomplex.range U ≤ fullSubcategory X P) :
    IsGroupObject (Subcomplex.lift U hU) ↔ IsGroupObject U := by
  rw [isGroupObject_comp_fullSubcategory_ι_iff hX hP, Subcomplex.lift_ι]

end

end GroupObjectProducts

end HigherToposTheory
