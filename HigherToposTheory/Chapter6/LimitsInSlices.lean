module

public import HigherToposTheory.Chapter6.SliceConnectivity
public import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity
import all HigherToposTheory.Chapter6.SliceConnectivity

/-!
# Limits in slices

Let `p : L ⟶ C` be a diagram. A diagram `k : K ⟶ C_{/p}` is the same thing as a map
`K ⋆ L ⟶ C` which restricts to `p`, by
[HTT Proposition 1.2.9.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=60), and the slice of
`C_{/p}` over `k` is the slice of `C` over that map. Hence a cone `Δ⁰ ⋆ K ⟶ C_{/p}` is a limit cone
exactly when the corresponding cone `Δ⁰ ⋆ (K ⋆ L) ⟶ C` is one. For `L = Δ⁰` this says that a limit
of `K` in the slice over an object `z` is a limit in `C` of the diagram on `K ⋆ Δ⁰` with final value
`z`. Unlike HTT Proposition 1.2.13.8, which treats colimits in `C_{/z}`, the shape changes.

## Main results

- `iteratedOvercategoryJoinIso`: the isomorphism `(C_{/p})_{/k} ≅ C_{/(K ⋆ L)}`.
- `isLimitDiagram_overcategory_iff`: limit cones in a slice are limit cones in the ambient
  simplicial set.
- `exists_limitDiagram_overcategory`: a limit cone in the ambient simplicial set gives one in the
  slice.
- `isLimitDiagram_comp_simplicialOvercategoryChange` and `isLimitDiagram_comp_pointSliceMap`: a
  functor `F` that preserves the ambient limit cone of a cone in a slice preserves the cone itself,
  as a cone in the slice of the target.
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal simplicialJoinAssociator
  simplicialJoinAssociator_naturality simplicialJoinMapInr_comp_associator)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

variable {K L C D : SSet.{u}}

/-- The map `K ⋆ L ⟶ C` corresponding to a diagram `k : K ⟶ C_{/p}` in the slice over a diagram
`p : L ⟶ C`. -/
def overcategoryJoinDiagram (p : L ⟶ C) (k : K ⟶ simplicialOvercategory p) :
    simplicialJoin K L ⟶ C :=
  (simplicialOvercategoryHomEquiv p K k).val

/-- The joined diagram is the underlying map returned by the slice Hom equivalence. -/
theorem overcategoryJoinDiagram_eq (p : L ⟶ C) (k : K ⟶ simplicialOvercategory p) :
    overcategoryJoinDiagram p k = (simplicialOvercategoryHomEquiv p K k).val := by
  simp only [overcategoryJoinDiagram]

/-- The map corresponding to a diagram in `C_{/p}` restricts to `p`. -/
@[reassoc]
theorem simplicialJoinInr_overcategoryJoinDiagram (p : L ⟶ C) (k : K ⟶ simplicialOvercategory p) :
    simplicialJoinInr K L ≫ overcategoryJoinDiagram p k = p :=
  (simplicialOvercategoryHomEquiv p K k).property

/-- The map corresponding to a diagram in `C_{/p}` restricts on `K` to the underlying diagram. -/
@[reassoc]
theorem simplicialJoinInl_overcategoryJoinDiagram (p : L ⟶ C) (k : K ⟶ simplicialOvercategory p) :
    simplicialJoinInl K L ≫ overcategoryJoinDiagram p k =
      k ≫ simplicialOvercategoryProjection p :=
  (simplicialOvercategoryProjection_homEquiv p k).symm

theorem overcategoryJoinDiagram_comp {T : SSet.{u}} (p : L ⟶ C) (f : T ⟶ K)
    (k : K ⟶ simplicialOvercategory p) :
    overcategoryJoinDiagram p (f ≫ k) =
      simplicialJoinBifunctor.map (f ×ₘ 𝟙 L) ≫ overcategoryJoinDiagram p k :=
  simplicialOvercategoryHomEquiv_naturality p f k

/-- The associator `(X ⋆ Y) ⋆ Z ≅ X ⋆ (Y ⋆ Z)` of the join of simplicial sets. -/
private abbrev joinAssoc (X Y Z : SSet.{u}) :
    simplicialJoin (simplicialJoin X Y) Z ≅ simplicialJoin X (simplicialJoin Y Z) :=
  simplicialJoinAssociator X Y Z

private theorem mapInr_joinAssoc (X Y Z : SSet.{u}) :
    simplicialJoinBifunctor.map (simplicialJoinInr X Y ×ₘ 𝟙 Z) ≫ (joinAssoc X Y Z).hom =
      simplicialJoinInr X (simplicialJoin Y Z) :=
  simplicialJoinMapInr_comp_associator X Y Z

private theorem inr_joinAssoc (X Y Z : SSet.{u}) :
    simplicialJoinInr (simplicialJoin X Y) Z ≫ (joinAssoc X Y Z).hom =
      simplicialJoinInr Y Z ≫ simplicialJoinInr X (simplicialJoin Y Z) := by
  rw [← mapInr_joinAssoc, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]

private theorem inr_joinAssoc_inv (X Y Z : SSet.{u}) :
    simplicialJoinInr X (simplicialJoin Y Z) ≫ (joinAssoc X Y Z).inv =
      simplicialJoinBifunctor.map (simplicialJoinInr X Y ×ₘ 𝟙 Z) := by
  rw [Iso.comp_inv_eq]
  exact (mapInr_joinAssoc X Y Z).symm

private theorem joinAssoc_inv_naturality {X X' : SSet.{u}} (f : X ⟶ X') (Y Z : SSet.{u}) :
    (joinAssoc X Y Z).inv ≫
        simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (f ×ₘ 𝟙 Y) ×ₘ 𝟙 Z) =
      simplicialJoinBifunctor.map (f ×ₘ 𝟙 (simplicialJoin Y Z)) ≫ (joinAssoc X' Y Z).inv := by
  have h : simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (f ×ₘ 𝟙 Y) ×ₘ 𝟙 Z) ≫
      (joinAssoc X' Y Z).hom = (joinAssoc X Y Z).hom ≫
        simplicialJoinBifunctor.map (f ×ₘ simplicialJoinBifunctor.map (𝟙 Y ×ₘ 𝟙 Z)) :=
    simplicialJoinAssociator_naturality f (𝟙 Y) (𝟙 Z)
  simp only [← prod_id, CategoryTheory.Functor.map_id] at h
  rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Maps into the slice of `C_{/p}` over `k` are maps into the slice of `C` over the map
`K ⋆ L ⟶ C` corresponding to `k`. -/
private def iteratedProbe (p : L ⟶ C) (k : K ⟶ simplicialOvercategory p) (T : SSet.{u}) :
    (T ⟶ simplicialOvercategory k) ≃
      (T ⟶ simplicialOvercategory (overcategoryJoinDiagram p k)) := by
  refine (simplicialOvercategoryHomEquiv k T).trans (Equiv.trans ?_
    (simplicialOvercategoryHomEquiv (overcategoryJoinDiagram p k) T).symm)
  refine
    { toFun := fun g ↦ ⟨(joinAssoc T K L).inv ≫ overcategoryJoinDiagram p g.val, by
        rw [← Category.assoc, inr_joinAssoc_inv, ← overcategoryJoinDiagram_comp, g.property]⟩
      invFun := fun h ↦ ⟨(simplicialOvercategoryHomEquiv p (simplicialJoin T K)).symm
          ⟨(joinAssoc T K L).hom ≫ h.val, by
            rw [← Category.assoc, inr_joinAssoc, Category.assoc, h.property,
              simplicialJoinInr_overcategoryJoinDiagram]⟩, by
        apply (simplicialOvercategoryHomEquiv p K).injective
        apply Subtype.ext
        rw [simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply, ← Category.assoc,
          mapInr_joinAssoc]
        exact h.property⟩
      left_inv := fun g ↦ by
        apply Subtype.ext
        apply (simplicialOvercategoryHomEquiv p _).injective
        apply Subtype.ext
        dsimp only
        rw [Equiv.apply_symm_apply]
        exact Iso.hom_inv_id_assoc _ _
      right_inv := fun h ↦ by
        apply Subtype.ext
        dsimp only [overcategoryJoinDiagram]
        rw [Equiv.apply_symm_apply]
        exact Iso.inv_hom_id_assoc _ _ }

private theorem iteratedProbe_val (p : L ⟶ C) (k : K ⟶ simplicialOvercategory p) {T : SSet.{u}}
    (g : T ⟶ simplicialOvercategory k) :
    overcategoryJoinDiagram _ (iteratedProbe p k T g) =
      (joinAssoc T K L).inv ≫
        overcategoryJoinDiagram p (overcategoryJoinDiagram k g) := by
  change ((simplicialOvercategoryHomEquiv _ _)
    ((simplicialOvercategoryHomEquiv _ _).symm _)).val = _
  rw [Equiv.apply_symm_apply]
  rfl

private theorem iteratedProbe_naturality (p : L ⟶ C) (k : K ⟶ simplicialOvercategory p)
    {T U : SSet.{u}} (f : T ⟶ U) (g : U ⟶ simplicialOvercategory k) :
    iteratedProbe p k T (f ≫ g) = f ≫ iteratedProbe p k U g := by
  apply (simplicialOvercategoryHomEquiv _ T).injective
  apply Subtype.ext
  change overcategoryJoinDiagram _ _ = overcategoryJoinDiagram _ _
  have h := joinAssoc_inv_naturality f K L
  rw [overcategoryJoinDiagram_comp, iteratedProbe_val, iteratedProbe_val,
    overcategoryJoinDiagram_comp, ← Category.assoc, ← h, Category.assoc]
  exact congrArg (_ ≫ ·) (overcategoryJoinDiagram_comp p _ _)

/-- **Iterated slices.** Let `k : K ⟶ C_{/p}` be a diagram in the slice over a diagram
`p : L ⟶ C`. The slice of `C_{/p}` over `k` is the slice of `C` over the map `K ⋆ L ⟶ C`
corresponding to `k`. -/
def iteratedOvercategoryJoinIso (p : L ⟶ C) (k : K ⟶ simplicialOvercategory p) :
    simplicialOvercategory k ≅ simplicialOvercategory (overcategoryJoinDiagram p k) where
  hom := iteratedProbe p k _ (𝟙 _)
  inv := (iteratedProbe p k _).symm (𝟙 _)
  hom_inv_id := by
    apply (iteratedProbe p k _).injective
    rw [iteratedProbe_naturality, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← iteratedProbe_naturality, Category.comp_id, Equiv.apply_symm_apply]

private theorem overcategoryJoinDiagram_iteratedOvercategoryJoinIso (p : L ⟶ C)
    (k : K ⟶ simplicialOvercategory p) {T : SSet.{u}} (g : T ⟶ simplicialOvercategory k) :
    overcategoryJoinDiagram _ (g ≫ (iteratedOvercategoryJoinIso p k).hom) =
      (joinAssoc T K L).inv ≫
        overcategoryJoinDiagram p (overcategoryJoinDiagram k g) := by
  rw [← iteratedProbe_val, iteratedOvercategoryJoinIso, ← iteratedProbe_naturality,
    Category.comp_id]

/-- The cone `Δ⁰ ⋆ (K ⋆ L) ⟶ C` corresponding to a cone `Δ⁰ ⋆ K ⟶ C_{/p}` in the slice over a
diagram `p : L ⟶ C`. -/
def overcategoryAmbientCone (p : L ⟶ C)
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ simplicialOvercategory p) :
    simplicialJoin (Δ[0] : SSet.{u}) (simplicialJoin K L) ⟶ C :=
  (joinAssoc (Δ[0] : SSet.{u}) K L).inv ≫ overcategoryJoinDiagram p q

/-- The ambient cone is the map corresponding to the cone in the slice, up to reassociation. -/
theorem overcategoryAmbientCone_eq (p : L ⟶ C)
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ simplicialOvercategory p) :
    overcategoryAmbientCone p q =
      (simplicialJoinAssociator (Δ[0] : SSet.{u}) K L).inv ≫ overcategoryJoinDiagram p q := by
  rfl

/-- The base of the ambient cone corresponds to the base of the cone in the slice. -/
theorem simplicialJoinInr_overcategoryAmbientCone (p : L ⟶ C)
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ simplicialOvercategory p) :
    simplicialJoinInr _ _ ≫ overcategoryAmbientCone p q =
      overcategoryJoinDiagram p (simplicialJoinInr _ _ ≫ q) := by
  rw [overcategoryAmbientCone, ← Category.assoc, inr_joinAssoc_inv, overcategoryJoinDiagram_comp]

private theorem isFinal_iff_of_iso {X Y : SSet.{u}} (e : X ≅ Y) (x : X _⦋0⦌) :
    IsFinal Y (e.hom.app (op ⦋0⦌) x) ↔ IsFinal X x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_iso e⟩
  have h' := h.map_iso e.symm
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) x
  change e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x) = x at he
  rwa [Iso.symm_hom, he] at h'

/-- **Limits in slices.** A cone `q : Δ⁰ ⋆ K ⟶ C_{/p}` in the slice over a diagram `p : L ⟶ C` is a
limit cone exactly when the corresponding cone `Δ⁰ ⋆ (K ⋆ L) ⟶ C` is a limit cone. -/
theorem isLimitDiagram_overcategory_iff (p : L ⟶ C)
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ simplicialOvercategory p) :
    IsLimitDiagram q ↔ IsLimitDiagram (overcategoryAmbientCone p q) := by
  let k := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q
  let e := iteratedOvercategoryJoinIso p k
  let c := (simplicialOvercategoryVertexEquiv k).symm ⟨q, rfl⟩
  have hc : overcategoryJoinDiagram k (SSet.yonedaEquiv.symm c) = q := by
    rw [overcategoryJoinDiagram, ← simplicialOvercategoryVertexEquiv_apply_val,
      Equiv.apply_symm_apply]
  have hval : (simplicialOvercategoryVertexEquiv _ (e.hom.app (op ⦋0⦌) c)).val =
      overcategoryAmbientCone p q := by
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp]
    refine (overcategoryJoinDiagram_iteratedOvercategoryJoinIso p k _).trans ?_
    rw [hc, overcategoryAmbientCone]
  rw [← hval, ← isInfinityLimit_iff_isLimitDiagram]
  exact (isFinal_iff_of_iso e c).symm

/-- **Limits in slices exist.** Let `k : K ⟶ C_{/p}` be a diagram in the slice over a diagram
`p : L ⟶ C`. A limit cone `r` in `C` of the corresponding map `K ⋆ L ⟶ C` is the ambient cone of a
limit cone of `k`. -/
theorem exists_limitDiagram_overcategory (p : L ⟶ C) (k : K ⟶ simplicialOvercategory p)
    {r : simplicialJoin (Δ[0] : SSet.{u}) (simplicialJoin K L) ⟶ C}
    (hr : simplicialJoinInr _ _ ≫ r = overcategoryJoinDiagram p k) (hlim : IsLimitDiagram r) :
    ∃ q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ simplicialOvercategory p,
      simplicialJoinInr _ _ ≫ q = k ∧ overcategoryAmbientCone p q = r ∧ IsLimitDiagram q := by
  let q := (simplicialOvercategoryHomEquiv p (simplicialJoin (Δ[0] : SSet.{u}) K)).symm
    ⟨(joinAssoc (Δ[0] : SSet.{u}) K L).hom ≫ r, by
      rw [← Category.assoc, inr_joinAssoc, Category.assoc, hr,
        simplicialJoinInr_overcategoryJoinDiagram]⟩
  have hq : overcategoryJoinDiagram p q = (joinAssoc (Δ[0] : SSet.{u}) K L).hom ≫ r := by
    rw [overcategoryJoinDiagram, Equiv.apply_symm_apply]
  have hqr : overcategoryAmbientCone p q = r := by
    rw [overcategoryAmbientCone, hq]
    exact Iso.inv_hom_id_assoc _ _
  refine ⟨q, ?_, hqr, (isLimitDiagram_overcategory_iff p q).2 (hqr ▸ hlim)⟩
  apply (simplicialOvercategoryHomEquiv p K).injective
  apply Subtype.ext
  change overcategoryJoinDiagram p _ = overcategoryJoinDiagram p _
  rw [← simplicialJoinInr_overcategoryAmbientCone, hqr, hr]

/-- The cone in `D` of the image of a cone in `C_{/p}` under a change of slices is the image of the
cone in `C`. -/
theorem overcategoryAmbientCone_change (p : L ⟶ C) {r : L ⟶ D} (F : C ⟶ D)
    (h : 𝟙 L ≫ p ≫ F = r)
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ simplicialOvercategory p) :
    overcategoryAmbientCone r (q ≫ simplicialOvercategoryChange p (𝟙 L) F h) =
      overcategoryAmbientCone p q ≫ F := by
  have hd : overcategoryJoinDiagram r (q ≫ simplicialOvercategoryChange p (𝟙 L) F h) =
      overcategoryJoinDiagram p q ≫ F := by
    refine (simplicialOvercategoryHomEquiv_change p (𝟙 L) F h q).trans ?_
    rw [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  rw [overcategoryAmbientCone, overcategoryAmbientCone, hd, Category.assoc]

/-- A map `F : C ⟶ D` carries a limit cone in the slice `C_{/p}` to a limit cone in the slice of
`D` over `p ≫ F` as soon as it preserves the corresponding limit cone in `C`. -/
theorem isLimitDiagram_comp_simplicialOvercategoryChange (p : L ⟶ C) {r : L ⟶ D} (F : C ⟶ D)
    (h : 𝟙 L ≫ p ≫ F = r) {q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ simplicialOvercategory p}
    (hq : IsLimitDiagram q)
    (hF : IsLimitDiagram (overcategoryAmbientCone p q) →
      IsLimitDiagram (overcategoryAmbientCone p q ≫ F)) :
    IsLimitDiagram (q ≫ simplicialOvercategoryChange p (𝟙 L) F h) := by
  rw [isLimitDiagram_overcategory_iff, overcategoryAmbientCone_change]
  exact hF ((isLimitDiagram_overcategory_iff p q).1 hq)

/-- The map induced by `F` on slices lies over `F`. -/
@[reassoc]
theorem pointSliceMap_projection (F : C ⟶ D) (z : C _⦋0⦌) :
    pointSliceMap F z ≫ simplicialOvercategoryProjection _ =
      simplicialOvercategoryProjection _ ≫ F :=
  simplicialOvercategoryChange_projection _ _ _ _

/-- **Functors on slices preserve limits.** Let `F : C ⟶ D` be a map and `z` a vertex of `C`. If `F`
preserves limit cones of shape `K ⋆ Δ⁰`, then the map of slices `C_{/z} ⟶ D_{/F(z)}` preserves limit
cones of shape `K`. -/
theorem isLimitDiagram_comp_pointSliceMap (F : C ⟶ D) (z : C _⦋0⦌)
    {q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶
      simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)}
    (hq : IsLimitDiagram q)
    (hF : ∀ r : simplicialJoin (Δ[0] : SSet.{u}) (simplicialJoin K (Δ[0] : SSet.{u})) ⟶ C,
      IsLimitDiagram r → IsLimitDiagram (r ≫ F)) :
    IsLimitDiagram (q ≫ pointSliceMap F z) :=
  isLimitDiagram_comp_simplicialOvercategoryChange _ F _ hq (hF _)

end

end HigherToposTheory
