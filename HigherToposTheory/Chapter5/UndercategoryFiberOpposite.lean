module

public import HigherToposTheory.Chapter2.LocallyCartesianCriterion
public import HigherToposTheory.Chapter4.FiberwiseKanExtensionOpposite
public import HigherToposTheory.Chapter5.UndercategoryMappingFiber
import all HigherToposTheory.Chapter2.RightMappingSpaces
import all HigherToposTheory.Chapter4.OppositeRelativeKanExtensions

/-!
# Fibres of undercategories and of overcategories of the opposite

Let `p : K ⟶ C` be a diagram and `x` a vertex of `C`. The opposite of the fibre of `C_{p/}` over `x`
is the fibre of an overcategory of `C.op` over the opposite vertex. We allow a simplicial set `D`
isomorphic to `C.op` and a diagram shape `L` isomorphic to `K.op`.

- `undercategoryFiberOpIso`: the isomorphism.
- `undercategoryFiberOpIso_homEquiv`: it is given by the opposite of join maps.
- `undercategoryFiberOpIso_restrict`: it is compatible with the restriction of the diagram.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (simplicialJoinOpIso simplicialJoinOpIso_naturality)
open HigherToposTheory.FiberwiseKanMap (oppositePoint oppositeSpatialFiberIso
  oppositeSpatialFiberIso_hom_fst oppositeSpatialFiberIso_hom_fst_assoc)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private abbrev joinMap {X Y X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    simplicialJoin X Y ⟶ simplicialJoin X' Y' :=
  simplicialJoinBifunctor.map (f ×ₘ g)

/-- The opposite of a join is the join of the opposites in the other order. -/
abbrev oppositeJoinSwapIso (X Y : SSet.{u}) : (simplicialJoin X Y).op ≅ simplicialJoin Y.op X.op :=
  simplicialJoinOpIso X Y

section Change

variable {K L C D : SSet.{u}} (p : K ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C)

private theorem overcategoryFiberChange_inverse (i : L ≅ K) (e : C ≅ D) :
    simplicialOvercategoryFiberChange p i.hom e.hom rfl x ≫
      simplicialOvercategoryFiberChange (i.hom ≫ p ≫ e.hom) i.inv e.inv rfl (x ≫ e.hom) ≫
        (simplicialOvercategoryFiberCongr (by simp) (by simp)).hom = 𝟙 _ := by
  apply simplicialOvercategoryFiber_hom_ext
  rw [← Category.assoc, simplicialOvercategoryFiberHomEquiv_congr_hom,
    simplicialOvercategoryFiberHomEquiv_change]
  rw [← Category.id_comp (simplicialOvercategoryFiberChange p i.hom e.hom rfl x),
    simplicialOvercategoryFiberHomEquiv_change]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← Functor.map_comp_assoc, prod_comp, Iso.inv_hom_id, Category.comp_id]
  exact (congrArg (· ≫ _) (simplicialJoinBifunctor.map_id _)).trans (Category.id_comp _)

private theorem isIso_of_splittings {E : Type*} [Category* E] {P Q R S T : E} {a : P ⟶ Q}
    {b : Q ⟶ R} {c : R ⟶ S} {d : R ⟶ T} {f : S ⟶ P} {g : T ⟶ Q} [IsIso c] (h₁ : a ≫ b ≫ c ≫ f = 𝟙 P)
    [IsIso f] (h₂ : b ≫ d ≫ g = 𝟙 Q) : IsIso a := by
  have : IsSplitMono b := ⟨⟨⟨_, h₂⟩⟩⟩
  have : IsSplitEpi (b ≫ c ≫ f) := ⟨⟨⟨_, h₁⟩⟩⟩
  have : IsIso (b ≫ c ≫ f) := isIso_of_mono_of_isSplitEpi _
  rw [show a = inv (b ≫ c ≫ f) from IsIso.eq_inv_of_inv_hom_id h₁]
  infer_instance

private theorem isIso_overcategoryFiberChange (i : L ≅ K) (e : C ≅ D) :
    IsIso (simplicialOvercategoryFiberChange p i.hom e.hom rfl x) :=
  isIso_of_splittings (f := 𝟙 _) ((congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _))).trans
    (overcategoryFiberChange_inverse p x i e))
    (overcategoryFiberChange_inverse (i.hom ≫ p ≫ e.hom) (x ≫ e.hom) i.symm e.symm)

variable {p x}

/-- The fibre of an undercategory of `C` over a vertex, as the opposite of a fibre of an
overcategory of `D ≅ C.op`. -/
def undercategoryFiberOpIso (i : L ≅ K.op) (e : C.op ≅ D) {p' : L ⟶ D} {x' : (Δ[0] : SSet.{u}) ⟶ D}
    (hp : i.hom ≫ opFunctor.map p ≫ e.hom = p') (hx : oppositePoint x ≫ e.hom = x') :
    (simplicialUndercategoryFiber p x).op ≅ simplicialOvercategoryFiber p' x' :=
  letI := isIso_overcategoryFiberChange (opFunctor.map p) (oppositePoint x) i e
  oppositeSpatialFiberIso (simplicialUndercategoryProjection p) x ≪≫
    asIso (pullback.map _ _ (simplicialOvercategoryProjection (opFunctor.map p)) (oppositePoint x)
      (simplicialUndercategoryOpIso p).hom (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, PointwiseKanExtension.oppositeUndercategory_projection])
      (by simp)) ≪≫
    asIso (simplicialOvercategoryFiberChange (opFunctor.map p) i.hom e.hom rfl (oppositePoint x)) ≪≫
      simplicialOvercategoryFiberCongr hp hx

/-- On a map `g : T ⟶ C_{p/} ×_C {x}` with join map `K ⋆ T ⟶ C`, the isomorphism is given by the
opposite join map `T.op ⋆ K.op ⟶ C.op`. -/
theorem undercategoryFiberOpIso_homEquiv (i : L ≅ K.op) (e : C.op ≅ D) {p' : L ⟶ D}
    {x' : (Δ[0] : SSet.{u}) ⟶ D} (hp : i.hom ≫ opFunctor.map p ≫ e.hom = p')
    (hx : oppositePoint x ≫ e.hom = x') {T : SSet.{u}} (g : T ⟶ simplicialUndercategoryFiber p x) :
    (simplicialOvercategoryFiberHomEquiv p' x' T.op
      (opFunctor.map g ≫ (undercategoryFiberOpIso i e hp hx).hom)).val =
      simplicialJoinBifunctor.map (𝟙 T.op ×ₘ i.hom) ≫ (oppositeJoinSwapIso K T).inv ≫
        opFunctor.map (simplicialUndercategoryHomEquiv p T (g ≫ pullback.fst _ _)).val ≫ e.hom := by
  rw [undercategoryFiberOpIso, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, ← Category.assoc,
    ← Category.assoc, ← Category.assoc, simplicialOvercategoryFiberHomEquiv_congr_hom,
    asIso_hom, asIso_hom, simplicialOvercategoryFiberHomEquiv_change]
  refine congrArg (simplicialJoinBifunctor.map (𝟙 T.op ×ₘ i.hom) ≫ ·) ?_
  refine Eq.trans (congrArg (· ≫ e.hom) ?_) (Category.assoc _ _ _)
  refine Eq.trans ?_ (PointwiseKanExtension.oppositeUndercategory_homEquiv p (g ≫ pullback.fst _ _))
  change (simplicialOvercategoryHomEquiv (opFunctor.map p) T.op ((_ ≫ _) ≫
    pullback.fst (simplicialOvercategoryProjection _) (oppositePoint x))).val = _
  refine congrArg (fun k ↦ (simplicialOvercategoryHomEquiv (opFunctor.map p) T.op k).val) ?_
  rw [Category.assoc, pullback.map, pullback.lift_fst, Category.assoc,
    oppositeSpatialFiberIso_hom_fst_assoc, Functor.map_comp, Category.assoc]

/-- The isomorphism is compatible with the restriction of the diagram. -/
theorem undercategoryFiberOpIso_restrict {A B : SSet.{u}} (i : L ≅ K.op) (e : C.op ≅ D) {p' : L ⟶ D}
    {x' : (Δ[0] : SSet.{u}) ⟶ D} (hp : i.hom ≫ opFunctor.map p ≫ e.hom = p')
    (hx : oppositePoint x ≫ e.hom = x') (k : A ⟶ K) (k' : B ⟶ L) (j : B ≅ A.op)
    (hk : k' ≫ i.hom = j.hom ≫ opFunctor.map k) {r' : B ⟶ D} (hr : k' ≫ p' = r') :
    (undercategoryFiberOpIso i e hp hx).hom ≫ simplicialOvercategoryFiberRestrict k' hr x' =
      opFunctor.map (simplicialUndercategoryFiberRestrict p k x) ≫
        (undercategoryFiberOpIso j e (p := k ≫ p) (x := x) (p' := r') (by
          rw [Functor.map_comp, Category.assoc, ← reassoc_of% hk, hp, hr]) hx).hom := by
  apply simplicialOvercategoryFiber_hom_ext
  rw [undercategoryFiberOpIso_homEquiv, simplicialOvercategoryFiberHomEquiv_restrict]
  have h₁ := undercategoryFiberOpIso_homEquiv i e hp hx (𝟙 _)
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp] at h₁
  rw [h₁]
  have h₂ : simplicialUndercategoryFiberRestrict p k x ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ simplicialUndercategoryChange p k (𝟙 C) (by simp) :=
    simplicialUndercategoryFiberChange_fst _ _ _ _ _ _
  rw [h₂, simplicialUndercategoryHomEquiv_change, Category.comp_id, Functor.map_comp,
    Category.assoc]
  have h₃ := PointwiseKanExtension.joinOpInv_naturality k (𝟙 (simplicialUndercategoryFiber p x))
  rw [CategoryTheory.Functor.map_id] at h₃
  have h₄ : simplicialJoinBifunctor.map (𝟙 (simplicialUndercategoryFiber p x).op ×ₘ k') ≫
      simplicialJoinBifunctor.map (𝟙 (simplicialUndercategoryFiber p x).op ×ₘ i.hom) =
      simplicialJoinBifunctor.map (𝟙 (simplicialUndercategoryFiber p x).op ×ₘ j.hom) ≫
        simplicialJoinBifunctor.map (𝟙 (simplicialUndercategoryFiber p x).op ×ₘ
          opFunctor.map k) := by
    rw [← Functor.map_comp, ← Functor.map_comp, prod_comp, prod_comp, hk]
  rw [reassoc_of% h₄]
  refine congrArg (simplicialJoinBifunctor.map _ ≫ ·) ?_
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₃)).trans (Category.assoc _ _ _)

end Change

end

end HigherToposTheory
