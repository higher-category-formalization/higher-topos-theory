module

public import HigherToposTheory.Chapter7.ClosedBaseChange

import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import all HigherToposTheory.Chapter7.DirectImageSheaves
import all HigherToposTheory.Chapter7.IrreducibleSpaceShape
import all HigherToposTheory.Chapter7.KSheafRestriction

/-!
# Restriction of sheaves to open subspaces, and open base change

Let `j : V ⟶ Y` be an open embedding and `F` a sheaf on `Y` with values in a quasicategory `C`. The
restriction `j^* F` is the sheaf `W ↦ F(j(W))` on `V`. No sheafification is needed and nothing is
assumed about the spaces and about `C`. Since `j(W) ⊆ U` if and only if `W ⊆ j⁻¹(U)`, the functor
`j^*` is left adjoint to the direct image `j_*`. The unit `F ⟶ j_* j^* F` is the restriction
`F(U) ⟶ F(U ∩ j(V))`, and `j^* j_*` is equal to the identity.

Consider a cartesian square
```
  W --j'--> X
  |p'       |p
  V --j-->  Y
```
with an arbitrary continuous map `p`. For every open subset `O` of `V` we have
`p⁻¹(j(O)) = j'(p'⁻¹(O))`, so the functors `j^* p_*` and `p'_* j'^*` are equal. Because `j_*` and
`j'_*` are fully faithful, it follows that the canonical map `j^* p_* ⟶ p'_* j'^*` is an
equivalence, see `isLeftAdjointableSquare_of_areHomotopic`.

In [HTT Corollary 7.3.1.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=774) the base change
is an arbitrary map, `p` is proper, and the spaces are locally compact Hausdorff. The result here is
the case of an open embedding, in which these hypotheses are not needed. For closed embeddings see
`ClosedBaseChange`, and for locally closed embeddings `LocallyClosedBaseChange`.

## Main definitions and results

- `isQuasicategoryLeftAdjoint_fullSubcategoryPre`: adjunctions between functors given by
  precomposition on full subcategories of `Fun(B, C)` and `Fun(A, C)`.
- `sheafOpenRestriction hj C : Shv(Y; C) ⟶ Shv(V; C)`, with the sheaf condition
  `IsSheaf.comp_imageOpens`, and `sheafOpenRestriction_isLeftAdjoint`.
- `sheafDirectImage_sheafOpenRestriction_baseChange`: the equality `j^* p_* = p'_* j'^*`.
- `isLeftAdjointableSquare_sheafDirectImage_open`: open base change, with
  `isLeftAdjointableSquare_sheafDirectImage_open_subset` for the inclusion of an open subset.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace Topology
open CartesianMonoidalCategory (fst)
open LeanFormalizations.Quasicategories (simplicialHomotopyOfCylinder)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Adjunctions given by precomposition -/

section Precomposition

variable {A B C : SSet.{u}} [C.Quasicategory] {P : ObjectProperty ((ihom B).obj C).HomotopyCategory}
  {Q : ObjectProperty ((ihom A).obj C).HomotopyCategory}

/-- **Adjunctions given by precomposition.** Let `i : A ⟶ B` and `q : B ⟶ A` be maps with
`i ≫ q = 𝟙 A`, and let `W` be a homotopy from the identity of `B` to `q ≫ i` which is constant after
restriction along `i` and after composition with `q`. For example, `A` and `B` are opposites of
nerves of partially ordered sets, and `i` is left adjoint to `q` as a monotone map. Then
precomposition with `i` is left adjoint to precomposition with `q`, on all full subcategories of
`Fun(B, C)` and `Fun(A, C)` which these functors respect. The unit is `F ⟶ q ≫ i ≫ F`, induced
by `W`. -/
theorem isQuasicategoryLeftAdjoint_fullSubcategoryPre (i : A ⟶ B) (q : B ⟶ A)
    (hi : ∀ F : B ⟶ C, functionSpaceVertexEquiv B C F ∈ (fullSubcategory _ P).obj (op ⦋0⦌) →
      functionSpaceVertexEquiv A C (i ≫ F) ∈ (fullSubcategory _ Q).obj (op ⦋0⦌))
    (hq : ∀ F : A ⟶ C, functionSpaceVertexEquiv A C F ∈ (fullSubcategory _ Q).obj (op ⦋0⦌) →
      functionSpaceVertexEquiv B C (q ≫ F) ∈ (fullSubcategory _ P).obj (op ⦋0⦌))
    (hiq : i ≫ q = 𝟙 A) (W : B ⊗ (Δ[1] : SSet.{u}) ⟶ B) (h₀ : SSet.ι₀ ≫ W = 𝟙 B)
    (h₁ : SSet.ι₁ ≫ W = q ≫ i) (hiW : (i ▷ (Δ[1] : SSet.{u})) ≫ W = fst _ _ ≫ i)
    (hWq : W ≫ q = fst _ _ ≫ q) :
    IsQuasicategoryLeftAdjoint (fullSubcategoryPre i hi) (fullSubcategoryPre q hq) := by
  have : ((ihom B).obj C).Quasicategory := functorSimplicialSet_quasicategory _ C
  have : ((ihom A).obj C).Quasicategory := functorSimplicialSet_quasicategory _ C
  let S := fullSubcategory _ P
  let T := fullSubcategory _ Q
  let K : (S : SSet.{u}) ⊗ Δ[1] ⟶ (ihom B).obj C :=
    (S.ι ▷ (Δ[1] : SSet.{u})) ≫ IrreducibleSpaceShape.preCylinder W C
  have hK₀ : SSet.ι₀ ≫ K = 𝟙 _ ≫ S.ι := by
    have h : SSet.ι₀ ≫ K = S.ι ≫ SSet.ι₀ ≫ IrreducibleSpaceShape.preCylinder W C := rfl
    rw [h, IrreducibleSpaceShape.preCylinder_endpoint _ _ SSet.ι₀ _ rfl, h₀, MonoidalClosed.pre_id,
      NatTrans.id_app, Category.comp_id, Category.id_comp]
  have hK₁ : SSet.ι₁ ≫ K = (fullSubcategoryPre i hi ≫ fullSubcategoryPre q hq) ≫ S.ι := by
    have h : SSet.ι₁ ≫ K = S.ι ≫ SSet.ι₁ ≫ IrreducibleSpaceShape.preCylinder W C := rfl
    rw [h, IrreducibleSpaceShape.preCylinder_endpoint _ _ SSet.ι₁ _ rfl, h₁, Category.assoc,
      fullSubcategoryPre_ι, fullSubcategoryPre_ι_assoc, ← NatTrans.comp_app,
      ← MonoidalClosed.pre_map]
  let η : AdjunctionUnitTransformation (fullSubcategoryPre i hi) (fullSubcategoryPre q hq) :=
    fullSubcategoryHomotopy (S := S) rfl (simplicialHomotopyOfCylinder K hK₀ hK₁)
  have hη : η.h ≫ S.ι = K := fullSubcategoryHomotopy_ι (S := S) rfl _
  refine (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2
    ⟨η, AdjunctionUnitTransformation.isUnit_of_strict _ ?_ ?_ ?_⟩
  · apply (cancel_mono T.ι).1
    rw [Category.assoc, fullSubcategoryPre_ι, fullSubcategoryPre_ι_assoc, ← NatTrans.comp_app,
      ← MonoidalClosed.pre_map, hiq, MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id,
      Category.id_comp]
  · apply (cancel_mono T.ι).1
    rw [Category.assoc, fullSubcategoryPre_ι, reassoc_of% hη, Category.assoc,
      IrreducibleSpaceShape.preCylinder_pre, hiW, IrreducibleSpaceShape.preCylinder_fst,
      CartesianMonoidalCategory.whiskerRight_fst_assoc, Category.assoc, fullSubcategoryPre_ι]
  · apply (cancel_mono S.ι).1
    rw [Category.assoc, hη, ← Category.assoc, ← comp_whiskerRight, fullSubcategoryPre_ι,
      comp_whiskerRight, Category.assoc, IrreducibleSpaceShape.pre_preCylinder, hWq,
      IrreducibleSpaceShape.preCylinder_fst, CartesianMonoidalCategory.whiskerRight_fst_assoc,
      Category.assoc, fullSubcategoryPre_ι]

end Precomposition

/-! ### Monotone maps -/

section Posets

variable {P P' : Type u} [PartialOrder P] [PartialOrder P'] (f : P' →o P) (g : P →o P')
  (h : ∀ a, f (g a) ≤ a)

/-- The inequalities `f (g a) ≤ a` as a natural transformation of functors on `Pᵒᵖ`. -/
private def counitTransformation : 𝟭 Pᵒᵖ ⟶ g.monotone.functor.op ⋙ f.monotone.functor.op where
  app a := (homOfLE (h a.unop)).op
  naturality _ _ _ := Subsingleton.elim _ _

/-- The homotopy on `N(Pᵒᵖ)` from the identity to `f ∘ g`, for monotone maps with `f (g a) ≤ a`. -/
private def counitCylinder : nerve Pᵒᵖ ⊗ (Δ[1] : SSet.{u}) ⟶ nerve Pᵒᵖ :=
  nerveNatTransCylinder (counitTransformation f g h)

private theorem counitCylinderFunctor_obj (a : Pᵒᵖ) (t : ULift.{u} (Fin 2)) :
    (natTransCylinderFunctor (counitTransformation f g h)).obj (a, t) = a ∨
      (natTransCylinderFunctor (counitTransformation f g h)).obj (a, t) = op (f (g a.unop)) := by
  obtain ⟨t⟩ := t
  have ht : t = 0 ∨ t = 1 := by omega
  rcases ht with rfl | rfl
  · exact .inl (natTransCylinderFunctor_obj_zero _ _)
  · exact .inr (natTransCylinderFunctor_obj_one _ _)

/-- **Adjoint monotone maps give adjoint functors.** Let `f : P' →o P` and `g : P →o P'` be monotone
maps of partially ordered sets with `f (g a) ≤ a` and `g (f b) = b`. If precomposition with `f` and
with `g` respects given full subcategories of presheaves on `P` and `P'`, then the first functor is
left adjoint to the second one. The unit is `F(a) ⟶ F(f (g a))`. -/
theorem isQuasicategoryLeftAdjoint_fullSubcategoryPre_of_le {C : SSet.{u}} [C.Quasicategory]
    {S : ObjectProperty ((ihom (nerve Pᵒᵖ)).obj C).HomotopyCategory}
    {T : ObjectProperty ((ihom (nerve P'ᵒᵖ)).obj C).HomotopyCategory}
    (hf : ∀ F : nerve Pᵒᵖ ⟶ C,
      functionSpaceVertexEquiv _ C F ∈ (fullSubcategory _ S).obj (op ⦋0⦌) →
        functionSpaceVertexEquiv _ C (nerveMap f.monotone.functor.op ≫ F) ∈
          (fullSubcategory _ T).obj (op ⦋0⦌))
    (hg : ∀ F : nerve P'ᵒᵖ ⟶ C,
      functionSpaceVertexEquiv _ C F ∈ (fullSubcategory _ T).obj (op ⦋0⦌) →
        functionSpaceVertexEquiv _ C (nerveMap g.monotone.functor.op ≫ F) ∈
          (fullSubcategory _ S).obj (op ⦋0⦌))
    (h : ∀ a, f (g a) ≤ a) (hgf : ∀ b, g (f b) = b) :
    IsQuasicategoryLeftAdjoint (fullSubcategoryPre _ hf) (fullSubcategoryPre _ hg) := by
  refine isQuasicategoryLeftAdjoint_fullSubcategoryPre _ _ hf hg ?_ (counitCylinder f g h)
    (ι₀_nerveNatTransCylinder _) (ι₁_nerveNatTransCylinder _) ?_ ?_
  · exact congrArg nerveMap (CategoryTheory.Functor.ext
      (F := f.monotone.functor.op ⋙ g.monotone.functor.op) (G := 𝟭 _)
      (fun b ↦ congrArg op (hgf b.unop)) fun _ _ _ ↦ Subsingleton.elim _ _)
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦
      CategoryTheory.Functor.ext (fun k ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
    exact (counitCylinderFunctor_obj f g h (op (f (z.1.obj k).unop))
      (((SSet.stdSimplex.isoNerve 1).hom.app d z.2).obj k)).elim id
        fun h' ↦ h'.trans (congrArg (fun b ↦ op (f b)) (hgf _))
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦
      CategoryTheory.Functor.ext (fun k ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
    exact (counitCylinderFunctor_obj f g h (z.1.obj k)
      (((SSet.stdSimplex.isoNerve 1).hom.app d z.2).obj k)).elim
        (fun h' ↦ congrArg g.monotone.functor.op.obj h')
        fun h' ↦ (congrArg g.monotone.functor.op.obj h').trans (congrArg op (hgf _))

end Posets

/-! ### Images of open subsets -/

variable {V Y : Type u} [TopologicalSpace V] [TopologicalSpace Y] {j : C(V, Y)}

/-- The image of open subsets under an open embedding, as a monotone map. -/
@[expose] def imageOpens (hj : IsOpenEmbedding j) : Opens V →o Opens Y where
  toFun O := ⟨j '' O, hj.isOpenMap _ O.isOpen⟩
  monotone' _ _ h := Set.image_mono h

@[simp] theorem coe_imageOpens (hj : IsOpenEmbedding j) (O : Opens V) :
    (imageOpens hj O : Set Y) = j '' O := rfl

@[simp] theorem preimageOpens_imageOpens (hj : IsOpenEmbedding j) (O : Opens V) :
    preimageOpens j (imageOpens hj O) = O :=
  Opens.ext (Set.preimage_image_eq _ hj.injective)

theorem imageOpens_preimageOpens_le (hj : IsOpenEmbedding j) (U : Opens Y) :
    imageOpens hj (preimageOpens j U) ≤ U := Set.image_preimage_subset j U

/-- An open subset of `Y` which is contained in the image of `j` is the image of its preimage. -/
theorem imageOpens_preimageOpens_of_le (hj : IsOpenEmbedding j) {U : Opens Y} {O : Opens V}
    (h : U ≤ imageOpens hj O) : imageOpens hj (preimageOpens j U) = U :=
  Opens.ext (Set.image_preimage_eq_of_subset
    (Set.Subset.trans h (Set.image_subset_range _ _)))

/-- `j(O) ⊆ j(O')` if and only if `O ⊆ O'`. -/
theorem imageOpens_le_imageOpens_iff (hj : IsOpenEmbedding j) {O O' : Opens V} :
    imageOpens hj O ≤ imageOpens hj O' ↔ O ≤ O' := Set.image_subset_image_iff hj.injective

/-- **The restriction of a sheaf to an open subspace is a sheaf.** Let `j : V ⟶ Y` be an open
embedding. If `F` is a sheaf on `Y`, then `O ↦ F(j(O))` is a sheaf on `V`. -/
theorem IsSheaf.comp_imageOpens (hj : IsOpenEmbedding j) {C : SSet.{u}} [C.Quasicategory]
    {F : nerve (Opens Y)ᵒᵖ ⟶ C} (hF : IsSheaf F) :
    IsSheaf (nerveMap (imageOpens hj).monotone.functor.op ≫ F) := fun O S hS ↦ by
  have hT : IsCoveringSieve (imageOpens hj O) {U | ∃ O' ∈ S, U ≤ imageOpens hj O'} := by
    refine ⟨fun U U' h ⟨O', hO', hU⟩ ↦ ⟨O', hO', h.trans hU⟩, fun U ⟨O', hO', hU⟩ ↦
      hU.trans ((imageOpens hj).monotone (hS.2.1 O' hO')), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨O', hO', hzO'⟩ := Set.mem_iUnion₂.1 (hS.2.2 hz)
    exact Set.mem_iUnion₂.2 ⟨imageOpens hj O', ⟨O', hO', le_rfl⟩, z, hzO', rfl⟩
  exact (isLimitDiagram_posetCone_comp_iff_of_embedding (imageOpens hj)
    (imageOpens_le_imageOpens_iff hj).1 F (fun O' _ ↦ ⟨fun h ↦ ⟨O', h, le_rfl⟩,
      fun ⟨_, h, h'⟩ ↦ hS.1 ((imageOpens_le_imageOpens_iff hj).1 h') h⟩)
    fun U hU _ ↦ ⟨_, imageOpens_preimageOpens_of_le hj hU⟩).2 (hF _ _ hT)

/-! ### The restriction functor -/

section Restriction

variable (hj : IsOpenEmbedding j) (C : SSet.{u}) [C.Quasicategory]

/-- **The restriction of sheaves to an open subspace.** For an open embedding `j : V ⟶ Y` this is
the functor `j^* : Shv(Y; C) ⟶ Shv(V; C)` with `(j^* F)(O) = F(j(O))`. -/
def sheafOpenRestriction : (sheavesOfSpace Y C : SSet.{u}) ⟶ (sheavesOfSpace V C : SSet.{u}) :=
  fullSubcategoryPre (nerveMap (imageOpens hj).monotone.functor.op) fun F hF ↦
    (mem_sheavesOfSpace_vertex _).2 (((mem_sheavesOfSpace_vertex F).1 hF).comp_imageOpens hj)

/-- The restriction is precomposition with `O ↦ j(O)` on underlying presheaves. -/
@[reassoc]
theorem sheafOpenRestriction_ι : sheafOpenRestriction hj C ≫ (sheavesOfSpace V C).ι =
    (sheavesOfSpace Y C).ι ≫ (pre (nerveMap (imageOpens hj).monotone.functor.op)).app C :=
  fullSubcategoryPre_ι _ _

/-- The value of the restriction at `O` is the value at `j(O)`, as an equality of functors on
`Shv(Y; C)`. -/
@[reassoc]
theorem sheafOpenRestriction_sheafEvaluation (O : Opens V) :
    sheafOpenRestriction hj C ≫ sheafEvaluation C O = sheafEvaluation C (imageOpens hj O) := by
  rw [sheafEvaluation, sheafEvaluation]
  refine (fullSubcategoryPre_evalAtVertex _ _ _).trans ?_
  exact congrArg (fun x ↦ (sheavesOfSpace Y C).ι ≫ evalAtVertex x C) (ComposableArrows.ext₀ rfl)

/-- For an open embedding `j`, restricting a direct image gives back the sheaf: `j^* j_* = id`,
because `j⁻¹(j(O)) = O`. -/
@[reassoc]
theorem sheafDirectImage_sheafOpenRestriction :
    sheafDirectImage j C ≫ sheafOpenRestriction hj C = 𝟙 _ := by
  apply (cancel_mono (sheavesOfSpace V C).ι).1
  have h : nerveMap (imageOpens hj).monotone.functor.op ≫
      nerveMap (preimageOpens j).monotone.functor.op = 𝟙 (nerve (Opens V)ᵒᵖ) :=
    congrArg nerveMap (CategoryTheory.Functor.ext
      (F := (imageOpens hj).monotone.functor.op ⋙ (preimageOpens j).monotone.functor.op) (G := 𝟭 _)
      (fun O ↦ congrArg op (preimageOpens_imageOpens hj O.unop)) fun _ _ _ ↦ Subsingleton.elim _ _)
  rw [Category.assoc, sheafOpenRestriction_ι, sheafDirectImage_ι_assoc, ← NatTrans.comp_app,
    ← MonoidalClosed.pre_map, h, MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id,
    Category.id_comp]

/-- **Restriction to an open subspace is left adjoint to the direct image**, for every open
embedding of topological spaces and every quasicategory of coefficients. The statement is that an
adjunction exists. In the proof its unit is the restriction `F(U) ⟶ F(U ∩ j(V))`. -/
theorem sheafOpenRestriction_isLeftAdjoint :
    IsQuasicategoryLeftAdjoint (sheafOpenRestriction hj C) (sheafDirectImage j C) :=
  isQuasicategoryLeftAdjoint_fullSubcategoryPre_of_le (imageOpens hj) (preimageOpens j) _ _
    (imageOpens_preimageOpens_le hj) (preimageOpens_imageOpens hj)

end Restriction

/-! ### Open base change -/

section BaseChange

variable {X W : Type u} [TopologicalSpace X] [TopologicalSpace W] {p : C(X, Y)} {p' : C(W, V)}
  {j' : C(W, X)}

/-- **Open base change, strict form.** Consider a commutative square of topological spaces
```
  W --j'--> X
  |p'       |p
  V --j-->  Y
```
such that `W` maps onto the fibre product and `j` and `j'` are open embeddings. Then
`j^* p_* = p'_* j'^*`, because `p⁻¹(j(O)) = j'(p'⁻¹(O))` for every open subset `O` of `V`. -/
theorem sheafDirectImage_sheafOpenRestriction_baseChange (C : SSet.{u}) [C.Quasicategory]
    (hj : IsOpenEmbedding j) (hj' : IsOpenEmbedding j') (h : ∀ w, p (j' w) = j (p' w))
    (hW : ∀ x v, p x = j v → ∃ w, j' w = x ∧ p' w = v) :
    sheafDirectImage p C ≫ sheafOpenRestriction hj C =
      sheafOpenRestriction hj' C ≫ sheafDirectImage p' C := by
  have hset (O : Opens V) :
      preimageOpens p (imageOpens hj O) = imageOpens hj' (preimageOpens p' O) := by
    refine Opens.ext (Set.ext fun x ↦ ⟨?_, ?_⟩)
    · rintro ⟨v, hv, hx⟩
      obtain ⟨w, rfl, rfl⟩ := hW x v hx.symm
      exact ⟨w, hv, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨p' w, hw, (h w).symm⟩
  have hN : nerveMap (imageOpens hj).monotone.functor.op ≫
      nerveMap (preimageOpens p).monotone.functor.op =
        nerveMap (preimageOpens p').monotone.functor.op ≫
          nerveMap (imageOpens hj').monotone.functor.op :=
    congrArg nerveMap (CategoryTheory.Functor.ext
      (F := (imageOpens hj).monotone.functor.op ⋙ (preimageOpens p).monotone.functor.op)
      (G := (preimageOpens p').monotone.functor.op ⋙ (imageOpens hj').monotone.functor.op)
      (fun O ↦ congrArg op (hset O.unop)) fun _ _ _ ↦ Subsingleton.elim _ _)
  apply (cancel_mono (sheavesOfSpace V C).ι).1
  rw [Category.assoc, Category.assoc, sheafOpenRestriction_ι, sheafDirectImage_ι,
    sheafDirectImage_ι_assoc, sheafOpenRestriction_ι_assoc, ← NatTrans.comp_app,
    ← NatTrans.comp_app, ← MonoidalClosed.pre_map, ← MonoidalClosed.pre_map, hN]

/-- **Open base change.** Let
```
  W --j'--> X
  |p'       |p
  V --j-->  Y
```
be a commutative square of topological spaces such that `W` maps onto the fibre product, with open
embeddings `j` and `j'` and an arbitrary continuous map `p`. Then the square of direct images
```
  Shv(W; C) --j'_*--> Shv(X; C)
     |p'_*               |p_*
  Shv(V; C) --j_*-->  Shv(Y; C)
```
is left adjointable: the canonical map `j^* p_* ⟶ p'_* j'^*`, the mate of `p_* j'_* = j_* p'_*`, is
an equivalence. The coefficients `C` are an arbitrary quasicategory. -/
theorem isLeftAdjointableSquare_sheafDirectImage_open (C : SSet.{u}) [C.Quasicategory]
    (hj : IsOpenEmbedding j) (hj' : IsOpenEmbedding j') (h : ∀ w, p (j' w) = j (p' w))
    (hW : ∀ x v, p x = j v → ∃ w, j' w = x ∧ p' w = v) :
    IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square C h)) :=
  isLeftAdjointableSquare_of_areHomotopic (sheafOpenRestriction_isLeftAdjoint hj C)
    (sheafOpenRestriction_isLeftAdjoint hj' C)
    (sheafDirectImage_sheafOpenRestriction hj C ▸ AreHomotopic.refl _)
    (sheafDirectImage_sheafOpenRestriction hj' C ▸ AreHomotopic.refl _)
    (sheafDirectImage_sheafOpenRestriction_baseChange C hj hj' h hW ▸ AreHomotopic.refl _) _

/-- **Open base change to an open subset** `U` of `Y`, for a continuous map `p : X ⟶ Y` and its
restriction `p⁻¹(U) ⟶ U`. -/
theorem isLeftAdjointableSquare_sheafDirectImage_open_subset (C : SSet.{u}) [C.Quasicategory]
    {U : Set Y} (hU : IsOpen U) :
    IsLeftAdjointableSquare (strictSquareIso
      (sheafDirectImage_square (p := p) (i := ⟨((↑) : U → Y), continuous_subtype_val⟩)
        (p' := p.restrictPreimage U) (i' := ⟨((↑) : p ⁻¹' U → X), continuous_subtype_val⟩) C
        fun _ ↦ rfl)) :=
  isLeftAdjointableSquare_sheafDirectImage_open (j := ⟨((↑) : U → Y), continuous_subtype_val⟩)
    (p' := p.restrictPreimage U) (j' := ⟨((↑) : p ⁻¹' U → X), continuous_subtype_val⟩) C
    hU.isOpenEmbedding_subtypeVal (hU.preimage p.continuous).isOpenEmbedding_subtypeVal
    (fun _ ↦ rfl) fun x v h ↦
      ⟨⟨x, show p x ∈ U from (show p x = v from h) ▸ v.2⟩, rfl, Subtype.ext h⟩

end BaseChange

end

end HigherToposTheory
