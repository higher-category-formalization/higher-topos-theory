module

public import HigherToposTheory.Chapter6.SemiSimplexCoskeletal
public import HigherToposTheory.Chapter5.TruncatedMorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Sort

/-!
# Finite semisimplicial matching shapes

The matching shape used in [HTT Lemma 6.5.3.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=694)
(April 2017, printed p. 676) can be tested on the truncated semisimplex slice by Lemma 6.5.3.8.
An injective face is determined by its vertex set, and its factorizations form a thin category.
Thus its nerve embeds in the nerve of a finite poset. This is finiteness of *all nondegenerate
simplices*, not just finiteness in each degree. The raised opposite is the actual limit index.

Adapted from Yonoha's [finite-nerve proof](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3677)
and [raised opposite comparison](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3677#issuecomment-7968957748).
The range argument for posets is the one used by `HigherToposTheory.finite_nerve_facePoset`.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.SemiSimplexCoskeletal

/-- Vertices of the original ordered embedding into `[m]`. -/
@[expose] def faceVertices {n m : ℕ} (a : SemiSlice n m) : Finset (Fin (m + 1)) :=
  Finset.univ.map (SemiSimplexCategory.homEquiv a.hom).toEmbedding

private theorem card_faceVertices {n m : ℕ} (a : SemiSlice n m) :
    (faceVertices a).card = a.left.obj.len + 1 := by
  simp [faceVertices, semiTruncatedInclusion]

/-- The vertex set remembers the dimension and the whole increasing embedding. -/
theorem faceVertices_injective (n m : ℕ) : Function.Injective (faceVertices (n := n) (m := m)) := by
  intro a b e
  obtain ⟨⟨⟨k⟩, hk⟩, f, rfl⟩ := CostructuredArrow.mk_surjective a
  obtain ⟨⟨⟨l⟩, hl⟩, g, rfl⟩ := CostructuredArrow.mk_surjective b
  have hlen := (card_faceVertices _).symm.trans
    ((congrArg Finset.card e).trans (card_faceVertices _))
  change k + 1 = l + 1 at hlen
  obtain rfl : k = l := Nat.add_right_cancel hlen
  have hfg : f = g := by
    apply SemiSimplexCategory.hom_ext
    apply DFunLike.coe_injective
    apply ((SemiSimplexCategory.homEquiv f).strictMono.range_inj_of_wellFoundedLT
      (SemiSimplexCategory.homEquiv g).strictMono).mp
    simpa [faceVertices] using congrArg (fun s : Finset (Fin (m + 1)) => (↑s : Set (Fin (m + 1)))) e
  cases hfg
  rfl

private instance homSubsingleton (n m : ℕ) (a b : SemiSlice n m) : Subsingleton (a ⟶ b) := by
  constructor
  intro f g
  apply CostructuredArrow.ext
  apply ObjectProperty.hom_ext
  apply (cancel_mono b.hom).1
  exact (CostructuredArrow.w f).trans (CostructuredArrow.w g).symm

private def faceFunctor (n m : ℕ) : SemiSlice n m ⥤ Finset (Fin (m + 1)) where
  obj := faceVertices
  map {a b} f := homOfLE (by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hx
    refine Finset.mem_map.2 ⟨(SemiSimplexCategory.homEquiv f.left.hom) i, Finset.mem_univ _, ?_⟩
    have w := congrArg SemiSimplexCategory.homEquiv (CostructuredArrow.w f)
    rw [SemiSimplexCategory.homEquiv_comp] at w
    exact DFunLike.congr_fun w i)

private theorem mono_nerveMap_of_injective {C D : Type u} [SmallCategory C] [SmallCategory D]
    [Quiver.IsThin C] (F : C ⥤ D) (hF : Function.Injective F.obj) : Mono (nerveMap F) := by
  rw [NatTrans.mono_iff_mono_app]
  intro k
  rw [mono_iff_injective]
  intro α β h
  refine CategoryTheory.Functor.ext (F := α) (G := β)
    (fun j => hF (congrArg (fun f => f.obj j) h)) ?_
  intros
  exact Subsingleton.elim _ _

private theorem finite_nerve_of_finite_poset (P : Type u) [PartialOrder P] [Finite P] :
    (nerve P).Finite :=
  ⟨Finite.of_injective (fun x : (nerve P).N => (Set.range x.simplex.obj : Set P))
    (fun x y h => le_antisymm
      ((PartialOrder.nerve_ofSimplex_le_ofSimplex_iff x.simplex y.simplex).2 (le_of_eq h))
      ((PartialOrder.nerve_ofSimplex_le_ofSimplex_iff y.simplex x.simplex).2 (le_of_eq h.symm)))⟩

/-- The truncated injective slice over `[m]` has finitely many nondegenerate nerve simplices. -/
theorem finite_nerve_semiSlice (n m : ℕ) : (nerve (SemiSlice n m)).Finite := by
  let : (nerve (Finset (Fin (m + 1)))).Finite := finite_nerve_of_finite_poset _
  let := mono_nerveMap_of_injective (faceFunctor n m) (faceVertices_injective n m)
  exact SSet.finite_of_mono (nerveMap (faceFunctor n m))

private def raisedFaceFunctorOp (n m : ℕ) :
    (AsSmall.{u} (SemiSlice n m))ᵒᵖ ⥤ (ULift.{u} (Finset (Fin (m + 1))))ᵒᵈ where
  obj a := OrderDual.toDual (ULift.up (faceVertices (AsSmall.down.obj a.unop)))
  map {a b} f := homOfLE (show faceVertices (AsSmall.down.obj b.unop) ≤
      faceVertices (AsSmall.down.obj a.unop) from
    ((faceFunctor n m).map (AsSmall.down.map f.unop)).le)

/-- The finite index in the semisimplicial matching limit, in the target's universe. -/
theorem finite_nerve_raisedSemiSlice_op (n m : ℕ) :
    (nerve (AsSmall.{u} (SemiSlice n m))ᵒᵖ).Finite := by
  let P := (ULift.{u} (Finset (Fin (m + 1))))ᵒᵈ
  let : (nerve P).Finite := finite_nerve_of_finite_poset _
  let (a b : AsSmall.{u} (SemiSlice n m)) : Subsingleton (a ⟶ b) :=
    ⟨fun f g => by
      apply ULift.ext
      exact Subsingleton.elim (AsSmall.down.map f) (AsSmall.down.map g)⟩
  let := mono_nerveMap_of_injective (raisedFaceFunctorOp.{u} n m) (by
    intro a b h
    apply Opposite.unop_injective
    apply ULift.ext
    apply faceVertices_injective n m
    exact congrArg (fun s => ULift.down (OrderDual.ofDual s)) h)
  exact SSet.finite_of_mono (nerveMap (raisedFaceFunctorOp.{u} n m))

/-- A left exact functor preserves coskeletality: use the semisimplicial restriction to
compute each matching limit on the finite raised slice, leaving the actual cone fixed. -/
theorem isCoskeletal_postcomp_of_isLeftExact {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {F : X ⟶ Y} (hF : IsLeftExact F) {n : ℕ} {U : SimplexIndex.{u} ⟶ X} (hU : IsCoskeletal n U) :
    IsCoskeletal n (U ≫ F) := by
  apply (isCoskeletal_iff_isSemiCoskeletal n (U ≫ F)).2
  apply (isRightKanFrom_iff_rightSlice _ _).2
  intro m
  cases m with
  | mk m =>
    have h := (isRightKanFrom_iff_rightSlice _ _).1
      ((isCoskeletal_iff_isSemiCoskeletal n U).1 hU) ⦋m⦌ₛ
    let K := nerve (rightSlice.{u} (semiTruncatedInclusion n) ⦋m⦌ₛ)
    have hK : K.Finite := finite_nerve_raisedSemiSlice_op n m
    let q := rightSliceCone.{u} (semiTruncatedInclusion n) ⦋m⦌ₛ
    change IsLimitDiagram (K := K) (q ≫ semiSimplexInclusion ≫ U ≫ F)
    have hh : IsLimitDiagram (K := K) ((q ≫ semiSimplexInclusion ≫ U) ≫ F) :=
      hF.isLimitDiagram_postcomp hK h
    exact (congrArg (fun f => IsLimitDiagram (K := K) f)
      ((Category.assoc q (semiSimplexInclusion ≫ U) F).trans
        (congrArg (fun g => q ≫ g) (Category.assoc semiSimplexInclusion U F)))).mp hh

end HigherToposTheory.SemiSimplexCoskeletal
