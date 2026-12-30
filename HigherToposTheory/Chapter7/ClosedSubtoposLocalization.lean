module

public import HigherToposTheory.Chapter5.StronglySaturatedClosure
public import HigherToposTheory.Chapter5.StronglySaturatedPreimages
public import HigherToposTheory.Chapter6.ClassifyingObjects
public import HigherToposTheory.Chapter6.InfinityToposDescentAmbient
public import HigherToposTheory.Chapter6.SaturatedPushoutSquares
public import HigherToposTheory.Chapter6.SliceCounitSquares
public import HigherToposTheory.Chapter6.ToposFibrations
public import HigherToposTheory.Chapter7.ClosedComplementSubtopos

import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.LeftMappingSpaces
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.WeaklyContractibleColimits
import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
import HigherToposTheory.Chapter5.StronglySaturatedUndercategories
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.LeftExactLocalizations
import HigherToposTheory.Chapter6.MonomorphismCriteria
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import HigherToposTheory.Chapter7.ConeLimitObjects
import HigherToposTheory.Chapter7.GeometricMorphismHomotopyDimension
import HigherToposTheory.Chapter7.ImageFactorization
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter7.InitialSourceMonomorphisms
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter6.SliceCounitSquares
import all HigherToposTheory.Chapter7.ClosedComplementSubtopos

/-!
# Localization of an ∞-topos away from an object

Let `X` be an ∞-topos, `U` an object of `X`, and `S` the smallest strongly saturated class of arrows
of `X` which contains the arrows `∅ ⟶ V` such that `∅` is initial and there is an arrow `V ⟶ U`.
[HTT Proposition 7.3.2.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=776) states that `S`
is topological in the sense of
[HTT Definition 6.2.1.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=594): it is generated
by monomorphisms, and it is stable under pullback.

* `isTopological_stronglySaturatedClosure_initialArrowsOver`: HTT Proposition 7.3.2.3, with the
  clauses of Definition 6.2.1.4 written out.
* `stronglySaturatedClosure_initialArrowsOver`: `S` is the class `awayClass o U`, whose generators
  start at one initial object `o`.
* `mem_awayClass_of_isPullbackSquare`, `isPullbackStableArrowClass_awayClass`: `awayClass o U` is
  stable under pullback.
* `awayClass_eq_of_isEffectiveEpimorphism`: `awayClass o U` depends only on the support of `U`.
* `exists_isLeftExact_reflection`, `isGeometricMorphism_closedSubtopos_ι`: the subcategory `X/U` of
  the objects trivial on `U` has a left exact reflector, and `invertedArrows_eq_awayClass`: this
  reflector inverts exactly the arrows in `S`.
* `isInfinityTopos_closedSubtopos`: `X/U` is an ∞-topos.
* `exists_iso_geometricMorphisms_closedSubtopos`: HTT Lemma 7.3.2.11.

## Proof

The proof in HTT presents `X` by a site. We work inside `X` and use descent.

The image `V` of `U` in the final object is subterminal, and there is an effective epimorphism
`U ⟶ V`. Every object over `V` is a colimit of objects over `U`, because colimits are universal. So
`U` and `V` give the same class, and we may assume that `U` is subterminal.

For a subterminal object `U` the reflector is `z ↦ U ⊔_(U × z) z`. The arrow from `z` to this
pushout is in `S`, since `U × z ⟶ U` is, and the pushout is trivial on `U`, since the product with
`U` preserves colimits and inverts `U × z ⟶ z`. An arrow `z ⟶ z'` of `S` which becomes an
equivalence after taking the product with `U` is an equivalence: by descent for the pushouts of the
arrows `(U ⟶ U) ⟵ (U × z ⟶ U × z') ⟶ (z ⟶ z')`, it is a pullback of the arrow between the
reflections, and that is an equivalence. It follows that `z ⟶ z'` is in `S` if and only if `z'` is
the pushout of `U × z' ⟵ U × z ⟶ z`. This condition is stable under pullback, since pushouts are
universal.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint IsFinal IsInitial leftMappingSpace
  leftMappingSpaceOpIso toKanHomotopyCategory)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk homMk_id)
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory.ClosedSubtoposLocalization

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LocalEquivalences ClosedComplementLocality ClosedComplementSubtopos SaturatedPushoutSquares
open SliceClassification

/-! ### Pushouts, base change and localization away from an object -/

variable {X : SSet.{u}}

/-- The map `Δ¹ ⟶ X` of an edge. -/
private abbrev arr {x y : X _⦋0⦌} (e : Edge x y) : (Δ[1] : SSet.{u}) ⟶ X :=
  SSet.yonedaEquiv.symm e.edge

private theorem mem_of_eq {S : Set ((Δ[1] : SSet.{u}) ⟶ X)} {f g : (Δ[1] : SSet.{u}) ⟶ X}
    (h : f = g) (hg : g ∈ S) : f ∈ S :=
  h ▸ hg

private theorem exists_edge (f : (Δ[1] : SSet.{u}) ⟶ X) :
    ∃ (x y : X _⦋0⦌) (e : Edge x y), arr e = f :=
  ⟨_, _, Edge.mk' (SSet.yonedaEquiv f), Equiv.symm_apply_apply _ f⟩

private theorem eq_of_arr_eq {x y x' y' : X _⦋0⦌} {e : Edge x y} {e' : Edge x' y'}
    (h : arr e = arr e') : x = x' ∧ y = y' ∧ HEq e e' := by
  have h' : e.edge = e'.edge := SSet.yonedaEquiv.symm.injective h
  obtain rfl : x = x' := by rw [← e.src_eq, h', e'.src_eq]
  obtain rfl : y = y' := by rw [← e.tgt_eq, h', e'.tgt_eq]
  exact ⟨rfl, rfl, heq_of_eq (Edge.ext h')⟩

private theorem arr_app_one {a b : X _⦋0⦌} (e : Edge a b) :
    (arr e).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b := by
  have h := congrArg SSet.yonedaEquiv ((stdSimplex.δ_comp_yonedaEquiv_symm
    e.edge (0 : Fin 2)).trans (congrArg SSet.yonedaEquiv.symm e.tgt_eq))
  rwa [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
    Equiv.apply_symm_apply] at h

private theorem arr_app_zero {a b : X _⦋0⦌} (e : Edge a b) :
    (arr e).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a := by
  have h := congrArg SSet.yonedaEquiv ((stdSimplex.δ_comp_yonedaEquiv_symm
    e.edge (1 : Fin 2)).trans (congrArg SSet.yonedaEquiv.symm e.src_eq))
  rwa [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
    Equiv.apply_symm_apply] at h

private theorem exists_isSquareWithSides (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) :
    ∃ (x a b c : X _⦋0⦌) (xa : Edge x a) (xb : Edge x b) (ac : Edge a c) (bc : Edge b c),
      IsSquareWithSides s xa xb ac bc := by
  have ends {x y : X _⦋0⦌} (e : Edge x y) (f : (Δ[1] : SSet.{u}) ⟶ X) (h : arr e = f) :
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x ∧
        f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y := by
    subst h
    exact ⟨arr_app_zero e, arr_app_one e⟩
  obtain ⟨x, a, xa, hxa⟩ := exists_edge (arrowSquareHorizontal 0 ≫ s)
  obtain ⟨x', b, xb, hxb⟩ := exists_edge (arrowSquareVertical 0 ≫ s)
  obtain ⟨a', c, ac, hac⟩ := exists_edge (arrowSquareVertical 1 ≫ s)
  obtain ⟨b', c', bc, hbc⟩ := exists_edge (arrowSquareHorizontal 1 ≫ s)
  obtain rfl : x = x' := (ends xa _ hxa).1.symm.trans (ends xb _ hxb).1
  obtain rfl : a = a' := (ends xa _ hxa).2.symm.trans (ends ac _ hac).1
  obtain rfl : b = b' := (ends xb _ hxb).2.symm.trans (ends bc _ hbc).1
  obtain rfl : c = c' := (ends ac _ hac).2.symm.trans (ends bc _ hbc).2
  exact ⟨x, a, b, c, xa, xb, ac, bc, hxa, hxb, hac, hbc⟩

/-- The sides of the square of an edge of the arrow quasicategory. -/
private theorem sides_uncurry (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (i : Fin 2) :
    arrowSquareHorizontal i ≫ uncurry F =
        arrowVertexEquiv X (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) ∧
      arrowSquareVertical i ≫ uncurry F = F ≫ arrowEndpoint X i := by
  constructor
  · change _ = edgeOfArrowVertex (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))
    have hconst : SSet.yonedaEquiv.symm (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) =
        SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ F := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    unfold edgeOfArrowVertex
    rw [hconst, uncurry_natural_left, ← Category.assoc, lift_whiskerLeft, SSet.comp_const]
    rfl
  · rw [← curry_uncurry F, LeanFormalizations.Quasicategories.curry_arrowEndpoint, curry_uncurry]
    rfl

/-- The ends of the arrow which is a vertex of the arrow quasicategory. -/
private theorem arrowEndpoint_symm_arr {a b : X _⦋0⦌} (e : Edge a b) :
    (arrowEndpoint X 0).app (op ⦋0⦌) ((arrowVertexEquiv X).symm (arr e)) = a ∧
      (arrowEndpoint X 1).app (op ⦋0⦌) ((arrowVertexEquiv X).symm (arr e)) = b := by
  let v := (arrowVertexEquiv X).symm (arr e)
  have h : (arrowVertexEdge v).edge = e.edge := by
    change SSet.yonedaEquiv (arrowVertexEquiv X ((arrowVertexEquiv X).symm (arr e))) = _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ⟨by rw [← (arrowVertexEdge v).src_eq, h, e.src_eq],
    by rw [← (arrowVertexEdge v).tgt_eq, h, e.tgt_eq]⟩

section Saturated

variable [X.Quasicategory] {S : Set ((Δ[1] : SSet.{u}) ⟶ X)}

private theorem exists_triangle {x y z : X _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (h : homMk e ≫ homMk f = homMk g) : ∃ t : (Δ[2] : SSet.{u}) ⟶ X,
      stdSimplex.δ 2 ≫ t = arr e ∧ stdSimplex.δ 0 ≫ t = arr f ∧ stdSimplex.δ 1 ≫ t = arr g := by
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq h
  refine ⟨SSet.yonedaEquiv.symm t.simplex, ?_, ?_, ?_⟩
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂]
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀]
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₁]

private theorem mem_comp (hS : IsStronglySaturated.{u, w} S) {x y z : X _⦋0⦌} {e : Edge x y}
    {f : Edge y z} {g : Edge x z} (h : homMk e ≫ homMk f = homMk g) (he : arr e ∈ S)
    (hf : arr f ∈ S) : arr g ∈ S := by
  obtain ⟨t, h₂, h₀, h₁⟩ := exists_triangle h
  rw [← h₁]
  exact (hS.twoOfThree t).1 (h₂ ▸ he) (h₀ ▸ hf)

private theorem mem_right (hS : IsStronglySaturated.{u, w} S) {x y z : X _⦋0⦌} {e : Edge x y}
    {f : Edge y z} {g : Edge x z} (h : homMk e ≫ homMk f = homMk g) (he : arr e ∈ S)
    (hg : arr g ∈ S) : arr f ∈ S := by
  obtain ⟨t, h₂, h₀, h₁⟩ := exists_triangle h
  rw [← h₀]
  exact (hS.twoOfThree t).2.1 (h₂ ▸ he) (h₁ ▸ hg)

private theorem mem_left (hS : IsStronglySaturated.{u, w} S) {x y z : X _⦋0⦌} {e : Edge x y}
    {f : Edge y z} {g : Edge x z} (h : homMk e ≫ homMk f = homMk g) (hf : arr f ∈ S)
    (hg : arr g ∈ S) : arr e ∈ S := by
  obtain ⟨t, h₂, h₀, h₁⟩ := exists_triangle h
  rw [← h₂]
  exact (hS.twoOfThree t).2.2 (h₀ ▸ hf) (h₁ ▸ hg)

omit [X.Quasicategory] in
private theorem isEquivalenceEdge_arr_iff {Y : SSet.{u}} [Y.Quasicategory] (F : X ⟶ Y)
    {x y : X _⦋0⦌} (e : Edge x y) : IsEquivalenceEdge (arr e ≫ F) ↔ IsIso (homMk (e.map F)) := by
  have h : (Edge.mk' (SSet.yonedaEquiv (arr e ≫ F))).edge = (e.map F).edge := by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  rw [IsEquivalenceEdge, isIso_homMk_iff_nonempty_invStruct, isIso_homMk_iff_nonempty_invStruct]
  exact ⟨fun ⟨i⟩ ↦ ⟨i.ofEq h⟩, fun ⟨i⟩ ↦ ⟨i.ofEq h.symm⟩⟩

private theorem mem_of_areHomotopic (hS : IsStronglySaturated.{u, w} S)
    {f g : (Δ[1] : SSet.{u}) ⟶ X} (h : AreHomotopic f g) (hf : f ∈ S) : g ∈ S := by
  obtain ⟨i⟩ := h
  have key (f : (Δ[1] : SSet.{u}) ⟶ X) :
      (functorSimplicialSetVertexEquiv Δ[1] X).symm f = arrowVertex f := rfl
  exact hS.mem_of_isEdgeRetract ⟨⟨i.inv, i.hom, i.inv_hom_id⟩⟩ hf

end Saturated

section Away

variable [X.Quasicategory] {o U : X _⦋0⦌}

/-- Every arrow whose target lies over `U` belongs to the class away from `U`. -/
theorem mem_awayClass_of_edge (ho : IsInitial X o) {A B : X _⦋0⦌} (e : Edge A B)
    (g : Edge B U) : SSet.yonedaEquiv.symm e.edge ∈ awayClass.{u, w} o U := by
  obtain ⟨ho'⟩ := (SimplicialMap.isHInitial_of_isInitial ho).isInitial_homotopyCategory
  have hgen {V : X _⦋0⦌} (i : Edge o V) (j : Edge V U) : arr i ∈ awayClass.{u, w} o U := by
    refine awayGenerators_subset_awayClass o U ⟨V, ⟨j⟩, ?_, ?_⟩
    · rw [stdSimplex.δ_comp_yonedaEquiv_symm, i.src_eq, SSet.yonedaEquiv_symm_zero]
    · rw [stdSimplex.δ_comp_yonedaEquiv_symm, i.tgt_eq, SSet.yonedaEquiv_symm_zero]
  obtain ⟨a, -⟩ := exists_homMk_eq (ho'.to (HomotopyCategory.mk A))
  obtain ⟨b, -⟩ := exists_homMk_eq (ho'.to (HomotopyCategory.mk B))
  obtain ⟨g', -⟩ := exists_homMk_eq (homMk e ≫ homMk g)
  exact mem_right (isStronglySaturated_awayClass o U) (ho'.hom_ext _ _) (hgen a g') (hgen b g)

end Away

/-! ### The reflector away from a subterminal object -/

/-- The product with `U`, as the right adjoint of the projection of the slice over `U`, with its
counit. -/
private structure ProductFunctor {X : SSet.{u + 1}} (U : X _⦋0⦌) where
  r : X ⟶ sliceOver U
  adj : IsQuasicategoryLeftAdjoint (sliceProj U) r
  colim : PresheafAmbient.PreservesSmallColimits.{u, u + 1} r
  ε : SSet.Homotopy (r ≫ sliceProj U) (𝟙 X)
  bij : ∀ (a : (sliceOver U) _⦋0⦌) (x : X _⦋0⦌), Function.Bijective
    fun g : HomotopyCategory.mk a ⟶ HomotopyCategory.mk (r.app (op ⦋0⦌) x) ↦
      ((mapHomotopyCategory (sliceProj U)).map g ≫ homMk (homEdge ε x) :
        HomotopyCategory.mk ((sliceProj U).app (op ⦋0⦌) a) ⟶ HomotopyCategory.mk x)

private theorem exists_productFunctor {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U : X _⦋0⦌) : Nonempty (ProductFunctor U) := by
  let : X.Quasicategory := hX.quasicategory
  have : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨r, -, hadj, -, hcolim, -⟩ := hX.exists_rightAdjoints_slice U
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hadj
  obtain ⟨ε, -, hε⟩ := exists_counit η hη
  exact ⟨r, hadj, hcolim, ε, hε⟩

section Mapping

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

/-- An adjunction preserves contractibility of mapping spaces. -/
private theorem isWeaklyContractible_leftMappingSpace_iff_of_adjoint {p : C ⟶ D} {r : D ⟶ C}
    (h : IsQuasicategoryLeftAdjoint p r) (a : C _⦋0⦌) (x : D _⦋0⦌) :
    IsWeaklyContractible (leftMappingSpace a (r.app (op ⦋0⦌) x)) ↔
      IsWeaklyContractible (leftMappingSpace (p.app (op ⦋0⦌) a) x) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 h
  exact isWeaklyContractible_leftMappingSpace_adjunction_iff η hη a x

private theorem isFinal_iff_forall_isWeaklyContractible (x : C _⦋0⦌) :
    IsFinal C x ↔ ∀ z : C _⦋0⦌, IsWeaklyContractible (leftMappingSpace z x) := by
  rw [isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection,
    trivialKanFibrations_simplicialOvercategoryProjection_iff_rightMappingSpace]
  refine forall_congr' fun z ↦ ?_
  rw [isWeaklyContractible_leftMappingSpace_iff_rightMappingSpace]
  let e : Arrow.mk (terminal.from (rightMappingSpace z x)) ≅
      Arrow.mk (terminal.from (LeanFormalizations.Quasicategories.rightMappingSpace z x)) :=
    Arrow.isoMk (rightMappingSpaceIso z x) (Iso.refl _) (terminalIsTerminal.hom_ext _ _)
  rw [trivialKanFibrations.arrow_mk_iso_iff e]
  let : (LeanFormalizations.Quasicategories.rightMappingSpace z x).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex z x
  exact ⟨isWeaklyContractible_of_trivialKanFibrations_terminal,
    trivialKanFibrations_terminal_of_kan_isWeaklyContractible⟩

end Mapping

section Subterminal

variable {X : SSet.{u + 1}} [X.Quasicategory] {U : X _⦋0⦌}

/-- An object is trivial on `U` if and only if its product with `U` is final over `U`. -/
private theorem isTrivialOn_iff_isFinal (P : ProductFunctor U) (z : X _⦋0⦌) :
    isTrivialOn X U (HomotopyCategory.mk z) ↔ IsFinal (sliceOver U) (P.r.app (op ⦋0⦌) z) := by
  have : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
  rw [isFinal_iff_forall_isWeaklyContractible]
  constructor
  · intro h a
    exact (isWeaklyContractible_leftMappingSpace_iff_of_adjoint P.adj a z).2 (h _ ⟨structEdge U a⟩)
  · rintro h V ⟨e⟩
    have h' := (isWeaklyContractible_leftMappingSpace_iff_of_adjoint P.adj
      (overcategoryVertex e) z).1 (h _)
    rwa [simplicialOvercategoryProjection_overcategoryVertex] at h'

private theorem isIso_homMk_of_isFinal {C : SSet.{v}} [C.Quasicategory] {a b : C _⦋0⦌}
    (ha : IsFinal C a) (hb : IsFinal C b) (e : Edge a b) : IsIso (homMk e) := by
  obtain ⟨ha'⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ha).isTerminal_homotopyCategory
  obtain ⟨hb'⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hb).isTerminal_homotopyCategory
  exact ⟨ha'.from _, ha'.hom_ext _ _, hb'.hom_ext _ _⟩

variable (hX : IsInfinityTopos.{u, u + 1} X) {o : X _⦋0⦌} (ho : IsInitial X o)
  (hU : isTrivialOn X U (HomotopyCategory.mk U))

include hX

omit [X.Quasicategory] hX in
private theorem small_horn : FunctorToTypes.Small.{u} (Λ[2, 0] : SSet.{u + 1}) := by
  rintro ⟨d⟩
  have h : Function.Injective (((Λ[2, 0] : (Δ[2] : SSet.{u + 1}).Subcomplex).ι).app (op d)) :=
    (mono_iff_injective _).1 inferInstance
  let : Finite ((Δ[2] : SSet.{u + 1}).obj (op d)) := inferInstance
  let : Finite ((Λ[2, 0] : SSet.{u + 1}).obj (op d)) := Finite.of_injective _ h
  infer_instance

omit [X.Quasicategory] in
private theorem hPush (d : (Λ[2, 0] : SSet.{u + 1}) ⟶ X) :
    ∃ c : simplicialRightCone Λ[2, 0] ⟶ X,
      simplicialRightConeDiagram.app Λ[2, 0] ≫ c = d ∧ IsColimitDiagram c := by
  let := small_horn
  exact hX.admitsSmallColimits d

omit [X.Quasicategory] in
private theorem hCart : IsCartesianFibration (arrowEndpoint X 1) :=
  hX.connectivityAmbient.isCartesianFibration

include hU in
/-- The product with `U` inverts the counit when `U` is trivial on itself. -/
private theorem isIso_map_counit (P : ProductFunctor U) (z : X _⦋0⦌) :
    IsIso (homMk ((homEdge P.ε z).map P.r)) := by
  have : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨t, ht⟩ := hX.connectivityAmbient.exists_isFinal
  obtain ⟨ht'⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory
  obtain ⟨ut, -⟩ := exists_homMk_eq (ht'.from (HomotopyCategory.mk U))
  obtain ⟨zt, -⟩ := exists_homMk_eq (ht'.from (HomotopyCategory.mk z))
  obtain ⟨s, hs, hs'⟩ := isPullbackSquare_counit U P.ε (hCart hX) P.bij ht z ut zt
  have hsr : IsPullbackSquare (s ≫ P.r) := by
    have h := P.adj.isLimitDiagram_comp _ hs
    rwa [Category.assoc] at h
  exact isIso_top_of_isPullbackSquare (hs'.comp P.r) hsr
    (isIso_homMk_of_isFinal ((isTrivialOn_iff_isFinal P U).1 hU) (P.adj.isFinal_map ht) _)

omit hX in
/-- The arrows which become equivalences after taking the product with `U`. -/
private def kernel (P : ProductFunctor U) : Set ((Δ[1] : SSet.{u + 1}) ⟶ X) :=
  {f | IsEquivalenceEdge (f ≫ P.r)}

private theorem isStronglySaturated_kernel (P : ProductFunctor U) :
    IsStronglySaturated.{u + 1, u} (kernel P) :=
  have : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
  isStronglySaturated_equivalenceKernel P.r hX.admitsSmallColimits
    (isInfinityTopos_simplicialOvercategory hX U).admitsSmallColimits P.colim

include ho hU in
/-- **The reflector away from `U`.** The pushout `c` of `U ⟵ U × z ⟶ z` is trivial on `U`, and the
arrow `z ⟶ c` belongs to the class away from `U`. -/
private theorem mem_and_isTrivialOn_of_isPushoutSquare (P : ProductFunctor U) {z c : X _⦋0⦌}
    {s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X} (hs : IsPushoutSquare s) {ac : Edge U c}
    {bc : Edge z c}
    (h : IsSquareWithSides s (structEdge U (P.r.app (op ⦋0⦌) z)) (homEdge P.ε z) ac bc) :
    arr bc ∈ awayClass.{u + 1, u} o U ∧ isTrivialOn X U (HomotopyCategory.mk c) := by
  have : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
  constructor
  · have h₁ := right_mem_of_isPushoutSquare (isStronglySaturated_awayClass.{u + 1, u} o U) hs
      (mem_of_eq h.left.symm (mem_awayClass_of_edge ho _ (Edge.id U)))
    exact mem_of_eq h.right h₁
  · have h₁ := bottom_mem_of_isPushoutSquare (isStronglySaturated_kernel hX P) hs
      (mem_of_eq h.top.symm ((isEquivalenceEdge_arr_iff P.r _).2 (isIso_map_counit hX hU P z)))
    have h₂ : IsIso (homMk (ac.map P.r)) :=
      (isEquivalenceEdge_arr_iff P.r _).1 (mem_of_eq (S := kernel P) h.bottom h₁)
    rw [isTrivialOn_iff_isFinal P, ← SimplicialMap.isHFinal_iff_isFinal,
      ← SimplicialMap.isHFinal_iff_of_homotopyCategoryIso (asIso (homMk (ac.map P.r))),
      SimplicialMap.isHFinal_iff_isFinal]
    exact (isTrivialOn_iff_isFinal P U).1 hU

omit hX in
private theorem mem_arrowsInvertedBy (hX : IsInfinityTopos.{u, u + 1} X) {o : X _⦋0⦌}
    (ho : IsInitial X o) {V : X _⦋0⦌} {f : (Δ[1] : SSet.{u + 1}) ⟶ X}
    (hf : f ∈ awayClass.{u + 1, u} o V) : f ∈ arrowsInvertedBy (isTrivialOn X V) :=
  fun z hz ↦ (isTrivialOn_iff_isLocal_awayClass
    (fun _ h p ↦ let := h; hX.admitsSmallColimits p) ho V z).1 hz f hf

omit hX in
/-- An arrow of the class with target trivial on `V` is a localization morphism. -/
private theorem isLocalizationMorphism_of_mem (hX : IsInfinityTopos.{u, u + 1} X) {o : X _⦋0⦌}
    (ho : IsInitial X o) {V A B : X _⦋0⦌} {e : Edge A B}
    (he : arr e ∈ awayClass.{u + 1, u} o V) (hB : isTrivialOn X V (HomotopyCategory.mk B)) :
    IsLocalizationMorphism (isTrivialOn X V) (arr e) := by
  refine (isLocalizationMorphism_iff_mem_arrowsInvertedBy _ _).2
    ⟨?_, mem_arrowsInvertedBy hX ho he⟩
  have h : edgeTarget (arr e) = B := by
    have h := (stdSimplex.δ_comp_yonedaEquiv_symm e.edge (0 : Fin 2)).trans
      (congrArg SSet.yonedaEquiv.symm e.tgt_eq)
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp] at h
    have h' := congrArg SSet.yonedaEquiv h
    rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
    exact h'
  rwa [h]

omit hX in
private theorem isIso_of_mem_of_isTrivialOn (hX : IsInfinityTopos.{u, u + 1} X) {o : X _⦋0⦌}
    (ho : IsInitial X o) {V A B : X _⦋0⦌} {e : Edge A B}
    (he : arr e ∈ awayClass.{u + 1, u} o V) (hA : isTrivialOn X V (HomotopyCategory.mk A))
    (hB : isTrivialOn X V (HomotopyCategory.mk B)) : IsIso (homMk e) := by
  have h := isLocalizationMorphism_of_mem hX ho he hB
  obtain ⟨g, hg⟩ := (h.bijective_homMk_comp hA).2 (𝟙 _)
  refine ⟨g, hg, (h.bijective_homMk_comp hB).1 ?_⟩
  change homMk e ≫ g ≫ homMk e = homMk e ≫ 𝟙 _
  rw [← Category.assoc, show homMk e ≫ g = 𝟙 _ from hg, Category.id_comp, Category.comp_id]

/-- The naturality square of the counit at an arrow. -/
private abbrev counitSquare (P : ProductFunctor U) {A B : X _⦋0⦌} (e : Edge A B) :
    (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X :=
  (arr e ▷ (Δ[1] : SSet.{u + 1})) ≫ P.ε.h

omit hX in
omit [X.Quasicategory] in
private theorem sides_counitSquare (P : ProductFunctor U) {A B : X _⦋0⦌} (e : Edge A B) :
    IsSquareWithSides (counitSquare P e) (e.map (P.r ≫ sliceProj U)) (homEdge P.ε A)
      (homEdge P.ε B) e :=
  isSquareWithSides_homotopy P.ε e

private theorem isPullbackSquare_const_side {A B : X _⦋0⦌} (e : Edge A B) :
    ∃ s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X, IsPullbackSquare s ∧
      IsSquareWithSides s e (Edge.id A) (Edge.id B) e := by
  let v := (arrowVertexEquiv X).symm (arr e)
  let F : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X := SSet.const v
  let : InnerFibration (arrowEndpoint X 1) := (hCart hX).innerFibration
  have hF : IsCartesianEdge (arrowEndpoint X 1) F := by
    exact isPCartesianEdge_const (arrowEndpoint X 1) v
  have hh (i : Fin 2) : arrowSquareHorizontal i ≫ uncurry F = arr e := by
    rw [(sides_uncurry F i).1]
    exact (arrowVertexEquiv X).apply_symm_apply _
  have hid (a : X _⦋0⦌) : arr (Edge.id a) = SSet.const a := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  have hv (i : Fin 2) : arrowSquareVertical i ≫ uncurry F =
      SSet.const ((arrowEndpoint X i).app (op ⦋0⦌) v) := by
    rw [(sides_uncurry F i).2, SSet.const_comp]
  exact ⟨uncurry F, (isCartesianEdge_arrowTarget_iff_isPullbackSquare F).1 hF, (hh 0).symm,
    (hid A).trans ((congrArg SSet.const (arrowEndpoint_symm_arr e).1.symm).trans (hv 0).symm),
    (hid B).trans ((congrArg SSet.const (arrowEndpoint_symm_arr e).2.symm).trans (hv 1).symm),
    (hh 1).symm⟩

include ho hU in
/-- An arrow of the class away from `U` which becomes an equivalence over `U` is an equivalence. -/
private theorem isIso_of_mem_of_isIso_map (P : ProductFunctor U) {A B : X _⦋0⦌} (e : Edge A B)
    (he : arr e ∈ awayClass.{u + 1, u} o U) (heU : IsIso (homMk (e.map P.r))) :
    IsIso (homMk e) := by
  have : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
  have hC := hCart hX
  have hGe : IsIso (homMk (e.map (P.r ≫ sliceProj U))) :=
    Functor.map_isIso (mapHomotopyCategory (sliceProj U)) (homMk (e.map P.r))
  obtain ⟨M, hM⟩ := exists_square_of_comp_eq (e.map (P.r ≫ sliceProj U))
    (structEdge U (P.r.app (op ⦋0⦌) A)) (structEdge U (P.r.app (op ⦋0⦌) B)) (Edge.id U) (by
      rw [homMk_id, Category.comp_id]
      exact overEdge_comp_homMk U (e.map P.r))
  have hMpb : IsPullbackSquare M := by
    obtain ⟨s₂, hs₂, hs₂'⟩ := isPullbackSquare_const_side hX (structEdge U (P.r.app (op ⦋0⦌) B))
    rw [← isPullbackSquare_swap]
    refine isPullbackSquare_of_comp_isIso hC hM.swap hs₂' hs₂ ?_ ?_
    · have h₁ : IsIso (homMk (Edge.id ((sliceProj U).app (op ⦋0⦌) (P.r.app (op ⦋0⦌) B)))) := by
        rw [homMk_id]
        infer_instance
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ hGe h₁
    · have h₁ : IsIso (homMk (Edge.id U)) := by
        rw [homMk_id]
        infer_instance
      exact IsIso.comp_isIso
  let N := counitSquare P e
  have hN : IsSquareWithSides N _ _ _ _ := sides_counitSquare P e
  have hNpb : IsPullbackSquare N :=
    isPullbackSquare_counit_naturality U P.ε hC hX.connectivityAmbient.exists_isFinal P.bij e
  have hcart {T : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X} (hT : IsPullbackSquare T) :
      IsCartesianEdge (arrowEndpoint X 1) (curry T) :=
    (isCartesianEdge_arrowTarget_iff_isPullbackSquare _).2 (by rwa [uncurry_curry])
  have hvert {T : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X} (i : Fin 2) :
      arrowVertexEquiv X ((curry T).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) =
        arrowSquareHorizontal i ≫ T := by
    rw [← (sides_uncurry (curry T) i).1, uncurry_curry]
  have hev {T : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X} (i : Fin 2) :
      curry T ≫ arrowEndpoint X i = arrowSquareVertical i ≫ T := by
    rw [← (sides_uncurry (curry T) i).2, uncurry_curry]
  obtain ⟨s, hs, h₁, h₂⟩ := exists_isPushoutSquare
    (fun d ↦ exists_colimitDiagram_functorSimplicialSet d fun _ ↦ hPush hX _)
    (curry M) (curry N) (by
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.const_comp]
      refine congrArg SSet.const ((arrowVertexEquiv X).injective ?_)
      exact (hvert 0).trans ((hM.left.symm.trans hN.left).trans (hvert 0).symm))
  obtain ⟨hC₁, -⟩ := hX.hasCartesianArrowPushouts s hs (h₁ ▸ hcart hMpb) (h₂ ▸ hcart hNpb)
  obtain ⟨hs₀, hs₁⟩ := (isPushoutSquare_arrow_iff (hPush hX) s).1 hs
  have hside (i : Fin 2) : arrowSquareHorizontal 0 ≫ s ≫ arrowEndpoint X i =
        arrowSquareVertical i ≫ M ∧
      arrowSquareVertical 0 ≫ s ≫ arrowEndpoint X i = arrowSquareVertical i ≫ N := by
    rw [← Category.assoc, h₁, ← Category.assoc, h₂, hev, hev]
    exact ⟨rfl, rfl⟩
  have hW := isStronglySaturated_awayClass.{u + 1, u} o U
  obtain ⟨_, _, _, c₀, xa₀, xb₀, ac₀, bc₀, q₀⟩ := exists_isSquareWithSides (s ≫ arrowEndpoint X 0)
  obtain ⟨_, _, _, c₁, xa₁, xb₁, ac₁, bc₁, q₁⟩ := exists_isSquareWithSides (s ≫ arrowEndpoint X 1)
  obtain ⟨rfl, rfl, h⟩ := eq_of_arr_eq (q₀.left.trans ((hside 0).1.trans hM.top.symm))
  obtain rfl := eq_of_heq h
  obtain ⟨-, rfl, h⟩ := eq_of_arr_eq (q₀.top.trans ((hside 0).2.trans hN.top.symm))
  obtain rfl := eq_of_heq h
  obtain ⟨rfl, rfl, h⟩ := eq_of_arr_eq (q₁.left.trans ((hside 1).1.trans hM.bottom.symm))
  obtain rfl := eq_of_heq h
  obtain ⟨-, rfl, h⟩ := eq_of_arr_eq (q₁.top.trans ((hside 1).2.trans hN.bottom.symm))
  obtain rfl := eq_of_heq h
  obtain ⟨m₀, t₀⟩ := mem_and_isTrivialOn_of_isPushoutSquare hX ho hU P hs₀ q₀
  obtain ⟨m₁, t₁⟩ := mem_and_isTrivialOn_of_isPushoutSquare hX ho hU P hs₁ q₁
  let T := uncurry (arrowSquareHorizontal 1 ≫ s)
  have hT : IsPullbackSquare T := (isCartesianEdge_arrowTarget_iff_isPullbackSquare _).1 hC₁
  obtain ⟨_, _, _, _, xa, xb, ac, l, q⟩ := exists_isSquareWithSides T
  have hleft : arrowSquareHorizontal 0 ≫ T = arr e := by
    rw [(sides_uncurry _ 0).1]
    have : (arrowSquareHorizontal 1 ≫ s).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        (curry N).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
      rw [← h₂]
      rfl
    refine (congrArg (arrowVertexEquiv X) this).trans ?_
    rw [hvert]
    exact hN.right.symm
  have hend (i : Fin 2) : arrowSquareVertical i ≫ T =
      arrowSquareHorizontal 1 ≫ s ≫ arrowEndpoint X i := by
    rw [(sides_uncurry _ i).2, Category.assoc]
  obtain ⟨rfl, rfl, h⟩ := eq_of_arr_eq (q.left.trans hleft)
  obtain rfl := eq_of_heq h
  obtain ⟨-, rfl, h⟩ := eq_of_arr_eq (q.top.trans ((hend 0).trans q₀.right.symm))
  obtain rfl := eq_of_heq h
  obtain ⟨-, rfl, h⟩ := eq_of_arr_eq (q.bottom.trans ((hend 1).trans q₁.right.symm))
  obtain rfl := eq_of_heq h
  obtain ⟨g, hg⟩ := exists_homMk_eq (homMk xa ≫ homMk ac)
  have hl : arr l ∈ awayClass.{u + 1, u} o _ :=
    mem_right hW (q.homMk_comp_eq.symm.trans hg.symm) m₀ (mem_comp hW hg.symm he m₁)
  rw [← isPullbackSquare_swap] at hT
  exact isIso_top_of_isPullbackSquare q.swap hT (isIso_of_mem_of_isTrivialOn hX ho hl t₀ t₁)

include ho hU in
/-- The naturality square of the counit at an arrow of the class away from `U` is a pushout
square. -/
private theorem isPushoutSquare_counitSquare (P : ProductFunctor U) {A B : X _⦋0⦌} (e : Edge A B)
    (he : arr e ∈ awayClass.{u + 1, u} o U) : IsPushoutSquare (counitSquare P e) := by
  have : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
  have hN := sides_counitSquare P e
  obtain ⟨s, hs, h₁, h₂⟩ := exists_isPushoutSquare (hPush hX)
    (arr (e.map (P.r ≫ sliceProj U))) (arr (homEdge P.ε A)) (by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
      exact congrArg _ ((e.map (P.r ≫ sliceProj U)).src_eq.trans (homEdge P.ε A).src_eq.symm))
  obtain ⟨_, _, _, _, xa, xb, ac, bc, q⟩ := exists_isSquareWithSides s
  obtain ⟨rfl, rfl, h⟩ := eq_of_arr_eq (q.left.trans h₁)
  obtain rfl := eq_of_heq h
  obtain ⟨-, rfl, h⟩ := eq_of_arr_eq (q.top.trans h₂)
  obtain rfl := eq_of_heq h
  obtain ⟨k, hk₁, hk₂, hk⟩ := exists_comparison_of_isPushoutSquare hs q hN
  have hR := isStronglySaturated_kernel hX P
  have hεR (z : X _⦋0⦌) : arr (homEdge P.ε z) ∈ kernel P :=
    (isEquivalenceEdge_arr_iff P.r _).2 (isIso_map_counit hX hU P z)
  have hW := isStronglySaturated_awayClass.{u + 1, u} o U
  refine hk (isIso_of_mem_of_isIso_map hX ho hU P k ?_ ((isEquivalenceEdge_arr_iff P.r _).1 ?_))
  · refine mem_right hW hk₂ ?_ he
    exact mem_of_eq q.right (right_mem_of_isPushoutSquare hW hs
      (mem_of_eq q.left.symm (mem_awayClass_of_edge ho _ (structEdge U _))))
  · refine mem_right hR hk₁ ?_ (hεR B)
    exact mem_of_eq q.bottom
      (bottom_mem_of_isPushoutSquare hR hs (mem_of_eq q.top.symm (hεR _)))

include ho hU in
/-- The class away from `U` is stable under pullback when `U` is trivial on itself. -/
private theorem left_mem_of_isPullbackSquare_of_isTrivialOn (P : ProductFunctor U)
    {σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X} (hσ : IsPullbackSquare σ) {x a b c : X _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (h : IsSquareWithSides σ xa xb ac bc) (hbc : arr bc ∈ awayClass.{u + 1, u} o U) :
    arr xa ∈ awayClass.{u + 1, u} o U := by
  have hC := hCart hX
  let := small_horn
  let N := counitSquare P bc
  have hN : IsSquareWithSides N _ _ _ _ := sides_counitSquare P bc
  have hColim (d : (Λ[2, 0] : SSet.{u + 1}) ⟶ X) : ∃ c, IsInfinityColimit d c := by
    obtain ⟨c, hc, hc'⟩ := hPush hX d
    refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨c, hc⟩, ?_⟩
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact hc'
  obtain ⟨β, hβ, hβ₁, hβf, hβ₀⟩ := exists_isPushoutSquare_baseChange
    (hX.hasSmallUniversalColimits_anyUniverse _) hColim
    (isPushoutSquare_counitSquare hX ho hU P bc hbc)
    (SSet.const ((arrowVertexEquiv X).symm (arr ac))) (by
      rw [SSet.const_comp, (arrowEndpoint_symm_arr ac).2, ← Category.assoc,
        inr_horn20RightConeIsoSquare, SSet.const_comp]
      refine congrArg SSet.const (Eq.symm ?_)
      have h' := congrArg (fun f ↦ f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) hN.right
      exact h'.symm.trans (arr_app_one bc))
  let T := uncurry (arrowSquareHorizontal 1 ≫ β)
  have hT : IsPullbackSquare T := (isCartesianEdge_arrowTarget_iff_isPullbackSquare _).1
    ((isCartesianTransformation_edge_iff hC _).1 fun e ↦ by
      rw [← Category.assoc]
      exact hβ _)
  obtain ⟨_, _, _, _, xa', xb', ac', bc', q⟩ := exists_isSquareWithSides T
  have hr : arrowSquareHorizontal 1 ≫ T = arr ac := by
    rw [(sides_uncurry _ 1).1]
    have h' := hβf
    rw [← Category.assoc, inr_horn20RightConeIsoSquare, SSet.const_comp] at h'
    have h'' := congrArg SSet.yonedaEquiv h'
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h''
    exact (congrArg (arrowVertexEquiv X) h'').trans ((arrowVertexEquiv X).apply_symm_apply _)
  have hend (i j : Fin 2) : arrowSquareVertical i ≫ uncurry (arrowSquareHorizontal j ≫ β) =
      arrowSquareHorizontal j ≫ β ≫ arrowEndpoint X i := by
    rw [(sides_uncurry _ i).2, Category.assoc]
  obtain ⟨rfl, rfl, h'⟩ := eq_of_arr_eq (q.right.trans hr)
  obtain rfl := eq_of_heq h'
  obtain ⟨rfl, -, h'⟩ := eq_of_arr_eq (q.bottom.trans ((hend 1 1).trans (by
    rw [hβ₁]; exact hN.right.symm)))
  obtain rfl := eq_of_heq h'
  have hW := isStronglySaturated_awayClass.{u + 1, u} o U
  refine mem_of_areHomotopic hW (IsPullbackSquare.areHomotopic_left
    ((isPullbackSquare_swap _).2 hT) hσ q.swap h) ?_
  change arr xb' ∈ _
  refine mem_of_eq (q.top.trans (hend 0 1)) ?_
  refine right_mem_of_isPushoutSquare hW hβ₀ ?_
  obtain ⟨_, _, _, _, xa₀, xb₀, ac₀, bc₀, q₀⟩ :=
    exists_isSquareWithSides (uncurry (arrowSquareHorizontal 0 ≫ β))
  obtain ⟨-, rfl, h'⟩ := eq_of_arr_eq (q₀.bottom.trans ((hend 1 0).trans (by
    rw [hβ₁]; exact hN.left.symm)))
  obtain ⟨g, -⟩ := exists_homMk_eq (homMk bc₀ ≫ homMk (structEdge U _))
  exact mem_of_eq ((hend 0 0).symm.trans q₀.top.symm) (mem_awayClass_of_edge ho xb₀ g)

end Subterminal

/-! ### Reduction to subterminal objects -/

section Reduction

variable {X : SSet.{u + 1}} [X.Quasicategory]

private theorem small_simplexCategoryNerve_op :
    FunctorToTypes.Small.{u} (simplexCategoryNerve.{u + 1}).op := by
  intro d
  change Small.{u} (ComposableArrows (AsSmall.{u + 1} SimplexCategory)
    (SimplexCategory.rev.obj d.unop).len)
  let e : ComposableArrows (AsSmall.{u + 1} SimplexCategory) (SimplexCategory.rev.obj d.unop).len ≃
      ComposableArrows SimplexCategory (SimplexCategory.rev.obj d.unop).len :=
    { toFun := fun F ↦ F ⋙ AsSmall.down
      invFun := fun G ↦ G ⋙ AsSmall.up
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact small_of_injective e.injective

/-- Every vertex of the simplicial index has an edge to the vertex `[0]`. -/
private theorem nonempty_edge_zero (n : (simplexCategoryNerve.{u}).op _⦋0⦌) :
    Nonempty ((simplexCategoryNerve.{u}).op.Edge n
      (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋0⦌)))) := by
  let f : AsSmall.up.obj ⦋0⦌ ⟶ (SSet.opObjEquiv n).obj 0 := AsSmall.up.map
    (SimplexCategory.const ⦋0⦌ (AsSmall.down.obj ((SSet.opObjEquiv n).obj 0)) 0)
  let e : (simplexCategoryNerve.{u}).Edge (nerveVertex (AsSmall.up.obj ⦋0⦌)) (SSet.opObjEquiv n) :=
    SSet.Edge.mk (ComposableArrows.mk₁ f) (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
  exact ⟨SSet.Edge.mk (opEdge e).edge
    ((opEdge e).src_eq.trans (Equiv.symm_apply_apply _ n)) (opEdge e).tgt_eq⟩

/-- The objects `Z` such that `o ⟶ Z` belongs to a strongly saturated class, for an initial object
`o`, are closed under small colimits. -/
theorem mem_of_isColimitDiagram_of_isInitial {C K : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsStronglySaturated.{u, w} S)
    {o : C _⦋0⦌} (ho : IsInitial C o) (hK : FunctorToTypes.Small.{w} K)
    {p : simplicialRightCone K ⟶ C} (hp : IsColimitDiagram p)
    (hmem : ∀ (k : K _⦋0⦌) (e : Edge o ((simplicialRightConeDiagram.app K ≫ p).app (op ⦋0⦌) k)),
      SSet.yonedaEquiv.symm e.edge ∈ S)
    (e : Edge o (p.app (op ⦋0⦌) (simplicialRightConeVertex K))) :
    SSet.yonedaEquiv.symm e.edge ∈ S := by
  let π := simplicialUndercategoryProjection (SSet.const o : (Δ[0] : SSet.{u}) ⟶ C)
  have : (simplicialUndercategory (SSet.const o : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialUndercategory _
  have hπ : trivialKanFibrations π :=
    (isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection o).1 ho
  have hπ' : (MorphismProperty.monomorphisms SSet.{u}).rlp π := by
    rwa [← trivialKanFibrations_eq_rlp_monomorphisms]
  obtain ⟨q, hq⟩ : ∃ q, q ≫ π = p := by
    have : Mono (initial.to (simplicialRightCone K)) := initialIsInitial.mono_from _
    have := hπ' (initial.to (simplicialRightCone K))
      (MorphismProperty.monomorphisms.infer_property _)
    have sq : CommSq (initial.to _) (initial.to (simplicialRightCone K)) π p :=
      ⟨initial.hom_ext _ _⟩
    exact ⟨sq.lift, sq.fac_right⟩
  have hqc : IsColimitDiagram q :=
    (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences π).2
        (SSet.categoricalEquivalence_of_rlp_monomorphisms hπ')) q).1 (hq ▸ hp)
  have hedge (y : (simplicialUndercategory (SSet.const o : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
      ∃ e : Edge o (π.app (op ⦋0⦌) y), SSet.yonedaEquiv.symm e.edge = undercategoryEdge y := by
    refine ⟨Edge.mk (SSet.yonedaEquiv (undercategoryEdge y)) ?_ ?_, Equiv.symm_apply_apply _ _⟩
    · rw [← stdSimplex.yonedaEquiv_δ_comp, undercategoryEdge_source, SSet.yonedaEquiv_const]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, undercategoryEdge, ← Category.assoc,
        show stdSimplex.δ (0 : Fin 2) ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv = simplicialJoinInr _ _
          from (Iso.comp_inv_eq _).2
            LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr.symm,
        simplicialUndercategoryVertexEquiv_apply_val, ← simplicialUndercategoryProjection_homEquiv,
        SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  obtain ⟨ho'⟩ := (SimplicialMap.isHInitial_of_isInitial ho).isInitial_homotopyCategory
  have h := hS.undercategory_colimit ⟨o, ho⟩ hK q hqc fun k ↦ by
    obtain ⟨e₁, he₁⟩ := hedge ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k)
    rw [← he₁]
    subst hq
    exact hmem k e₁
  obtain ⟨e', he'⟩ := hedge (q.app (op ⦋0⦌) (simplicialRightConeVertex K))
  subst hq
  rw [← he'] at h
  exact (hS.mem_iff_of_homMk_eq (ho'.hom_ext (homMk e) (homMk e'))).2 h

/-- An object `Z` over the target of an effective epimorphism `U ⟶ V` is the colimit of a
simplicial diagram of objects over `U`. -/
private theorem exists_isColimitDiagram_of_isEffectiveEpimorphism {C : SSet.{u}} [C.Quasicategory]
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    (hUniv : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    {U V Z : C _⦋0⦌} {g : C.Edge U V} (hg : IsEffectiveEpimorphism g) (h : Edge Z V) :
    ∃ p : simplicialRightCone (simplexCategoryNerve.{u}).op ⟶ C, IsColimitDiagram p ∧
      p.app (op ⦋0⦌) (simplicialRightConeVertex _) = Z ∧
      ∀ k, Nonempty (Edge ((simplicialRightConeDiagram.app _ ≫ p).app (op ⦋0⦌) k) U) := by
  obtain ⟨W, hCech, hRes⟩ := (isEffectiveEpimorphism_iff g).1 hg
  let K := (simplexCategoryNerve.{u}).op
  let q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C := augmentedSimplicialObjectConeEquiv C W
  have hq : IsColimitDiagram q := hRes
  let v := (arrowVertexEquiv C).symm (SSet.yonedaEquiv.symm h.edge)
  have hv := arrowEndpoint_symm_arr h
  obtain ⟨α, hα, hα₁, hαv, hα₀⟩ := exists_isCartesianTransformation_isColimitDiagram hUniv hColim hq
    (SSet.const v) (by
      rw [SSet.const_comp, hv.2, augmentedSimplicialObjectConeEquiv_inr]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, ← hCech.augmentation,
        AugmentedSimplicialObjectIn.augmentationVertex, SSet.yonedaEquiv_comp]
      rfl)
  refine ⟨α ≫ arrowEndpoint C 0, hα₀, ?_, fun k ↦ ?_⟩
  · have h' := congrArg (fun f ↦ (arrowEndpoint C 0).app (op ⦋0⦌) (SSet.yonedaEquiv f)) hαv
    rw [SSet.yonedaEquiv_const] at h'
    exact h'.trans hv.1
  · let e₁ := arrowVertexEdge (α.app (op ⦋0⦌) ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k))
    have hend : (arrowEndpoint C 1).app (op ⦋0⦌)
        (α.app (op ⦋0⦌) ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k)) =
          (simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k := by
      rw [← hα₁]
      rfl
    obtain ⟨e⟩ := nonempty_edge_zero k
    have h₀ : (simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌)
        (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋0⦌))) = U := by
      rw [show simplicialRightConeDiagram.app K ≫ q = W.forget from
          augmentedSimplicialObjectConeEquiv_inl W]
      exact (W.forget.yonedaEquiv_degree 0).symm.trans hCech.degree_zero
    let e₂ := e.map (simplicialRightConeDiagram.app K ≫ q)
    obtain ⟨e₃, -⟩ := exists_homMk_eq (homMk e₁ ≫
      homMk (Edge.mk e₂.edge (e₂.src_eq.trans hend.symm) (e₂.tgt_eq.trans h₀)))
    exact ⟨e₃⟩

variable (hX : IsInfinityTopos.{u, u + 1} X)

omit [X.Quasicategory] in
include hX in
private theorem exists_isInfinityColimit {K : SSet.{u + 1}} (hK : FunctorToTypes.Small.{u} K)
    (d : K ⟶ X) : ∃ c, IsInfinityColimit d c := by
  obtain ⟨c, hc, hc'⟩ := hX.admitsSmallColimits d
  refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨c, hc⟩, ?_⟩
  rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]

include hX in
/-- The class away from `U` depends only on the support of `U`: the two ends of an effective
epimorphism `U ⟶ V` give the same class. -/
theorem awayClass_eq_of_isEffectiveEpimorphism {o U V : X _⦋0⦌} (ho : IsInitial X o)
    {g : Edge U V} (hg : IsEffectiveEpimorphism g) :
    awayClass.{u + 1, u} o U = awayClass.{u + 1, u} o V := by
  refine (awayClass_subset_of_edge g).antisymm fun f hf ↦
    hf _ (isStronglySaturated_awayClass o U) ?_
  rintro f ⟨Z, ⟨h⟩, hs, ht⟩
  let := small_simplexCategoryNerve_op.{u}
  obtain ⟨p, hp, rfl, hpU⟩ := exists_isColimitDiagram_of_isEffectiveEpimorphism
    (exists_isInfinityColimit hX inferInstance) (hX.hasSmallUniversalColimits_anyUniverse _) hg h
  have hfe : ∃ e : Edge o (p.app (op ⦋0⦌) (simplicialRightConeVertex _)), arr e = f := by
    refine ⟨Edge.mk (SSet.yonedaEquiv f) ?_ ?_, Equiv.symm_apply_apply _ f⟩
    · rw [← stdSimplex.yonedaEquiv_δ_comp, hs, SSet.yonedaEquiv_const]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ht, SSet.yonedaEquiv_const]
  obtain ⟨e, rfl⟩ := hfe
  exact mem_of_isColimitDiagram_of_isInitial (isStronglySaturated_awayClass o U) ho inferInstance hp
    (fun k e ↦ mem_awayClass_of_edge ho e (hpU k).some) e

include hX in
/-- Every object has an effective epimorphism to an object which is trivial on itself, namely to
its image in the final object. -/
private theorem exists_support (U : X _⦋0⦌) : ∃ (V : X _⦋0⦌) (g : Edge U V),
    IsEffectiveEpimorphism g ∧ IsTruncatedObject (-1) V ∧
      isTrivialOn X V (HomotopyCategory.mk V) := by
  obtain ⟨t, ht⟩ := hX.connectivityAmbient.exists_isFinal
  obtain ⟨ht'⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory
  obtain ⟨f, -⟩ := exists_homMk_eq (ht'.from (HomotopyCategory.mk U))
  obtain ⟨V, g, m, hg, hm, -⟩ := hX.exists_image f
  have hV : IsTruncatedObject (-1) V := by
    have : (sliceOver t).Quasicategory := quasicategory_simplicialOvercategory _
    have h := (isTruncatedMorphism_iff_isTruncatedObject_overcategory (-1) m).1 hm
    have ht₁ : SSet.categoricalEquivalences (sliceProj t) := by
      have h₁ := (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t).1 ht
      rw [trivialKanFibrations_eq_rlp_monomorphisms] at h₁
      exact SSet.categoricalEquivalence_of_rlp_monomorphisms h₁
    rw [← isTruncatedObject_iff_of_categoricalEquivalence ht₁,
      simplicialOvercategoryProjection_overcategoryVertex] at h
    exact h
  refine ⟨V, g, hg, hV, (mem_fullSubcategory_obj_zero (isTrivialOn X V) V).1 ?_⟩
  change V ∈ (closedSubtopos X V).obj (op ⦋0⦌)
  rw [closedSubtopos_eq_closedComplement]
  exact (mem_closedComplement_iff V V).2 ((isTrivialOn_iff_of_subterminal hV).2 ⟨𝟙 _⟩)

end Reduction

/-! ### HTT Proposition 7.3.2.3 -/

section Main

variable {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) {o : X _⦋0⦌} (ho : IsInitial X o)
  (U : X _⦋0⦌)

include hX ho

/-- **HTT Proposition 7.3.2.3, stability under pullback.** Let `U` be an object of an ∞-topos `X`.
In a pullback square
```
  x ⟶ b
  ↓    ↓
  a ⟶ c
```
if `b ⟶ c` belongs to the strongly saturated class generated by the arrows `∅ ⟶ V` such that there
is an arrow `V ⟶ U`, then so does `x ⟶ a`. -/
theorem mem_awayClass_of_isPullbackSquare {σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X}
    (hσ : IsPullbackSquare σ) {x a b c : X _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c}
    {bc : Edge b c} (h : IsSquareWithSides σ xa xb ac bc)
    (hbc : SSet.yonedaEquiv.symm bc.edge ∈ awayClass.{u + 1, u} o U) :
    SSet.yonedaEquiv.symm xa.edge ∈ awayClass.{u + 1, u} o U := by
  let : X.Quasicategory := hX.quasicategory
  obtain ⟨V, g, hg, -, hV⟩ := exists_support hX U
  obtain ⟨P⟩ := exists_productFunctor hX V
  rw [awayClass_eq_of_isEffectiveEpimorphism hX ho hg] at hbc ⊢
  exact left_mem_of_isPullbackSquare_of_isTrivialOn hX ho hV P hσ h hbc

/-- **HTT Proposition 7.3.2.3, stability under pullback**, for arbitrary pullback squares. -/
theorem isPullbackStableArrowClass_awayClass :
    IsPullbackStableArrowClass (awayClass.{u + 1, u} o U) := by
  let : X.Quasicategory := hX.quasicategory
  intro F hF hmem
  have hF' : IsPullbackSquare (uncurry F) :=
    (isCartesianEdge_arrowTarget_iff_isPullbackSquare F).1
      ((isCartesianEdge_arrowTarget_iff_isLimitDiagram F).2 hF)
  obtain ⟨_, _, _, _, xa, xb, ac, bc, q⟩ := exists_isSquareWithSides (uncurry F)
  have hv (i : Fin 2) : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ F)) =
      arrowSquareHorizontal i ≫ uncurry F := by
    rw [(sides_uncurry F i).1]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rw [show Fin.rev (0 : Fin 2) = 1 from rfl, stdSimplex.δ_one_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const]
    · rw [show Fin.rev (1 : Fin 2) = 0 from rfl, stdSimplex.δ_zero_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const]
  have h₁ := (hv 1).trans q.right.symm
  have h₀ := (hv 0).trans q.left.symm
  exact h₀.symm ▸ mem_awayClass_of_isPullbackSquare hX ho U hF' q (h₁ ▸ hmem)

end Main

/-! ### Clause (1): generation by monomorphisms, and independence of the initial object -/

private theorem small_initial : FunctorToTypes.Small.{u} (⊥_ SSet.{v}) := by
  intro d
  exact small_of_injective (f := fun _ ↦ (PUnit.unit : PUnit.{1})) fun x _ _ ↦
    PEmpty.elim ((initial.to ((Functor.const _).obj (PEmpty : Type v))).app d x)

section Generators

variable {X : SSet.{u + 1}}

/-- The generators printed in HTT Proposition 7.3.2.3: all arrows `∅ ⟶ V` where `∅` is an initial
object and there is an arrow `V ⟶ U`. The initial object is allowed to vary; compare
`awayGenerators`, where it is fixed. -/
@[expose] def initialArrowsOver (U : X _⦋0⦌) : Set ((Δ[1] : SSet.{u + 1}) ⟶ X) :=
  {f | ∃ (o V : X _⦋0⦌) (e : Edge o V), IsInitial X o ∧ Nonempty (Edge V U) ∧
    SSet.yonedaEquiv.symm e.edge = f}

theorem awayGenerators_subset_initialArrowsOver {o : X _⦋0⦌} (ho : IsInitial X o) (U : X _⦋0⦌) :
    awayGenerators o U ⊆ initialArrowsOver U := by
  rintro f ⟨V, hV, hs, ht⟩
  refine ⟨o, V, Edge.mk (SSet.yonedaEquiv f) ?_ ?_, ho, hV, Equiv.symm_apply_apply _ f⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, hs, SSet.yonedaEquiv_const]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ht, SSet.yonedaEquiv_const]

/-- The class generated by the arrows out of one initial object contains the arrows out of all
initial objects. -/
theorem stronglySaturatedClosure_initialArrowsOver [X.Quasicategory] {o : X _⦋0⦌}
    (ho : IsInitial X o) (U : X _⦋0⦌) :
    stronglySaturatedClosure.{u + 1, u} (initialArrowsOver U) = awayClass.{u + 1, u} o U := by
  refine ((stronglySaturatedClosure_subset_iff (isStronglySaturated_awayClass o U)).2 ?_).antisymm
    fun f hf ↦ hf _ (isLeast_stronglySaturatedClosure _).1.1
      ((awayGenerators_subset_initialArrowsOver ho U).trans
        (isLeast_stronglySaturatedClosure _).1.2)
  rintro f ⟨o', V, e, -, ⟨g⟩, rfl⟩
  exact mem_awayClass_of_edge ho e g

/-- The generators are monomorphisms (HTT Lemma 7.3.2.2). -/
theorem initialArrowsOver_subset_monomorphismArrows [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (U : X _⦋0⦌) :
    initialArrowsOver U ⊆ monomorphismArrows X := by
  rintro f ⟨o, V, e, ho, -, rfl⟩
  let : FunctorToTypes.Small.{u} (⊥_ SSet.{u + 1}) := small_initial
  refine isMonomorphism_of_isInitialSource (hX.hasSmallUniversalColimits_anyUniverse _)
    (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge))) ?_
  rwa [Equiv.apply_symm_apply, e.src_eq]

/-- **HTT Proposition 7.3.2.3.** Let `X` be an ∞-topos, let `U` be an object of `X`, and let `S` be
the smallest strongly saturated class of arrows of `X` containing the arrows `∅ ⟶ V` such that `∅`
is initial and there is an arrow `V ⟶ U`. Then `S` is topological (HTT Definition 6.2.1.4): it is
strongly saturated, it is generated as a strongly saturated class by a set of monomorphisms, and it
is stable under pullback. -/
theorem isTopological_stronglySaturatedClosure_initialArrowsOver
    (hX : IsInfinityTopos.{u, u + 1} X) (U : X _⦋0⦌) :
    let : X.Quasicategory := hX.quasicategory
    let S := stronglySaturatedClosure.{u + 1, u} (initialArrowsOver U)
    IsStronglySaturated.{u + 1, u} S ∧
      (∃ M, M ⊆ S ∧ M ⊆ monomorphismArrows X ∧ stronglySaturatedClosure.{u + 1, u} M = S) ∧
      IsPullbackStableArrowClass S := by
  let : X.Quasicategory := hX.quasicategory
  obtain ⟨o, ho⟩ := hasInitialObject_of_admitsSmallColimits hX.admitsSmallColimits
  refine ⟨(isLeast_stronglySaturatedClosure _).1.1, ⟨initialArrowsOver U,
    (isLeast_stronglySaturatedClosure _).1.2,
    initialArrowsOver_subset_monomorphismArrows hX U, rfl⟩,
    ?_⟩
  rw [stronglySaturatedClosure_initialArrowsOver ho U]
  exact isPullbackStableArrowClass_awayClass hX ho U

end Generators

/-! ### The left exact reflection onto the closed subtopos -/

section Reflection

variable {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)

/-- Triviality on `U` depends only on the support of `U`. -/
private theorem isTrivialOn_eq_of_isEffectiveEpimorphism [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {U V : X _⦋0⦌} {g : Edge U V}
    (hg : IsEffectiveEpimorphism g) : isTrivialOn X U = isTrivialOn X V := by
  let := small_simplexCategoryNerve_op.{u}
  exact funext fun z ↦ propext (isTrivialOn_iff_of_isEffectiveEpimorphism
    (exists_isInfinityColimit hX inferInstance) (hX.hasSmallUniversalColimits_anyUniverse _) hg z)

include hX

/-- **The reflector.** Every object `z` of an ∞-topos has an arrow `z ⟶ c` in the class away from
`U` whose target is trivial on `U`. -/
theorem exists_mem_awayClass_isTrivialOn {o : X _⦋0⦌} (ho : IsInitial X o) (U z : X _⦋0⦌) :
    ∃ (c : X _⦋0⦌) (e : Edge z c), SSet.yonedaEquiv.symm e.edge ∈ awayClass.{u + 1, u} o U ∧
      isTrivialOn X U (HomotopyCategory.mk c) := by
  let : X.Quasicategory := hX.quasicategory
  obtain ⟨V, g, hg, -, hV⟩ := exists_support hX U
  obtain ⟨P⟩ := exists_productFunctor hX V
  rw [awayClass_eq_of_isEffectiveEpimorphism hX ho hg,
    isTrivialOn_eq_of_isEffectiveEpimorphism hX hg]
  let s₁ := structEdge V (P.r.app (op ⦋0⦌) z)
  let s₂ := homEdge P.ε z
  obtain ⟨s, hs, h₁, h₂⟩ := exists_isPushoutSquare (hPush hX) (arr s₁) (arr s₂) (by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg _ (s₁.src_eq.trans s₂.src_eq.symm))
  obtain ⟨_, _, _, c, xa, xb, ac, bc, q⟩ := exists_isSquareWithSides s
  obtain ⟨rfl, rfl, h⟩ := eq_of_arr_eq (q.left.trans h₁)
  obtain rfl := eq_of_heq h
  obtain ⟨-, rfl, h⟩ := eq_of_arr_eq (q.top.trans h₂)
  obtain rfl := eq_of_heq h
  exact ⟨c, bc, mem_and_isTrivialOn_of_isPushoutSquare hX ho hV P hs q⟩

/-- The objects of an ∞-topos which are trivial on `U` form a reflective subcategory. -/
theorem isReflectiveSubcategory_isTrivialOn (U : X _⦋0⦌) :
    IsReflectiveSubcategory (isTrivialOn X U) := by
  let : X.Quasicategory := hX.quasicategory
  obtain ⟨o, ho⟩ := hasInitialObject_of_admitsSmallColimits hX.admitsSmallColimits
  refine isReflectiveSubcategory_of_forall_exists_isLocalizationMorphism _ fun z ↦ ?_
  obtain ⟨c, e, he, hc⟩ := exists_mem_awayClass_isTrivialOn hX ho U z
  refine ⟨arr e, ?_, isLocalizationMorphism_of_mem hX ho he hc⟩
  have h := congrArg SSet.yonedaEquiv ((stdSimplex.δ_comp_yonedaEquiv_symm
    e.edge (1 : Fin 2)).trans (congrArg SSet.yonedaEquiv.symm e.src_eq))
  rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
    Equiv.apply_symm_apply] at h
  exact h

/-- A reflector onto the objects trivial on `U` inverts exactly the arrows of the class away
from `U`. -/
theorem invertedArrows_eq_awayClass {o : X _⦋0⦌} (ho : IsInitial X o) (U : X _⦋0⦌)
    {L : X ⟶ (closedSubtopos X U : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (closedSubtopos X U).ι) :
    invertedArrows L = awayClass.{u + 1, u} o U := by
  let : X.Quasicategory := hX.quasicategory
  have : (closedSubtopos X U : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨adj⟩ := hL.nonempty_adjunction
  obtain ⟨ff⟩ := (closedSubtopos_inclusion_isFullyFaithful U).ordinary
  have hW := isStronglySaturated_awayClass.{u + 1, u} o U
  have : (mapHomotopyCategory (closedSubtopos X U).ι).Full := ff.full
  have : (mapHomotopyCategory (closedSubtopos X U).ι).Faithful := ff.faithful
  -- Arrows of the class induce bijections on homotopy classes of maps to trivial objects.
  have hbij {A B z : X _⦋0⦌} (e : Edge A B) (he : arr e ∈ awayClass.{u + 1, u} o U)
      (hz : isTrivialOn X U (HomotopyCategory.mk z)) : Function.Bijective
        fun s : HomotopyCategory.mk B ⟶ HomotopyCategory.mk z ↦ homMk e ≫ s := by
    obtain ⟨c, b, hb, hc⟩ := exists_mem_awayClass_isTrivialOn hX ho U B
    obtain ⟨a, ha⟩ := exists_homMk_eq (homMk e ≫ homMk b)
    have h₁ := (isLocalizationMorphism_of_mem hX ho hb hc).bijective_homMk_comp hz
    have h₂ := (isLocalizationMorphism_of_mem hX ho (mem_comp hW ha.symm he hb)
      hc).bijective_homMk_comp hz
    refine (Function.Bijective.of_comp_iff _ h₁).1 ?_
    convert h₂ using 2 with s
    change homMk e ≫ homMk b ≫ s = homMk a ≫ s
    rw [ha, Category.assoc]
  have hinv {A B : X _⦋0⦌} (e : Edge A B) :
      arr e ∈ invertedArrows L ↔ IsIso ((mapHomotopyCategory L).map (homMk e)) :=
    (isIso_homMk_iff_nonempty_invStruct _).symm.trans (isEquivalenceEdge_arr_iff L e)
  have hmem {A B : X _⦋0⦌} (e : Edge A B) (he : arr e ∈ awayClass.{u + 1, u} o U) :
      IsIso ((mapHomotopyCategory L).map (homMk e)) := by
    refine isIso_of_coyoneda_map_bijective _ fun z ↦ ?_
    obtain ⟨z, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
    have hz : isTrivialOn X U (HomotopyCategory.mk z.1) :=
      (mem_fullSubcategory_obj_zero (isTrivialOn X U) z.1).1 z.2
    let φ (C : X.HomotopyCategory) := adj.homEquiv C (HomotopyCategory.mk z)
    have h : (fun x ↦ (mapHomotopyCategory L).map (homMk e) ≫ x) =
        (φ (HomotopyCategory.mk A)).symm ∘ (fun s ↦ homMk e ≫ s) ∘ φ (HomotopyCategory.mk B) :=
      funext fun x ↦ ((Equiv.symm_apply_eq _).2 (adj.homEquiv_naturality_left _ _).symm).symm
    refine (congrArg Function.Bijective h).mpr ?_
    exact (φ _).symm.bijective.comp ((hbij e he hz).comp (φ _).bijective)
  ext f
  obtain ⟨A, B, e, rfl⟩ := exists_edge f
  rw [hinv]
  refine ⟨fun h ↦ ?_, hmem e⟩
  obtain ⟨a, eA, hA, ha⟩ := exists_mem_awayClass_isTrivialOn hX ho U A
  obtain ⟨b, eB, hB, hb⟩ := exists_mem_awayClass_isTrivialOn hX ho U B
  obtain ⟨g, hg⟩ := (hbij eA hA hb).2 (homMk e ≫ homMk eB)
  obtain ⟨g, rfl⟩ := exists_homMk_eq g
  have hgL : IsIso ((mapHomotopyCategory L).map (homMk g)) := by
    have := hmem eA hA
    have := hmem eB hB
    have h' := congrArg (mapHomotopyCategory L).map hg
    rw [Functor.map_comp, Functor.map_comp] at h'
    have : IsIso ((mapHomotopyCategory L).map (homMk eA) ≫ (mapHomotopyCategory L).map (homMk g)) :=
      h' ▸ inferInstance
    exact IsIso.of_isIso_comp_left ((mapHomotopyCategory L).map (homMk eA)) _
  have hη {z : X _⦋0⦌} (hz : isTrivialOn X U (HomotopyCategory.mk z)) :
      IsIso (adj.unit.app (HomotopyCategory.mk z)) := by
    let z' : (closedSubtopos X U : SSet.{u + 1}) _⦋0⦌ :=
      ⟨z, (mem_fullSubcategory_obj_zero (isTrivialOn X U) z).2 hz⟩
    exact adj.isIso_unit_app_of_iso (X := HomotopyCategory.mk z') (Iso.refl _)
  have hgI : IsIso (homMk g) := by
    have := hη ha
    have := hη hb
    have h' := adj.unit.naturality (homMk g)
    have : IsIso (homMk g ≫ adj.unit.app (HomotopyCategory.mk b)) := by
      refine h' ▸ ?_
      dsimp only [Functor.comp_map]
      infer_instance
    exact IsIso.of_isIso_comp_right (homMk g) (adj.unit.app (HomotopyCategory.mk b))
  obtain ⟨d, hd⟩ := exists_homMk_eq (homMk e ≫ homMk eB)
  refine mem_left hW hd.symm hB (mem_comp hW (hg.trans hd.symm) hA ?_)
  exact hW.mem_of_isEquivalenceEdge ⟨o, ho⟩ (by
    have h := (isEquivalenceEdge_arr_iff (𝟙 X) g).2 hgI
    rwa [Category.comp_id] at h)

/-- If `z ⟶ c` belongs to the class away from `U` and `c` is trivial on `U`, then `c` is the value
of a reflector on `z`. -/
theorem nonempty_iso_reflector {o : X _⦋0⦌} (ho : IsInitial X o) {U : X _⦋0⦌}
    {L : X ⟶ (closedSubtopos X U : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (closedSubtopos X U).ι) {z : X _⦋0⦌}
    (c : (closedSubtopos X U : SSet.{u + 1}) _⦋0⦌) (e : Edge z c.1)
    (he : SSet.yonedaEquiv.symm e.edge ∈ awayClass.{u + 1, u} o U) :
    Nonempty (HomotopyCategory.mk (L.app (op ⦋0⦌) z) ≅ HomotopyCategory.mk c) := by
  let : X.Quasicategory := hX.quasicategory
  have : (closedSubtopos X U : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨adj⟩ := hL.nonempty_adjunction
  obtain ⟨ff⟩ := (closedSubtopos_inclusion_isFullyFaithful U).ordinary
  have : (mapHomotopyCategory (closedSubtopos X U).ι).Full := ff.full
  have : (mapHomotopyCategory (closedSubtopos X U).ι).Faithful := ff.faithful
  rw [← invertedArrows_eq_awayClass hX ho U hL] at he
  have : IsIso ((mapHomotopyCategory L).map (homMk e)) :=
    (isEquivalenceEdge_arr_iff L e).1 ((isIso_homMk_iff_nonempty_invStruct _).2 he)
  exact ⟨asIso ((mapHomotopyCategory L).map (homMk e)) ≪≫
    asIso (adj.counit.app (HomotopyCategory.mk c))⟩

/-- **The reflector onto the closed subtopos is left exact** (HTT Propositions 7.3.2.3 and
6.2.1.1). -/
theorem exists_isLeftExact_reflection (U : X _⦋0⦌) :
    ∃ L : X ⟶ (closedSubtopos X U : SSet.{u + 1}),
      IsQuasicategoryLeftAdjoint L (closedSubtopos X U).ι ∧ IsLeftExact L := by
  let : X.Quasicategory := hX.quasicategory
  have : (closedSubtopos X U : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨o, ho⟩ := hasInitialObject_of_admitsSmallColimits hX.admitsSmallColimits
  obtain ⟨L, hL⟩ := isReflectiveSubcategory_isTrivialOn hX U
  refine ⟨L, hL, (isLeftExact_iff_isPullbackStable_invertedArrows L
    (fun K _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
      hX.admitsFiniteColimits_op K p)
    (isLocalizationFunctor_of_leftAdjoint_fullSubcategory _ hL)).2 ?_⟩
  rw [invertedArrows_eq_awayClass hX ho U hL]
  exact isPullbackStableArrowClass_awayClass hX ho U

/-- For every object `U` of an ∞-topos `X`, the inclusion `X/U ⊆ X` of the closed subtopos is the
direct image of a geometric morphism. -/
theorem isGeometricMorphism_closedSubtopos_ι (U : X _⦋0⦌) :
    IsGeometricMorphism (closedSubtopos X U).ι :=
  exists_isLeftExact_reflection hX U

/-- The inclusion of the closed subtopos away from a subterminal object is a closed immersion (HTT
Definition 7.3.2.6), without further hypotheses. -/
theorem isClosedImmersion_closedSubtopos_ι_of_isInfinityTopos {U : X _⦋0⦌}
    (hU : IsTruncatedObject (-1) U) : IsClosedImmersion (closedSubtopos X U).ι :=
  isClosedImmersion_closedSubtopos_ι hU (isGeometricMorphism_closedSubtopos_ι hX U)

end Reflection

section GeometricMorphisms

variable {X Y : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
  (hY : IsInfinityTopos.{u, u + 1} Y) (U : Y _⦋0⦌)

/-- The functor `Fun_*(X, Y/U) ⟶ Fun_*(X, Y)` given by composition with the inclusion `Y/U ⊆ Y`. -/
@[expose] def geometricPostcomp :
    (geometricMorphisms X (closedSubtopos Y U) : SSet.{u + 1}) ⟶
      (geometricMorphisms X Y : SSet.{u + 1}) :=
  let : X.Quasicategory := hX.quasicategory
  let : Y.Quasicategory := hY.quasicategory
  closedSubtoposGeometricPostcomp U (isGeometricMorphism_closedSubtopos_ι hY U)

/-- **HTT Lemma 7.3.2.11.** Let `X` and `Y` be ∞-topoi and `U` an object of `Y`. Composition with
`Y/U ⊆ Y` is an isomorphism from `Fun_*(X, Y/U)` to the full subcategory of `Fun_*(X, Y)` on the
geometric morphisms `π_*` such that `π^* U` is initial. -/
theorem exists_iso_geometricMorphisms_closedSubtopos :
    let : X.Quasicategory := hX.quasicategory
    let : Y.Quasicategory := hY.quasicategory
    ∃ e : (geometricMorphisms X (closedSubtopos Y U) : SSet.{u + 1}) ≅
        (closedSubtoposGeometricSubcomplex X Y U : SSet.{u + 1}),
      e.hom ≫ (closedSubtoposGeometricSubcomplex X Y U).ι = geometricPostcomp hX hY U := by
  let : X.Quasicategory := hX.quasicategory
  let : Y.Quasicategory := hY.quasicategory
  let : FunctorToTypes.Small.{u} (⊥_ SSet.{u + 1}) := small_initial
  exact ⟨closedSubtoposGeometricPostcompIso U (hX.hasSmallUniversalColimits_anyUniverse _)
    (fun K _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
      hY.admitsFiniteColimits_op K p)
    (isGeometricMorphism_closedSubtopos_ι hY U), closedSubtoposGeometricPostcompIso_hom_comp_ι ..⟩

end GeometricMorphisms

/-! ### The closed subtopos is an ∞-topos -/

section Topos

variable {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)

/-- An edge of the cone on `K` from a vertex of `K` to the cone point. -/
private theorem exists_edge_coneVertex (K : SSet.{v}) (k : K _⦋0⦌) :
    Nonempty (Edge (X := simplicialRightCone K) ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k)
      (simplicialRightConeVertex K)) := by
  let m := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
    ((SSet.const k : (Δ[0] : SSet.{v}) ⟶ K) ×ₘ 𝟙 (Δ[0] : SSet.{v}))
  let f : (Δ[1] : SSet.{v}) ⟶ simplicialRightCone K :=
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{v} 0 0).inv ≫ m
  have h₁ : stdSimplex.δ (1 : Fin 2) ≫ f = SSet.const k ≫ simplicialRightConeDiagram.app K := by
    dsimp only [f]
    rw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl, Category.assoc,
      Iso.hom_inv_id_assoc]
    exact LeanFormalizations.Quasicategories.simplicialJoinInl_naturality _ _
  have h₀ : stdSimplex.δ (0 : Fin 2) ≫ f = simplicialJoinInr K Δ[0] := by
    dsimp only [f]
    rw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr, Category.assoc,
      Iso.hom_inv_id_assoc]
    exact (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality _ _).trans
      (Category.id_comp _)
  refine ⟨Edge.mk (SSet.yonedaEquiv f) ?_ ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, SSet.const_comp, SSet.yonedaEquiv_const]
    rfl
  · rw [← stdSimplex.yonedaEquiv_δ_comp, h₀]
    rfl

include hX in
/-- A colimit of objects trivial on `U` over a small weakly contractible simplicial set, in
particular a small filtered colimit, is trivial on `U`. -/
theorem isTrivialOn_of_isColimitDiagram {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (hK : IsWeaklyContractible K) {q : simplicialRightCone K ⟶ X} (hq : IsColimitDiagram q)
    {U : X _⦋0⦌} (h : ∀ k : K _⦋0⦌, isTrivialOn X U (HomotopyCategory.mk
      ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) :
    isTrivialOn X U (HomotopyCategory.mk (q.app (op ⦋0⦌) (simplicialRightConeVertex K))) := by
  let : X.Quasicategory := hX.quasicategory
  have : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨P⟩ := exists_productFunctor hX U
  have hfin (k : K _⦋0⦌) := (isTrivialOn_iff_isFinal P _).1 (h k)
  have hiso := (isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible_of_inl hK (q ≫ P.r)
    fun e ↦ isIso_homMk_of_isFinal
      (SSet.δ_naturality_apply (simplicialRightConeDiagram.app K ≫ q ≫ P.r) 1 e ▸ hfin (K.δ 1 e))
      (SSet.δ_naturality_apply (simplicialRightConeDiagram.app K ≫ q ≫ P.r) 0 e ▸ hfin (K.δ 0 e))
      _).1 (P.colim q hq)
  obtain ⟨k⟩ := hK.nonempty
  obtain ⟨e⟩ := exists_edge_coneVertex K k
  have he : IsIso (homMk (e.map (q ≫ P.r))) := by
    have h' := hiso e.edge
    rw [isIso_homMk_iff_nonempty_invStruct] at h' ⊢
    exact ⟨h'.some.ofEq rfl⟩
  rw [isTrivialOn_iff_isFinal P, ← SimplicialMap.isHFinal_iff_isFinal]
  exact (SimplicialMap.isHFinal_iff_of_homotopyCategoryIso (asIso (homMk (e.map (q ≫ P.r))))).1
    ((SimplicialMap.isHFinal_iff_isFinal _).2 (hfin k))

include hX in
/-- **The closed subtopos `X/U` of an ∞-topos `X` is an ∞-topos**, for every object `U`. -/
theorem isInfinityTopos_closedSubtopos (U : X _⦋0⦌) :
    IsInfinityTopos.{u, u + 1} (closedSubtopos X U : SSet.{u + 1}) := by
  let : X.Quasicategory := hX.quasicategory
  have : (closedSubtopos X U : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨L', hL', hlex⟩ := exists_isLeftExact_reflection hX U
  obtain ⟨C, _, L, R, adj, hR, hL, κ, hκ⟩ := id hX
  refine isInfinityTopos_of_presheafEquivalence (categoricalEquivalences.id_mem _)
    (isQuasicategoryLeftAdjoint_comp _ _ _ _ adj hL')
    (SimplicialMap.IsFullyFaithful.comp (closedSubtopos_inclusion_isFullyFaithful U) hR)
    (hL.comp hlex) hκ.isRegular fun {K} _ hK c hc ↦ ?_
  have hc' : IsColimitDiagram (c ≫ (closedSubtopos X U).ι) := by
    have h := isColimitDiagram_comp_section (W := isTrivialOn X U) (s := 𝟙 _) (R' := 𝟙 _) ?_
      (Category.id_comp _) (fun d ↦ ?_) c hc
    · rwa [Category.id_comp] at h
    · exact trivialKanFibrations.id_mem _
    · obtain ⟨q, hq, hqc⟩ := hX.admitsSmallColimits (d ≫ (closedSubtopos X U).ι)
      refine ⟨q, hq, hqc, isTrivialOn_of_isColimitDiagram hX hK.isWeaklyContractible hqc fun k ↦ ?_⟩
      rw [hq]
      exact (mem_fullSubcategory_obj_zero (isTrivialOn X U) _).1 (d.app (op ⦋0⦌) k).2
  exact (congrArg IsColimitDiagram (Category.assoc _ _ _)).mp
    (adj.isColimitDiagram_comp_right hR (hκ.exists_colimit hK) (hκ.preserves_colimit hK) _ hc')

end Topos


end

end HigherToposTheory.ClosedSubtoposLocalization
