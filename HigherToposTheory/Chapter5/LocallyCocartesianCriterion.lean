module

public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.LocallyCartesianCriterion
import HigherToposTheory.Chapter2.JoinedAnodyneExtensions
import HigherToposTheory.Chapter2.LeftMappingSpaces
import HigherToposTheory.Chapter2.RightMappingComparison
import HigherToposTheory.Chapter2.UndercategoryFibers
import LeanFormalizations.Quasicategories.CartesianEdgeAmbientChange
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import LeanFormalizations.Quasicategories.OppositeCoconeFibers
import LeanFormalizations.Quasicategories.SimplicialJoinMonoidal
import LeanFormalizations.Quasicategories.SimplicialJoinOpposite
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty

/-!
# Locally coCartesian edges in locally Cartesian and Cartesian fibrations

HTT Lemma 5.2.2.3 and Corollary 5.2.2.4 (April 9, 2017, printed pp. 340–341,
[PDF pp. 358–359](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=358)).

## Locally coCartesian edges

Dual to HTT Definition 2.4.1.11 (`IsLocallyCartesianEdge`), an edge `e : Δ¹ ⟶ X`
over `p : X ⟶ S` is locally `p`-coCartesian (`IsLocallyCocartesianEdge p e`) if its
canonical lift `locallyCartesianEdgeLift p e` into the base change `X ×_S Δ¹ ⟶ Δ¹`
along `p ∘ e` is coCartesian. This holds if and only if the opposite edge `opEdgeMap e`
is locally `pᵒᵖ`-Cartesian (`isLocallyCocartesianEdge_iff_op`), and is invariant under
base change (`isLocallyCocartesianEdge_iff_of_isPullback`).

## Lemma 5.2.2.3 and Corollary 5.2.2.4

Let `p : X ⟶ S` be a locally Cartesian fibration and `e : s ⟶ s'` an edge of `S`
such that for every 2-simplex `σ : Δ² ⟶ X` with `p(d₂σ) = e`, if `d₂σ` and `d₀σ` are
locally `p`-Cartesian then `d₁σ` is locally `p`-Cartesian. Then every locally
`p`-coCartesian edge `eBar : x ⟶ y` over `e` is `p`-coCartesian
(`IsLocallyCartesianFibration.isCocartesianEdge_of_isLocallyCocartesianEdge`).

Following the source proof, we reduce by base change along simplices `Δⁿ ⟶ S` to the
case `S = Δ[0 + n + 2]` with `e = Δ^{0,1}`. Passing to `Xᵒᵖ ⟶ (Δ[0 + n + 2])ᵒᵖ ≅ Δ[0 + n + 2]`,
HTT Proposition 2.4.4.3 reduces the claim to checking that for each vertex `z` of `X`
over `k ≥ 1`, restriction along `eBar` induces a homotopy equivalence on mapping spaces
from `y` to `z` and from `x` to `z`. We model the two-sided restriction diagram via the
fixed-endpoint join cylinder fiber `Fun(A ⋆ B, X) ×_{Fun(A, X) × Fun(B, X)} {(u, v)}`,
whose left (resp. right) restrictions along right-anodyne (resp. left-anodyne) maps are
trivial Kan fibrations by HTT Lemma 2.1.2.3 and the inner pushout-product property, and
which compares by simplicial homotopy equivalences to both strict overcategory and
undercategory fibers via `rightMappingSpaceToCylinderFiber` and
`leftMappingSpaceToCylinderFiber`.

Corollary 5.2.2.4 (`IsCartesianFibration.isCocartesianEdge_iff_isLocallyCocartesianEdge`)
follows immediately, since locally Cartesian edges of a Cartesian fibration are Cartesian
and closed under composition.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse KanHomotopyCategory
  cylinderMappingFiber cylinderMappingFiberHomEquiv cylinderMappingFiberHomEquiv_naturality
  cylinderMappingFiber_kanComplex cylinderReverse cylinderReverse_hom_endpoint
  cylinderToPrefixPointJoin cylinderToPrefixPointJoin_endpoints cylinderToSuffixPointJoin
  cylinderToSuffixPointJoin_endpoints equivalence_simplicialHomotopy
  hasSimplicialHomotopyInverse_of_iso_square
  hasSimplicialHomotopyInverse_of_rlp_monomorphisms
  hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber
  hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber
  isPullback_oppositeVertexFiber joinExtensionsOpIso joinExtensionsOpIso_projection
  joinExtensionsProjection leftCylinderEndpoint leftJoinExtensions leftJoinExtensionsProjection
  leftJoinExtensionsRestrict leftJoinExtensionsRestrict_projection
  leftJoinExtensions_transport_projection leftMappingSpace leftMappingSpaceHomEquiv
  leftMappingSpaceToCylinderFiber leftMappingSpaceToCylinderFiber_computation
  leftMappingSpace_kanComplex opEdgeMap opEdgeMap_comp opEdgeMap_endpoint opEdgeMap_opEdgeMap_hom
  opFunctor_map_const_vertex opVertexMap quasicategory_op rightMappingSpaceToCylinderFiber
  rightMappingSpaceToCylinderFiber_computation simplicialJoinOpIso simplicialJoinOpIso_inl
  simplicialJoinOpIso_inr simplicialJoinOpIso_naturality stdSimplex_opIso_inv_naturality
  ι₀_braiding_eq_leftCylinderEndpoint ι₁_braiding_eq_leftCylinderEndpoint)

/-! ### Locally coCartesian edges -/

/-- Dual of HTT Definition 2.4.1.11 for an arbitrary map `p`. An edge `e : Δ¹ ⟶ X` is locally
`p`-coCartesian if its canonical lift `locallyCartesianEdgeLift p e` to `X ×_S Δ¹ ⟶ Δ¹` is
coCartesian. -/
def IsLocallyCocartesianEdge {X S : SSet.{u}} (p : X ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
  IsCocartesianEdge (pullback.snd p (e ≫ p)) (locallyCartesianEdgeLift p e)

/-- Dual of HTT Definition 2.4.1.11 for an inner fibration `p : X ⟶ S`. -/
abbrev IsLocallyPCocartesianEdge {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p]
    (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
  IsLocallyCocartesianEdge p e

/-- CoCartesian edges are stable under base change. -/
theorem isCocartesianEdge_of_isPullback {X' X S' S : SSet.{u}} {a : X' ⟶ X} {p' : X' ⟶ S'}
    {p : X ⟶ S} {g : S' ⟶ S} (pb : IsPullback a p' p g) (e : (Δ[1] : SSet.{u}) ⟶ X')
    (he : IsCocartesianEdge p (e ≫ a)) : IsCocartesianEdge p' e := by
  have : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  change IsCartesianEdge (opFunctor.map p') (opEdgeMap e)
  refine isCartesianEdge_of_isPullback (pb.map opFunctor) (opEdgeMap e) ?_
  rw [← opEdgeMap_comp]
  exact he

/-- A coCartesian edge is locally coCartesian. -/
theorem IsCocartesianEdge.isLocallyCocartesianEdge {X S : SSet.{u}} {p : X ⟶ S}
    {e : (Δ[1] : SSet.{u}) ⟶ X} (he : IsCocartesianEdge p e) : IsLocallyCocartesianEdge p e :=
  isCocartesianEdge_of_isPullback (IsPullback.of_hasPullback p (e ≫ p)) _ (by
    rw [pullback.lift_fst]
    exact he)

/-- Transport of Cartesian edges across ambient isomorphisms of the base and total space. -/
private theorem isCartesianEdge_iff_of_iso {X X' S S' : SSet.{u}} (eX : X ≅ X') (eS : S ≅ S')
    {p : X ⟶ S} {p' : X' ⟶ S'} (hp : p ≫ eS.hom = eX.hom ≫ p')
    {f : (Δ[1] : SSet.{u}) ⟶ X} {f' : (Δ[1] : SSet.{u}) ⟶ X'} (hf : f ≫ eX.hom = f') :
    IsCartesianEdge p f ↔ IsCartesianEdge p' f' := by
  have pb₁ : IsPullback eX.hom p p' eS.hom := IsPullback.of_horiz_isIso ⟨hp.symm⟩
  have pb₂ : IsPullback eX.inv p' p eS.inv :=
    IsPullback.of_horiz_isIso ⟨by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← hp, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]⟩
  refine ⟨fun h ↦ isCartesianEdge_of_isPullback pb₂ f' ?_,
    fun h ↦ isCartesianEdge_of_isPullback pb₁ f ?_⟩
  · rw [← hf, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact h
  · rw [hf]
    exact h

/-- An edge `e` is locally `p`-coCartesian if and only if its opposite `opEdgeMap e` is locally
`pᵒᵖ`-Cartesian. -/
theorem isLocallyCocartesianEdge_iff_op {X S : SSet.{u}} (p : X ⟶ S)
    (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsLocallyCocartesianEdge p e ↔
      IsLocallyCartesianEdge (opFunctor.map p) (opEdgeMap e) := by
  have : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let pbOp : IsPullback (opFunctor.map (pullback.fst p (e ≫ p)))
      (opFunctor.map (pullback.snd p (e ≫ p)) ≫ (stdSimplex.opIso ⦋1⦌).hom)
      (opFunctor.map p) (opEdgeMap e ≫ opFunctor.map p) := by
    refine ((IsPullback.of_hasPullback p (e ≫ p)).map opFunctor).of_iso
      (Iso.refl _) (Iso.refl _) (stdSimplex.opIso ⦋1⦌) (Iso.refl _)
      (by simp) (by simp) (by simp) ?_
    rw [Iso.refl_hom, Category.comp_id, opEdgeMap, Category.assoc, ← Functor.map_comp,
      Iso.hom_inv_id_assoc]
  let θ : (pullback p (e ≫ p)).op ≅ pullback (opFunctor.map p) (opEdgeMap e ≫ opFunctor.map p) :=
    pbOp.isoPullback
  have hθp : opFunctor.map (pullback.snd p (e ≫ p)) ≫ (stdSimplex.opIso ⦋1⦌).hom =
      θ.hom ≫ pullback.snd (opFunctor.map p) (opEdgeMap e ≫ opFunctor.map p) :=
    (pbOp.isoPullback_hom_snd).symm
  have hθf : opEdgeMap (locallyCartesianEdgeLift p e) ≫ θ.hom =
      locallyCartesianEdgeLift (opFunctor.map p) (opEdgeMap e) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pbOp.isoPullback_hom_fst, ← opEdgeMap_comp, pullback.lift_fst,
        pullback.lift_fst]
    · rw [Category.assoc, pbOp.isoPullback_hom_snd, ← Category.assoc, ← opEdgeMap_comp,
        pullback.lift_snd, pullback.lift_snd, opEdgeMap, Category.assoc, opFunctor.map_id,
        Category.id_comp, Iso.inv_hom_id]
  exact isCartesianEdge_iff_of_iso θ (stdSimplex.opIso ⦋1⦌) hθp hθf

/-- Dual of HTT Remark 2.4.1.12: for a pullback square `q ≫ p = p' ≫ g`, an edge `e` of `X'`
is locally `p'`-coCartesian if and only if `q(e)` is locally `p`-coCartesian. -/
theorem isLocallyCocartesianEdge_iff_of_isPullback {X' X S' S : SSet.{u}} {q : X' ⟶ X}
    {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S} (h : IsPullback q p' p g)
    (e : (Δ[1] : SSet.{u}) ⟶ X') :
    IsLocallyCocartesianEdge p' e ↔ IsLocallyCocartesianEdge p (e ≫ q) := by
  have : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  rw [isLocallyCocartesianEdge_iff_op, isLocallyCocartesianEdge_iff_op,
    isLocallyCartesianEdge_iff_of_isPullback (h.map opFunctor), ← opEdgeMap_comp]

/-- An edge `e` is locally `p`-Cartesian if and only if `opEdgeMap e` is locally
`pᵒᵖ`-coCartesian. -/
theorem isLocallyCartesianEdge_iff_isLocallyCocartesianEdge_op {X S : SSet.{u}} (p : X ⟶ S)
    (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsLocallyCartesianEdge p e ↔
      IsLocallyCocartesianEdge (opFunctor.map p) (opEdgeMap e) := by
  rw [isLocallyCocartesianEdge_iff_op]
  have pb : IsPullback (SSet.opFunctorCompOpFunctorIso.hom.app X)
      (opFunctor.map (opFunctor.map p)) p (SSet.opFunctorCompOpFunctorIso.hom.app S) :=
    IsPullback.of_horiz_isIso ⟨(SSet.opFunctorCompOpFunctorIso.hom.naturality p).symm⟩
  rw [isLocallyCartesianEdge_iff_of_isPullback pb, opEdgeMap_opEdgeMap_hom]

/-! ### Reduction of coCartesian edges to standard simplices -/

/-- The initial edge `Δ^{0,1}` of `Δ[0 + n + 2]`, which is the prescribed edge of the first
outer horn `Λ[0 + n + 2, 0]`. -/
private abbrev stdSimplexFirstEdge (n : ℕ) : (Δ[1] : SSet.{u}) ⟶ Δ[0 + n + 2] :=
  LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ (horn (0 + n + 2) 0).ι

private theorem stdSimplexFirstEdge_eq (n : ℕ) :
    stdSimplexFirstEdge.{u} n =
      stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin (0 + n + 3)) 1 (Fin.zero_le _)) :=
  LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι n

/-- Dual of `isCartesianEdge_of_forall_stdSimplex`: an edge `e` is `p`-coCartesian if its lift
to every base change along a simplex `c : Δ[0 + n + 2] ⟶ S` with initial edge `p ∘ e` is
coCartesian. -/
private theorem isCocartesianEdge_of_forall_stdSimplex {X S : SSet.{u}} (p : X ⟶ S)
    (e : (Δ[1] : SSet.{u}) ⟶ X)
    (h : ∀ (n : ℕ) (c : Δ[0 + n + 2] ⟶ S) (hc : stdSimplexFirstEdge n ≫ c = e ≫ p),
      IsCocartesianEdge (pullback.snd p c) (pullback.lift e (stdSimplexFirstEdge n) hc.symm)) :
    IsCocartesianEdge p e := by
  rw [isCocartesianEdge_iff_hasLift_firstOuterHorn]
  intro n d c sq hd
  have hc : stdSimplexFirstEdge n ≫ c = e ≫ p := by
    rw [Category.assoc, ← sq.w, ← Category.assoc, hd]
  let d' : (Λ[0 + n + 2, 0] : SSet.{u}) ⟶ pullback p c :=
    pullback.lift d (horn (0 + n + 2) 0).ι sq.w
  have sq' : CommSq d' (horn (0 + n + 2) 0).ι (pullback.snd p c) (𝟙 _) :=
    ⟨by rw [pullback.lift_snd, Category.comp_id]⟩
  have hd' : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ d' =
      pullback.lift e (stdSimplexFirstEdge n) hc.symm := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hd, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
  obtain ⟨l⟩ := ((isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).1 (h n c hc) n sq' hd').exists_lift
  exact ⟨⟨⟨l.l ≫ pullback.fst p c, by rw [← Category.assoc, l.fac_left, pullback.lift_fst],
    by rw [Category.assoc, pullback.condition, ← Category.assoc, l.fac_right, Category.id_comp]⟩⟩⟩

/-! ### Homotopy-category helper lemmas -/

section HomotopyHelpers

private theorem kanComplex_of_iso {A B : SSet.{u}} [B.KanComplex] (i : A ⟶ B) [IsIso i] :
    A.KanComplex := by
  have : HomotopicalAlgebra.Fibration i :=
    (SSet.modelCategoryQuillen.fibration_iff _).2
      ((HomotopicalAlgebra.fibrations SSet.{u}).of_isIso _)
  exact HomotopicalAlgebra.isFibrant_of_fibration i

private theorem kanComplex_of_trivialKanFibrations {A B : SSet.{u}} [B.KanComplex] {f : A ⟶ B}
    (hf : trivialKanFibrations f) : A.KanComplex := by
  have : HomotopicalAlgebra.Fibration f := fibration_of_trivialKanFibrations hf
  exact HomotopicalAlgebra.isFibrant_of_fibration f

private theorem hasSimplicialHomotopyInverse_of_trivialKanFibrations {A B : SSet.{u}} {f : A ⟶ B}
    (hf : trivialKanFibrations f) : HasSimplicialHomotopyInverse f := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hf
  exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms f hf

private theorem isIso_classOf_of_hasSimplicialHomotopyInverse {A B : SSet.{u}}
    [A.KanComplex] [B.KanComplex] {f : A ⟶ B} (hf : HasSimplicialHomotopyInverse f) :
    IsIso (KanHomotopyCategory.classOf (X := ⟨A, inferInstance⟩) (Y := ⟨B, inferInstance⟩) f) :=
  (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
    (X := ⟨A, inferInstance⟩) (Y := ⟨B, inferInstance⟩) f).2 hf

private theorem hasSimplicialHomotopyInverse_of_comp_left {A B C : SSet.{u}}
    [A.KanComplex] [B.KanComplex] [C.KanComplex] {f : A ⟶ B} {g : B ⟶ C}
    (hf : HasSimplicialHomotopyInverse f) (hfg : HasSimplicialHomotopyInverse (f ≫ g)) :
    HasSimplicialHomotopyInverse g := by
  let A' : KanHomotopyCategory.{u} := ⟨A, inferInstance⟩
  let B' : KanHomotopyCategory.{u} := ⟨B, inferInstance⟩
  let C' : KanHomotopyCategory.{u} := ⟨C, inferInstance⟩
  have : IsIso (KanHomotopyCategory.classOf (X := A') (Y := B') f) :=
    isIso_classOf_of_hasSimplicialHomotopyInverse hf
  have : IsIso (KanHomotopyCategory.classOf (X := A') (Y := B') f ≫
      KanHomotopyCategory.classOf (X := B') (Y := C') g) := by
    rw [← KanHomotopyCategory.classOf_comp]
    exact isIso_classOf_of_hasSimplicialHomotopyInverse hfg
  exact (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
      (X := B') (Y := C') g).1
    (IsIso.of_isIso_comp_left (KanHomotopyCategory.classOf (X := A') (Y := B') f)
      (KanHomotopyCategory.classOf (X := B') (Y := C') g))

private theorem hasSimplicialHomotopyInverse_of_comp_right {A B C : SSet.{u}}
    [A.KanComplex] [B.KanComplex] [C.KanComplex] {f : A ⟶ B} {g : B ⟶ C}
    (hg : HasSimplicialHomotopyInverse g) (hfg : HasSimplicialHomotopyInverse (f ≫ g)) :
    HasSimplicialHomotopyInverse f := by
  let A' : KanHomotopyCategory.{u} := ⟨A, inferInstance⟩
  let B' : KanHomotopyCategory.{u} := ⟨B, inferInstance⟩
  let C' : KanHomotopyCategory.{u} := ⟨C, inferInstance⟩
  have : IsIso (KanHomotopyCategory.classOf (X := B') (Y := C') g) :=
    isIso_classOf_of_hasSimplicialHomotopyInverse hg
  have : IsIso (KanHomotopyCategory.classOf (X := A') (Y := B') f ≫
      KanHomotopyCategory.classOf (X := B') (Y := C') g) := by
    rw [← KanHomotopyCategory.classOf_comp]
    exact isIso_classOf_of_hasSimplicialHomotopyInverse hfg
  exact (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
      (X := A') (Y := B') f).1
    (IsIso.of_isIso_comp_right (KanHomotopyCategory.classOf (X := A') (Y := B') f)
      (KanHomotopyCategory.classOf (X := B') (Y := C') g))

private theorem hasSimplicialHomotopyInverse_comp {A B C : SSet.{u}}
    [A.KanComplex] [B.KanComplex] [C.KanComplex] {f : A ⟶ B} {g : B ⟶ C}
    (hf : HasSimplicialHomotopyInverse f) (hg : HasSimplicialHomotopyInverse g) :
    HasSimplicialHomotopyInverse (f ≫ g) := by
  let A' : KanHomotopyCategory.{u} := ⟨A, inferInstance⟩
  let B' : KanHomotopyCategory.{u} := ⟨B, inferInstance⟩
  let C' : KanHomotopyCategory.{u} := ⟨C, inferInstance⟩
  have : IsIso (KanHomotopyCategory.classOf (X := A') (Y := B') f) :=
    isIso_classOf_of_hasSimplicialHomotopyInverse hf
  have : IsIso (KanHomotopyCategory.classOf (X := B') (Y := C') g) :=
    isIso_classOf_of_hasSimplicialHomotopyInverse hg
  rw [← KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := A') (Y := C'),
    KanHomotopyCategory.classOf_comp (Y := B')]
  infer_instance

private theorem hasSimplicialHomotopyInverse_iff_of_square {A B C D : SSet.{u}}
    [A.KanComplex] [B.KanComplex] [C.KanComplex] [D.KanComplex]
    {f : A ⟶ B} {g : C ⟶ D} {a : A ⟶ C} {b : B ⟶ D}
    (ha : HasSimplicialHomotopyInverse a) (hb : HasSimplicialHomotopyInverse b)
    (w : f ≫ b = a ≫ g) :
    HasSimplicialHomotopyInverse f ↔ HasSimplicialHomotopyInverse g :=
  ⟨fun hf ↦ hasSimplicialHomotopyInverse_of_comp_left ha
      (w ▸ hasSimplicialHomotopyInverse_comp hf hb),
    fun hg ↦ hasSimplicialHomotopyInverse_of_comp_right hb
      (w.symm ▸ hasSimplicialHomotopyInverse_comp ha hg)⟩

private def homotopyUnderOpposite {A B : SSet.{u}} {f g : A ⟶ B} (H : SSet.Homotopy f g) :
    SSet.Homotopy (opFunctor.map g) (opFunctor.map f) where
  h := (β_ A.op (Δ[1] : SSet.{u})).hom ≫ (cylinderReverse A).hom ≫
    opFunctor.map ((β_ A (Δ[1] : SSet.{u})).inv ≫ H.h)
  h₀ := by
    rw [← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint,
      ← Category.assoc, cylinderReverse_hom_endpoint, ← opFunctor.map_comp]
    change opFunctor.map (leftCylinderEndpoint 1 A ≫ _) = _
    rw [← ι₁_braiding_eq_leftCylinderEndpoint, Category.assoc SSet.ι₁, Iso.hom_inv_id_assoc,
      SSet.Homotopy.h₁]
    rfl
  h₁ := by
    rw [← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint,
      ← Category.assoc, cylinderReverse_hom_endpoint, ← opFunctor.map_comp]
    change opFunctor.map (leftCylinderEndpoint 0 A ≫ _) = _
    rw [← ι₀_braiding_eq_leftCylinderEndpoint, Category.assoc SSet.ι₀, Iso.hom_inv_id_assoc,
      SSet.Homotopy.h₀]
    rfl
  rel := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, _⟩
    exact x.property.elim

private theorem hasSimplicialHomotopyInverse_op_map {A B : SSet.{u}}
    [A.op.KanComplex] [B.op.KanComplex] {f : A ⟶ B}
    (hf : HasSimplicialHomotopyInverse f) :
    HasSimplicialHomotopyInverse (opFunctor.map f) := by
  obtain ⟨g, ⟨hg₀⟩, ⟨hg₁⟩⟩ := hf
  refine ⟨opFunctor.map g, ?_, ?_⟩
  · rw [← opFunctor.map_comp, ← opFunctor.map_id]
    exact (equivalence_simplicialHomotopy _ _).symm ⟨homotopyUnderOpposite hg₀⟩
  · rw [← opFunctor.map_comp, ← opFunctor.map_id]
    exact (equivalence_simplicialHomotopy _ _).symm ⟨homotopyUnderOpposite hg₁⟩

private theorem hasSimplicialHomotopyInverse_iff_op_map {A B : SSet.{u}}
    [A.KanComplex] [B.KanComplex] [A.op.KanComplex] [B.op.KanComplex] {f : A ⟶ B} :
    HasSimplicialHomotopyInverse f ↔ HasSimplicialHomotopyInverse (opFunctor.map f) := by
  refine ⟨hasSimplicialHomotopyInverse_op_map, fun hf ↦ ?_⟩
  let eA : A.op.op ≅ A := SSet.opFunctorCompOpFunctorIso.app A
  let eB : B.op.op ≅ B := SSet.opFunctorCompOpFunctorIso.app B
  have : A.op.op.KanComplex := kanComplex_of_iso eA.hom
  have : B.op.op.KanComplex := kanComplex_of_iso eB.hom
  exact hasSimplicialHomotopyInverse_of_iso_square (opFunctor.map (opFunctor.map f)) f
    eA.hom eB.hom (SSet.opFunctorCompOpFunctorIso.hom.naturality f)
    (hasSimplicialHomotopyInverse_op_map hf)

end HomotopyHelpers

/-! ### Two-sided join cylinder fibers -/

section JoinCylinderFiber

/-- Restriction from `Fun(A ⋆ B, Y)` to `Fun(A, Y) × Fun(B, Y)`. -/
private def joinCylinderEndpoints (A B Y : SSet.{u}) :
    (ihom (simplicialJoin A B)).obj Y ⟶ (ihom A).obj Y ⊗ (ihom B).obj Y :=
  CartesianMonoidalCategory.lift
    ((MonoidalClosed.pre (simplicialJoinInl A B)).app Y)
    ((MonoidalClosed.pre (simplicialJoinInr A B)).app Y)

/-- A map `u : A ⟶ Y` viewed as a vertex of `Fun(A, Y)`. -/
private def constDiagramVertex {A Y : SSet.{u}} (u : A ⟶ Y) :
    (Δ[0] : SSet.{u}) ⟶ (ihom A).obj Y :=
  MonoidalClosed.curry (CartesianMonoidalCategory.fst A Δ[0] ≫ u)

/-- The strict fiber of `Fun(A ⋆ B, Y) ⟶ Fun(A, Y) × Fun(B, Y)` over `(u, v)`.
Probes `T ⟶ joinCylinderFiber u v` are maps `(A ⋆ B) ⊗ T ⟶ Y` restricting to
`pr₁ ≫ u` on `A ⊗ T` and `pr₁ ≫ v` on `B ⊗ T`. -/
private abbrev joinCylinderFiber {A B Y : SSet.{u}} (u : A ⟶ Y) (v : B ⟶ Y) : SSet.{u} :=
  pullback (joinCylinderEndpoints A B Y)
    (CartesianMonoidalCategory.lift (constDiagramVertex u) (constDiagramVertex v))

private theorem uncurry_pre_app {X X' T Y : SSet.{u}} (j : X ⟶ X')
    (g : T ⟶ (ihom X').obj Y) :
    MonoidalClosed.uncurry (g ≫ (MonoidalClosed.pre j).app Y) =
      (j ▷ T) ≫ MonoidalClosed.uncurry g := by
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
    ← Category.assoc, whisker_exchange, Category.assoc, MonoidalClosed.uncurry_eq]

private theorem uncurry_toPoint_constDiagramVertex {A T Y : SSet.{u}} (u : A ⟶ Y) :
    MonoidalClosed.uncurry (stdSimplex.isTerminalObj₀.from T ≫ constDiagramVertex u) =
      CartesianMonoidalCategory.fst A T ≫ u := by
  rw [MonoidalClosed.uncurry_natural_left, constDiagramVertex, MonoidalClosed.uncurry_curry,
    ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst]

private theorem curry_joinCylinderEndpoints_iff {A B T Y : SSet.{u}}
    (u : A ⟶ Y) (v : B ⟶ Y) (f : simplicialJoin A B ⊗ T ⟶ Y) :
    MonoidalClosed.curry f ≫ joinCylinderEndpoints A B Y =
        stdSimplex.isTerminalObj₀.from T ≫
          CartesianMonoidalCategory.lift (constDiagramVertex u) (constDiagramVertex v) ↔
      (simplicialJoinInl A B ▷ T) ≫ f = CartesianMonoidalCategory.fst A T ≫ u ∧
      (simplicialJoinInr A B ▷ T) ≫ f = CartesianMonoidalCategory.fst B T ≫ v := by
  have h₁ : MonoidalClosed.curry f ≫ (MonoidalClosed.pre (simplicialJoinInl A B)).app Y =
      stdSimplex.isTerminalObj₀.from T ≫ constDiagramVertex u ↔
      (simplicialJoinInl A B ▷ T) ≫ f = CartesianMonoidalCategory.fst A T ≫ u := by
    constructor
    · intro h
      have := congrArg MonoidalClosed.uncurry h
      rwa [uncurry_pre_app, MonoidalClosed.uncurry_curry,
        uncurry_toPoint_constDiagramVertex] at this
    · intro h
      apply MonoidalClosed.uncurry_injective
      rw [uncurry_pre_app, MonoidalClosed.uncurry_curry, uncurry_toPoint_constDiagramVertex]
      exact h
  have h₂ : MonoidalClosed.curry f ≫ (MonoidalClosed.pre (simplicialJoinInr A B)).app Y =
      stdSimplex.isTerminalObj₀.from T ≫ constDiagramVertex v ↔
      (simplicialJoinInr A B ▷ T) ≫ f = CartesianMonoidalCategory.fst B T ≫ v := by
    constructor
    · intro h
      have := congrArg MonoidalClosed.uncurry h
      rwa [uncurry_pre_app, MonoidalClosed.uncurry_curry,
        uncurry_toPoint_constDiagramVertex] at this
    · intro h
      apply MonoidalClosed.uncurry_injective
      rw [uncurry_pre_app, MonoidalClosed.uncurry_curry, uncurry_toPoint_constDiagramVertex]
      exact h
  rw [← h₁, ← h₂]
  constructor
  · intro h
    constructor
    · have := congrArg (· ≫ CartesianMonoidalCategory.fst _ _) h
      simpa only [Category.assoc, joinCylinderEndpoints, CartesianMonoidalCategory.lift_fst] using this
    · have := congrArg (· ≫ CartesianMonoidalCategory.snd _ _) h
      simpa only [Category.assoc, joinCylinderEndpoints, CartesianMonoidalCategory.lift_snd] using this
  · rintro ⟨ha, hb⟩
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [Category.assoc, joinCylinderEndpoints, CartesianMonoidalCategory.lift_fst] using ha
    · simpa only [Category.assoc, joinCylinderEndpoints, CartesianMonoidalCategory.lift_snd] using hb

/-- Probes into `joinCylinderFiber u v` are maps `(A ⋆ B) ⊗ T ⟶ Y` with constant restrictions
`pr₁ ≫ u` on `A ⊗ T` and `pr₁ ≫ v` on `B ⊗ T`. -/
private def joinCylinderFiberHomEquiv {A B Y : SSet.{u}} (u : A ⟶ Y) (v : B ⟶ Y) (T : SSet.{u}) :
    (T ⟶ joinCylinderFiber u v) ≃
      { f : simplicialJoin A B ⊗ T ⟶ Y //
        (simplicialJoinInl A B ▷ T) ≫ f = CartesianMonoidalCategory.fst A T ≫ u ∧
        (simplicialJoinInr A B ▷ T) ≫ f = CartesianMonoidalCategory.fst B T ≫ v } where
  toFun g :=
    ⟨MonoidalClosed.uncurry (g ≫ pullback.fst _ _),
      (curry_joinCylinderEndpoints_iff u v _).1 (by
        rw [MonoidalClosed.curry_uncurry, Category.assoc, pullback.condition, ← Category.assoc,
          stdSimplex.isTerminalObj₀.hom_ext (g ≫ pullback.snd _ _)
            (stdSimplex.isTerminalObj₀.from T)])⟩
  invFun f :=
    pullback.lift (MonoidalClosed.curry f.val) (stdSimplex.isTerminalObj₀.from T)
      ((curry_joinCylinderEndpoints_iff u v f.val).2 f.property)
  left_inv g := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, MonoidalClosed.curry_uncurry]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  right_inv f := by
    apply Subtype.ext
    dsimp only
    rw [pullback.lift_fst, MonoidalClosed.uncurry_curry]

private theorem joinCylinderFiberHomEquiv_naturality {A B Y T U : SSet.{u}}
    (u : A ⟶ Y) (v : B ⟶ Y) (k : U ⟶ T) (g : T ⟶ joinCylinderFiber u v) :
    (joinCylinderFiberHomEquiv u v U (k ≫ g)).val =
      (simplicialJoin A B ◁ k) ≫ (joinCylinderFiberHomEquiv u v T g).val := by
  change MonoidalClosed.uncurry ((k ≫ g) ≫ pullback.fst _ _) = _
  rw [Category.assoc, MonoidalClosed.uncurry_natural_left]
  rfl

private theorem joinCylinderFiber_hom_ext {A B Y T : SSet.{u}} {u : A ⟶ Y} {v : B ⟶ Y}
    {f g : T ⟶ joinCylinderFiber u v}
    (h : (joinCylinderFiberHomEquiv u v T f).val = (joinCylinderFiberHomEquiv u v T g).val) :
    f = g :=
  (joinCylinderFiberHomEquiv u v T).injective (Subtype.ext h)

/-- Restrict the left diagram of a join cylinder fiber along `k : A₀ ⟶ A`. -/
private def joinCylinderFiberRestrictLeft {A₀ A B Y : SSet.{u}} (k : A₀ ⟶ A)
    (u : A ⟶ Y) (v : B ⟶ Y) :
    joinCylinderFiber u v ⟶ joinCylinderFiber (k ≫ u) v :=
  (joinCylinderFiberHomEquiv (k ≫ u) v _).symm
    (let f := joinCylinderFiberHomEquiv u v _ (𝟙 _)
     ⟨(simplicialJoinBifunctor.map (k ×ₘ 𝟙 B) ▷ _) ≫ f.val,
       by
         rw [← Category.assoc, ← comp_whiskerRight, simplicialJoinInl_naturality,
           comp_whiskerRight, Category.assoc, f.property.1,
           ← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, Category.assoc],
       by
         rw [← Category.assoc, ← comp_whiskerRight, simplicialJoinInr_naturality,
           Category.id_comp, f.property.2]⟩)

/-- Restrict the right diagram of a join cylinder fiber along `l : B₀ ⟶ B`. -/
private def joinCylinderFiberRestrictRight {A B₀ B Y : SSet.{u}} (u : A ⟶ Y)
    (l : B₀ ⟶ B) (v : B ⟶ Y) :
    joinCylinderFiber u v ⟶ joinCylinderFiber u (l ≫ v) :=
  (joinCylinderFiberHomEquiv u (l ≫ v) _).symm
    (let f := joinCylinderFiberHomEquiv u v _ (𝟙 _)
     ⟨(simplicialJoinBifunctor.map (𝟙 A ×ₘ l) ▷ _) ≫ f.val,
       by
         rw [← Category.assoc, ← comp_whiskerRight, simplicialJoinInl_naturality,
           Category.id_comp, f.property.1],
       by
         rw [← Category.assoc, ← comp_whiskerRight, simplicialJoinInr_naturality,
           comp_whiskerRight, Category.assoc, f.property.2,
           ← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]⟩)

private theorem joinCylinderFiberHomEquiv_restrictLeft {A₀ A B Y T : SSet.{u}} (k : A₀ ⟶ A)
    (u : A ⟶ Y) (v : B ⟶ Y) (g : T ⟶ joinCylinderFiber u v) :
    (joinCylinderFiberHomEquiv (k ≫ u) v T (g ≫ joinCylinderFiberRestrictLeft k u v)).val =
      (simplicialJoinBifunctor.map (k ×ₘ 𝟙 B) ▷ T) ≫ (joinCylinderFiberHomEquiv u v T g).val := by
  rw [joinCylinderFiberHomEquiv_naturality, joinCylinderFiberRestrictLeft, Equiv.apply_symm_apply]
  dsimp only
  rw [← Category.assoc, whisker_exchange, Category.assoc,
    ← joinCylinderFiberHomEquiv_naturality, Category.comp_id]

private theorem joinCylinderFiberHomEquiv_restrictRight {A B₀ B Y T : SSet.{u}} (u : A ⟶ Y)
    (l : B₀ ⟶ B) (v : B ⟶ Y) (g : T ⟶ joinCylinderFiber u v) :
    (joinCylinderFiberHomEquiv u (l ≫ v) T (g ≫ joinCylinderFiberRestrictRight u l v)).val =
      (simplicialJoinBifunctor.map (𝟙 A ×ₘ l) ▷ T) ≫ (joinCylinderFiberHomEquiv u v T g).val := by
  rw [joinCylinderFiberHomEquiv_naturality, joinCylinderFiberRestrictRight, Equiv.apply_symm_apply]
  dsimp only
  rw [← Category.assoc, whisker_exchange, Category.assoc,
    ← joinCylinderFiberHomEquiv_naturality, Category.comp_id]

/-- Left and right restrictions on join cylinder fibers commute strictly. -/
private theorem joinCylinderFiberRestrictLeft_comp_restrictRight {A₀ A B₀ B Y : SSet.{u}}
    (k : A₀ ⟶ A) (u : A ⟶ Y) (l : B₀ ⟶ B) (v : B ⟶ Y) :
    joinCylinderFiberRestrictLeft k u v ≫ joinCylinderFiberRestrictRight (k ≫ u) l v =
      joinCylinderFiberRestrictRight u l v ≫ joinCylinderFiberRestrictLeft k u (l ≫ v) := by
  apply joinCylinderFiber_hom_ext
  rw [joinCylinderFiberHomEquiv_restrictRight, joinCylinderFiberHomEquiv_restrictLeft,
    ← Category.id_comp (joinCylinderFiberRestrictLeft k u v),
    joinCylinderFiberHomEquiv_restrictLeft,
    ← Category.id_comp (joinCylinderFiberRestrictRight u l v),
    joinCylinderFiberHomEquiv_restrictRight,
    ← Category.assoc, ← Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight,
    ← Functor.map_comp, ← Functor.map_comp, prod_comp, prod_comp,
    Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]

/-- Helper: every inner anodyne map has the left lifting property with respect to `Y ⟶ Δ[0]`
for any quasicategory `Y`. -/
private theorem hasLiftingProperty_toPoint_of_innerAnodyne {A B Y : SSet.{u}} [Y.Quasicategory]
    (j : A ⟶ B) (hj : SSet.innerAnodyneExtensions j) :
    HasLiftingProperty j (stdSimplex.isTerminalObj₀.from Y) := by
  have : InnerFibration (stdSimplex.isTerminalObj₀.from Y) := by
    refine ⟨fun _ _ f hf ↦ ?_⟩
    obtain @⟨n, i, h0, hn⟩ := hf
    refine ⟨fun {a b} sq ↦ ?_⟩
    obtain ⟨l, hl⟩ := Quasicategory.hornFilling h0 hn a
    exact ⟨⟨⟨l, hl.symm, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩
  exact hj _ ((SSet.innerFibration_iff _).1 inferInstance)

/-- Pushout-join of a right-anodyne map `k : A₀ ⟶ A` with `∅ ⟶ B` is inner anodyne (HTT 2.1.2.3). -/
private theorem innerAnodyne_pushoutJoinLeft {A₀ A B : SSet.{u}} (k : A₀ ⟶ A)
    (hk : IsRightAnodyne k) :
    let j : pushout (simplicialJoinInl A₀ B) k ⟶ simplicialJoin A B :=
      pushout.desc (simplicialJoinBifunctor.map (k ×ₘ 𝟙 B)) (simplicialJoinInl A B)
        (simplicialJoinInl_naturality k (𝟙 B))
    SSet.innerAnodyneExtensions j := by
  intro j
  let e₀ := simplicialJoinRightUnitIso (initialIsInitial (C := SSet.{u})) A₀
  let e := simplicialJoinRightUnitIso (initialIsInitial (C := SSet.{u})) A
  have h1 : e₀.hom ≫ simplicialJoinBifunctor.map (k ×ₘ 𝟙 (⊥_ SSet.{u})) = k ≫ e.hom :=
    simplicialJoinInl_naturality k (𝟙 _)
  have h2 : e₀.hom ≫ simplicialJoinBifunctor.map (𝟙 A₀ ×ₘ initial.to B) = simplicialJoinInl A₀ B :=
    (simplicialJoinInl_naturality (𝟙 A₀) (initial.to B)).trans (Category.id_comp _)
  have h3 : e.hom ≫ simplicialJoinBifunctor.map (𝟙 A ×ₘ initial.to B) = simplicialJoinInl A B :=
    (simplicialJoinInl_naturality (𝟙 A) (initial.to B)).trans (Category.id_comp _)
  have po : IsPushout (simplicialJoinBifunctor.map (k ×ₘ 𝟙 (⊥_ SSet.{u})))
      (simplicialJoinBifunctor.map (𝟙 A₀ ×ₘ initial.to B))
      (e.inv ≫ pushout.inr (simplicialJoinInl A₀ B) k)
      (pushout.inl (simplicialJoinInl A₀ B) k) := by
    refine (IsPushout.of_hasPushout (simplicialJoinInl A₀ B) k).flip.of_iso
      e₀ e (Iso.refl _) (Iso.refl _) h1.symm ?_ (by simp) (by simp)
    rw [Iso.refl_hom, Category.comp_id, h2]
  have : Mono (initial.to B) := inferInstance
  refine innerAnodyneExtensions_of_isPushout_rightAnodyne_join k hk (initial.to B) po ?_ ?_
  · rw [Category.assoc, pushout.inr_desc, ← h3, Iso.inv_hom_id_assoc]
  · exact pushout.inl_desc _ _ _

/-- Pushout-join of `∅ ⟶ A` with a left-anodyne map `l : B₀ ⟶ B` is inner anodyne (HTT 2.1.2.3). -/
private theorem innerAnodyne_pushoutJoinRight {A B₀ B : SSet.{u}} (l : B₀ ⟶ B)
    (hl : IsLeftAnodyne l) :
    let j : pushout (simplicialJoinInr A B₀) l ⟶ simplicialJoin A B :=
      pushout.desc (simplicialJoinBifunctor.map (𝟙 A ×ₘ l)) (simplicialJoinInr A B)
        (simplicialJoinInr_naturality (𝟙 A) l)
    SSet.innerAnodyneExtensions j := by
  intro j
  let e₀ := simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) B₀
  let e := simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) B
  have h1 : e₀.hom ≫ simplicialJoinBifunctor.map (𝟙 (⊥_ SSet.{u}) ×ₘ l) = l ≫ e.hom :=
    simplicialJoinInr_naturality (𝟙 _) l
  have h2 : e₀.hom ≫ simplicialJoinBifunctor.map (initial.to A ×ₘ 𝟙 B₀) = simplicialJoinInr A B₀ :=
    (simplicialJoinInr_naturality (initial.to A) (𝟙 B₀)).trans (Category.id_comp _)
  have h3 : e.hom ≫ simplicialJoinBifunctor.map (initial.to A ×ₘ 𝟙 B) = simplicialJoinInr A B :=
    (simplicialJoinInr_naturality (initial.to A) (𝟙 B)).trans (Category.id_comp _)
  have po : IsPushout (simplicialJoinBifunctor.map (initial.to A ×ₘ 𝟙 B₀))
      (simplicialJoinBifunctor.map (𝟙 (⊥_ SSet.{u}) ×ₘ l))
      (pushout.inl (simplicialJoinInr A B₀) l)
      (e.inv ≫ pushout.inr (simplicialJoinInr A B₀) l) := by
    refine (IsPushout.of_hasPushout (simplicialJoinInr A B₀) l).of_iso
      e₀ (Iso.refl _) e (Iso.refl _) ?_ h1.symm (by simp) (by simp)
    rw [Iso.refl_hom, Category.comp_id, h2]
  have : Mono (initial.to A) := inferInstance
  refine innerAnodyneExtensions_of_isPushout_join_leftAnodyne (initial.to A) l hl po ?_ ?_
  · exact pushout.inl_desc _ _ _
  · rw [Category.assoc, pushout.inr_desc, ← h3, Iso.inv_hom_id_assoc]

/-- Left restriction of `joinCylinderFiber` along a right-anodyne map is a trivial Kan fibration
when the target `Y` is a quasicategory. -/
private theorem trivialKanFibrations_joinCylinderFiberRestrictLeft {A₀ A B Y : SSet.{u}}
    [Y.Quasicategory] (k : A₀ ⟶ A) (hk : IsRightAnodyne k) (u : A ⟶ Y) (v : B ⟶ Y) :
    trivialKanFibrations (joinCylinderFiberRestrictLeft k u v) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  intro U V i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  let fU := joinCylinderFiberHomEquiv u v U a
  let fV := joinCylinderFiberHomEquiv (k ≫ u) v V b
  have hUV : (simplicialJoinBifunctor.map (k ×ₘ 𝟙 B) ▷ U) ≫ fU.val =
      (simplicialJoin A₀ B ◁ i) ≫ fV.val := by
    have := congrArg (fun g ↦ (joinCylinderFiberHomEquiv (k ≫ u) v U g).val) sq.w
    rwa [joinCylinderFiberHomEquiv_restrictLeft, joinCylinderFiberHomEquiv_naturality] at this
  let Q := pushout (simplicialJoinInl A₀ B) k
  let j : Q ⟶ simplicialJoin A B :=
    pushout.desc (simplicialJoinBifunctor.map (k ×ₘ 𝟙 B)) (simplicialJoinInl A B)
      (simplicialJoinInl_naturality k (𝟙 B))
  have hj : SSet.innerAnodyneExtensions j := innerAnodyne_pushoutJoinLeft k hk
  have poV : IsPushout (simplicialJoinInl A₀ B ▷ V) (k ▷ V)
      (pushout.inl (simplicialJoinInl A₀ B) k ▷ V)
      (pushout.inr (simplicialJoinInl A₀ B) k ▷ V) :=
    (IsPushout.of_hasPushout (simplicialJoinInl A₀ B) k).map (tensorRight V)
  have poU : IsPushout (simplicialJoinInl A₀ B ▷ U) (k ▷ U)
      (pushout.inl (simplicialJoinInl A₀ B) k ▷ U)
      (pushout.inr (simplicialJoinInl A₀ B) k ▷ U) :=
    (IsPushout.of_hasPushout (simplicialJoinInl A₀ B) k).map (tensorRight U)
  let gV : Q ⊗ V ⟶ Y := poV.desc fV.val (CartesianMonoidalCategory.fst A V ≫ u) (by
    rw [fV.property.1, ← Category.assoc, ← CartesianMonoidalCategory.whiskerRight_fst, Category.assoc])
  let sqPush := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) j i
  have hInner : SSet.innerAnodyneExtensions sqPush.ι :=
    SSet.innerAnodyneExtensions_pushoutObjObjι' sqPush hj
  have hGlue : (j ▷ U) ≫ fU.val = (Q ◁ i) ≫ gV := by
    apply poU.hom_ext
    · rw [← Category.assoc, ← comp_whiskerRight, pushout.inl_desc,
        ← Category.assoc, ← whisker_exchange, Category.assoc, poV.inl_desc, hUV]
    · rw [← Category.assoc, ← comp_whiskerRight, pushout.inr_desc, fU.property.1,
        ← Category.assoc, ← whisker_exchange, Category.assoc, poV.inr_desc,
        ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst]
  let d : sqPush.pt ⟶ Y := sqPush.isPushout.desc fU.val gV hGlue
  have hLift : HasLiftingProperty sqPush.ι (stdSimplex.isTerminalObj₀.from Y) :=
    hasLiftingProperty_toPoint_of_innerAnodyne sqPush.ι hInner
  have sqY : CommSq d sqPush.ι (stdSimplex.isTerminalObj₀.from Y)
      (stdSimplex.isTerminalObj₀.from _) := ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨l⟩ := (hLift.sq_hasLift sqY).exists_lift
  have hFacInr : (j ▷ V) ≫ l.l = gV := by
    have h := congrArg (sqPush.inr ≫ ·) l.fac_left
    rw [sqPush.isPushout.inr_desc, ← Category.assoc, sqPush.inr_ι] at h
    exact h
  have hF_inl : (simplicialJoinInl A B ▷ V) ≫ l.l = CartesianMonoidalCategory.fst A V ≫ u := by
    have h := congrArg ((pushout.inr (simplicialJoinInl A₀ B) k ▷ V) ≫ ·) hFacInr
    rw [← Category.assoc, ← comp_whiskerRight, pushout.inr_desc, poV.inr_desc] at h
    exact h
  have hF_left : (simplicialJoinBifunctor.map (k ×ₘ 𝟙 B) ▷ V) ≫ l.l = fV.val := by
    have h := congrArg ((pushout.inl (simplicialJoinInl A₀ B) k ▷ V) ≫ ·) hFacInr
    rw [← Category.assoc, ← comp_whiskerRight, pushout.inl_desc, poV.inl_desc] at h
    exact h
  have hF_inr : (simplicialJoinInr A B ▷ V) ≫ l.l = CartesianMonoidalCategory.fst B V ≫ v := by
    have h := congrArg ((simplicialJoinInr A₀ B ▷ V) ≫ ·) hF_left
    rw [← Category.assoc, ← comp_whiskerRight, simplicialJoinInr_naturality, Category.id_comp,
      fV.property.2] at h
    exact h
  let L : V ⟶ joinCylinderFiber u v := (joinCylinderFiberHomEquiv u v V).symm ⟨l.l, hF_inl, hF_inr⟩
  refine ⟨⟨⟨L, ?_, ?_⟩⟩⟩
  · apply joinCylinderFiber_hom_ext
    rw [joinCylinderFiberHomEquiv_naturality]
    simp only [L, Equiv.apply_symm_apply]
    have h := congrArg (sqPush.inl ≫ ·) l.fac_left
    rw [sqPush.isPushout.inl_desc, ← Category.assoc, sqPush.inl_ι] at h
    exact h
  · apply joinCylinderFiber_hom_ext
    rw [joinCylinderFiberHomEquiv_restrictLeft]
    simp only [L, Equiv.apply_symm_apply]
    exact hF_left

/-- Right restriction of `joinCylinderFiber` along a left-anodyne map is a trivial Kan fibration
when the target `Y` is a quasicategory. -/
private theorem trivialKanFibrations_joinCylinderFiberRestrictRight {A B₀ B Y : SSet.{u}}
    [Y.Quasicategory] (u : A ⟶ Y) (l : B₀ ⟶ B) (hl : IsLeftAnodyne l) (v : B ⟶ Y) :
    trivialKanFibrations (joinCylinderFiberRestrictRight u l v) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  intro U V i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  let fU := joinCylinderFiberHomEquiv u v U a
  let fV := joinCylinderFiberHomEquiv u (l ≫ v) V b
  have hUV : (simplicialJoinBifunctor.map (𝟙 A ×ₘ l) ▷ U) ≫ fU.val =
      (simplicialJoin A B₀ ◁ i) ≫ fV.val := by
    have := congrArg (fun g ↦ (joinCylinderFiberHomEquiv u (l ≫ v) U g).val) sq.w
    rwa [joinCylinderFiberHomEquiv_restrictRight, joinCylinderFiberHomEquiv_naturality] at this
  let Q := pushout (simplicialJoinInr A B₀) l
  let j : Q ⟶ simplicialJoin A B :=
    pushout.desc (simplicialJoinBifunctor.map (𝟙 A ×ₘ l)) (simplicialJoinInr A B)
      (simplicialJoinInr_naturality (𝟙 A) l)
  have hj : SSet.innerAnodyneExtensions j := innerAnodyne_pushoutJoinRight l hl
  have poV : IsPushout (simplicialJoinInr A B₀ ▷ V) (l ▷ V)
      (pushout.inl (simplicialJoinInr A B₀) l ▷ V)
      (pushout.inr (simplicialJoinInr A B₀) l ▷ V) :=
    (IsPushout.of_hasPushout (simplicialJoinInr A B₀) l).map (tensorRight V)
  have poU : IsPushout (simplicialJoinInr A B₀ ▷ U) (l ▷ U)
      (pushout.inl (simplicialJoinInr A B₀) l ▷ U)
      (pushout.inr (simplicialJoinInr A B₀) l ▷ U) :=
    (IsPushout.of_hasPushout (simplicialJoinInr A B₀) l).map (tensorRight U)
  let gV : Q ⊗ V ⟶ Y := poV.desc fV.val (CartesianMonoidalCategory.fst B V ≫ v) (by
    rw [fV.property.2, ← Category.assoc, ← CartesianMonoidalCategory.whiskerRight_fst, Category.assoc])
  let sqPush := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) j i
  have hInner : SSet.innerAnodyneExtensions sqPush.ι :=
    SSet.innerAnodyneExtensions_pushoutObjObjι' sqPush hj
  have hGlue : (j ▷ U) ≫ fU.val = (Q ◁ i) ≫ gV := by
    apply poU.hom_ext
    · rw [← Category.assoc, ← comp_whiskerRight, pushout.inl_desc,
        ← Category.assoc, ← whisker_exchange, Category.assoc, poV.inl_desc, hUV]
    · rw [← Category.assoc, ← comp_whiskerRight, pushout.inr_desc, fU.property.2,
        ← Category.assoc, ← whisker_exchange, Category.assoc, poV.inr_desc,
        ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst]
  let d : sqPush.pt ⟶ Y := sqPush.isPushout.desc fU.val gV hGlue
  have hLift : HasLiftingProperty sqPush.ι (stdSimplex.isTerminalObj₀.from Y) :=
    hasLiftingProperty_toPoint_of_innerAnodyne sqPush.ι hInner
  have sqY : CommSq d sqPush.ι (stdSimplex.isTerminalObj₀.from Y)
      (stdSimplex.isTerminalObj₀.from _) := ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨m⟩ := (hLift.sq_hasLift sqY).exists_lift
  have hFacInr : (j ▷ V) ≫ m.l = gV := by
    have h := congrArg (sqPush.inr ≫ ·) m.fac_left
    rw [sqPush.isPushout.inr_desc, ← Category.assoc, sqPush.inr_ι] at h
    exact h
  have hF_inr : (simplicialJoinInr A B ▷ V) ≫ m.l = CartesianMonoidalCategory.fst B V ≫ v := by
    have h := congrArg ((pushout.inr (simplicialJoinInr A B₀) l ▷ V) ≫ ·) hFacInr
    rw [← Category.assoc, ← comp_whiskerRight, pushout.inr_desc, poV.inr_desc] at h
    exact h
  have hF_right : (simplicialJoinBifunctor.map (𝟙 A ×ₘ l) ▷ V) ≫ m.l = fV.val := by
    have h := congrArg ((pushout.inl (simplicialJoinInr A B₀) l ▷ V) ≫ ·) hFacInr
    rw [← Category.assoc, ← comp_whiskerRight, pushout.inl_desc, poV.inl_desc] at h
    exact h
  have hF_inl : (simplicialJoinInl A B ▷ V) ≫ m.l = CartesianMonoidalCategory.fst A V ≫ u := by
    have h := congrArg ((simplicialJoinInl A B₀ ▷ V) ≫ ·) hF_right
    rw [← Category.assoc, ← comp_whiskerRight, simplicialJoinInl_naturality, Category.id_comp,
      fV.property.1] at h
    exact h
  let L : V ⟶ joinCylinderFiber u v := (joinCylinderFiberHomEquiv u v V).symm ⟨m.l, hF_inl, hF_inr⟩
  refine ⟨⟨⟨L, ?_, ?_⟩⟩⟩
  · apply joinCylinderFiber_hom_ext
    rw [joinCylinderFiberHomEquiv_naturality]
    simp only [L, Equiv.apply_symm_apply]
    have h := congrArg (sqPush.inl ≫ ·) m.fac_left
    rw [sqPush.isPushout.inl_desc, ← Category.assoc, sqPush.inl_ι] at h
    exact h
  · apply joinCylinderFiber_hom_ext
    rw [joinCylinderFiberHomEquiv_restrictRight]
    simp only [L, Equiv.apply_symm_apply]
    exact hF_right

/-! ### Identification at points and comparisons with strict overcategory/undercategory fibers -/

private theorem simplicialJoinInl_zero_zero_comp_std :
    simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
  rw [simplicialJoinStdIso_inl]
  apply SSet.yonedaEquiv.injective
  ext i
  fin_cases i
  rfl

private theorem simplicialJoinInr_zero_zero_comp_std :
    simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
  rw [simplicialJoinStdIso_inr]
  apply SSet.yonedaEquiv.injective
  ext i
  fin_cases i
  rfl

private theorem leftCylinderEndpoint_eq_comp_joinStd (i : Fin 2) (T : SSet.{u}) :
    (match i with
      | 0 => simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0]
      | 1 => simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]) ▷ T ≫
      ((simplicialJoinStdIso 0 0).hom ▷ T) =
      CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) T ≫ leftCylinderEndpoint i T := by
  rw [← comp_whiskerRight]
  apply CartesianMonoidalCategory.hom_ext
  · rw [CartesianMonoidalCategory.whiskerRight_fst, Category.assoc,
      leftCylinderEndpoint, CartesianMonoidalCategory.lift_fst, SSet.comp_const]
    fin_cases i
    · rw [simplicialJoinInl_zero_zero_comp_std, SSet.comp_const]; rfl
    · rw [simplicialJoinInr_zero_zero_comp_std, SSet.comp_const]; rfl
  · rw [CartesianMonoidalCategory.whiskerRight_snd, Category.assoc,
      leftCylinderEndpoint, CartesianMonoidalCategory.lift_snd, Category.comp_id]

/-- At two vertices `x, y`, the join cylinder fiber is isomorphic to `cylinderMappingFiber x y`. -/
private def joinCylinderPointIso {Y : SSet.{u}} (x y : Y _⦋0⦌) :
    joinCylinderFiber (SSet.const x : (Δ[0] : SSet.{u}) ⟶ Y)
        (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y) ≅
      cylinderMappingFiber x y := by
  let σ := (simplicialJoinStdIso.{u} 0 0)
  have h0 (T : SSet.{u}) :
      (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ▷ T) ≫ (σ.hom ▷ T) =
        CartesianMonoidalCategory.snd Δ[0] T ≫ leftCylinderEndpoint 0 T :=
    leftCylinderEndpoint_eq_comp_joinStd 0 T
  have h1 (T : SSet.{u}) :
      (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ▷ T) ≫ (σ.hom ▷ T) =
        CartesianMonoidalCategory.snd Δ[0] T ≫ leftCylinderEndpoint 1 T :=
    leftCylinderEndpoint_eq_comp_joinStd 1 T
  have hIso (T : SSet.{u}) : IsIso (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) T) := by
    refine ⟨⟨CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from T) (𝟙 T), ?_, ?_⟩⟩
    · apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id, Category.id_comp]
    · rw [CartesianMonoidalCategory.lift_snd]
  let φ : joinCylinderFiber (SSet.const x : (Δ[0] : SSet.{u}) ⟶ Y) (SSet.const y) ⟶
      cylinderMappingFiber x y :=
    (cylinderMappingFiberHomEquiv x y).symm
      (let f := joinCylinderFiberHomEquiv (SSet.const x) (SSet.const y) _ (𝟙 _)
       ⟨(σ.inv ▷ _) ≫ f.val,
         by
           apply (cancel_epi (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) _)).1
           rw [← Category.assoc, ← h0, Category.assoc, ← Category.assoc (σ.hom ▷ _),
             ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.id_comp,
             f.property.1, SSet.comp_const, SSet.comp_const],
         by
           apply (cancel_epi (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) _)).1
           rw [← Category.assoc, ← h1, Category.assoc, ← Category.assoc (σ.hom ▷ _),
             ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.id_comp,
             f.property.2, SSet.comp_const, SSet.comp_const]⟩)
  let ψ : cylinderMappingFiber x y ⟶
      joinCylinderFiber (SSet.const x : (Δ[0] : SSet.{u}) ⟶ Y) (SSet.const y) :=
    (joinCylinderFiberHomEquiv (SSet.const x) (SSet.const y) _).symm
      (let g := cylinderMappingFiberHomEquiv x y (𝟙 _)
       ⟨(σ.hom ▷ _) ≫ g.val,
         by rw [← Category.assoc, h0, Category.assoc, g.property.1, SSet.comp_const, SSet.comp_const],
         by rw [← Category.assoc, h1, Category.assoc, g.property.2, SSet.comp_const, SSet.comp_const]⟩)
  refine ⟨φ, ψ, ?_, ?_⟩
  · apply joinCylinderFiber_hom_ext
    rw [joinCylinderFiberHomEquiv_naturality]
    dsimp only [ψ]
    rw [Equiv.apply_symm_apply, ← Category.assoc, whisker_exchange, Category.assoc,
      ← cylinderMappingFiberHomEquiv_naturality, Category.comp_id]
    dsimp only [φ]
    rw [Equiv.apply_symm_apply, ← Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id,
      id_whiskerRight, Category.id_comp]
  · apply (cylinderMappingFiberHomEquiv x y).injective
    apply Subtype.ext
    rw [cylinderMappingFiberHomEquiv_naturality]
    dsimp only [φ]
    rw [Equiv.apply_symm_apply, ← Category.assoc, whisker_exchange, Category.assoc,
      ← joinCylinderFiberHomEquiv_naturality, Category.comp_id]
    dsimp only [ψ]
    rw [Equiv.apply_symm_apply, ← Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id,
      id_whiskerRight, Category.id_comp]

private theorem joinCylinderPointIso_hom_val {Y T : SSet.{u}} (x y : Y _⦋0⦌)
    (g : T ⟶ joinCylinderFiber (SSet.const x : (Δ[0] : SSet.{u}) ⟶ Y) (SSet.const y)) :
    (cylinderMappingFiberHomEquiv x y (g ≫ (joinCylinderPointIso x y).hom)).val =
      ((simplicialJoinStdIso 0 0).inv ▷ T) ≫
        (joinCylinderFiberHomEquiv (SSet.const x) (SSet.const y) T g).val := by
  rw [cylinderMappingFiberHomEquiv_naturality]
  dsimp only [joinCylinderPointIso]
  rw [Equiv.apply_symm_apply, ← Category.assoc, whisker_exchange, Category.assoc,
    ← joinCylinderFiberHomEquiv_naturality, Category.comp_id]

private theorem kanComplex_joinCylinderPoint {Y : SSet.{u}} [Y.Quasicategory] (x y : Y _⦋0⦌) :
    (joinCylinderFiber (SSet.const x : (Δ[0] : SSet.{u}) ⟶ Y)
      (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)).KanComplex := by
  have : (cylinderMappingFiber x y).KanComplex := cylinderMappingFiber_kanComplex x y
  exact kanComplex_of_iso (joinCylinderPointIso x y).hom

/-! #### Collapse maps from join cylinders to overcategory and undercategory joins -/

private def collapseLeftOrdinal (b n : ℕ) :
    (Fin (0 + b + 2) × Fin (n + 1)) →o Fin (n + b + 2) where
  toFun p :=
    if h : p.1.val = 0 then
      (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋b⦌).toOrderHom p.2
    else
      (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋b⦌).toOrderHom
        ⟨p.1.val - 1, by have := p.1.isLt; dsimp only [SimplexCategory.len_mk]; omega⟩
  monotone' p q hpq := by
    dsimp only
    split_ifs with hp hq hq
    · exact (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋b⦌).toOrderHom.monotone hpq.2
    · rw [AugmentedSimplexCategory.inl'_eval, AugmentedSimplexCategory.inr'_eval, Fin.le_def]
      simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
      have := p.2.isLt
      omega
    · have : q.1.val = 0 := hq
      have : p.1.val ≤ q.1.val := hpq.1
      omega
    · exact (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋b⦌).toOrderHom.monotone
        (by rw [Fin.le_def]; dsimp only; have : p.1.val ≤ q.1.val := hpq.1; omega)

private def collapseLeftStd (b n : ℕ) :
    ((Δ[0 + b + 1] : SSet.{u}) ⊗ Δ[n]) ⟶ Δ[n + b + 1] where
  app d := ↾fun z ↦ stdSimplex.objMk
    ((collapseLeftOrdinal b n).comp
      ((stdSimplex.asOrderHom z.1).prod (stdSimplex.asOrderHom z.2)))
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro z
    apply stdSimplex.ext
    intro i
    rfl

/-- Canonical collapse `(Δ[0] ⋆ Δ[b]) ⊗ Δ[n] ⟶ Δ[n] ⋆ Δ[b]`. -/
private def collapseLeft (b n : ℕ) :
    (simplicialJoin (Δ[0] : SSet.{u}) Δ[b]) ⊗ Δ[n] ⟶ simplicialJoin Δ[n] Δ[b] :=
  ((simplicialJoinStdIso 0 b).hom ▷ Δ[n]) ≫ collapseLeftStd b n ≫ (simplicialJoinStdIso n b).inv

/-- Two maps `Δ[1] ⊗ Δ[n] ⟶ Δ[m]` agree if they agree on both ends `leftCylinderEndpoint 0` and
`leftCylinderEndpoint 1`. -/
private theorem cylinder_stdSimplex_hom_ext {n m : ℕ}
    {f g : ((Δ[1] : SSet.{u}) ⊗ Δ[n]) ⟶ Δ[m]}
    (h0 : leftCylinderEndpoint 0 (Δ[n] : SSet.{u}) ≫ f = leftCylinderEndpoint 0 Δ[n] ≫ g)
    (h1 : leftCylinderEndpoint 1 (Δ[n] : SSet.{u}) ≫ f = leftCylinderEndpoint 1 Δ[n] ≫ g) :
    f = g := by
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply stdSimplex.ext
  intro i
  let pt : ⦋0⦌ ⟶ ⦋d⦌ := SimplexCategory.const ⦋0⦌ ⦋d⦌ i
  have hf := congrArg (fun x ↦ x 0)
    (ConcreteCategory.congr_hom (f.naturality pt.op) z)
  have hg := congrArg (fun x ↦ x 0)
    (ConcreteCategory.congr_hom (g.naturality pt.op) z)
  have hmap_f : f.app (op ⦋0⦌) (((Δ[1] : SSet.{u}) ⊗ Δ[n]).map pt.op z) 0 = f.app (op ⦋d⦌) z i :=
    hf
  have hmap_g : g.app (op ⦋0⦌) (((Δ[1] : SSet.{u}) ⊗ Δ[n]).map pt.op z) 0 = g.app (op ⦋d⦌) z i :=
    hg
  rw [← hmap_f, ← hmap_g]
  let z2 : (Δ[n] : SSet.{u}) _⦋0⦌ := (Δ[n] : SSet.{u}).map pt.op z.2
  have hcases : z.1 i = 0 ∨ z.1 i = 1 := by
    cases h : z.1 i using Fin.cases with
    | zero => exact Or.inl rfl
    | succ j => exact Or.inr (congrArg Fin.succ (Subsingleton.elim j 0))
  rcases hcases with h | h
  · have hpt : ((Δ[1] : SSet.{u}) ⊗ Δ[n]).map pt.op z =
        (leftCylinderEndpoint 0 (Δ[n] : SSet.{u})).app (op ⦋0⦌) z2 := by
      apply Prod.ext
      · apply stdSimplex.ext; intro j; fin_cases j; exact h
      · rfl
    rw [hpt]
    exact congrArg (fun x ↦ x 0) (ConcreteCategory.congr_hom (NatTrans.congr_app h0 (op ⦋0⦌)) z2)
  · have hpt : ((Δ[1] : SSet.{u}) ⊗ Δ[n]).map pt.op z =
        (leftCylinderEndpoint 1 (Δ[n] : SSet.{u})).app (op ⦋0⦌) z2 := by
      apply Prod.ext
      · apply stdSimplex.ext; intro j; fin_cases j; exact h
      · rfl
    rw [hpt]
    exact congrArg (fun x ↦ x 0) (ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌)) z2)

private theorem collapseLeft_inl (b n : ℕ) :
    (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[b] ▷ Δ[n]) ≫ collapseLeft b n =
      CartesianMonoidalCategory.snd Δ[0] Δ[n] ≫ simplicialJoinInl Δ[n] Δ[b] := by
  apply (cancel_mono (simplicialJoinStdIso n b).hom).1
  simp only [collapseLeft, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    simplicialJoinStdIso_inl, ← comp_whiskerRight_assoc]
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply stdSimplex.ext
  intro i
  have hz : ((AugmentedSimplexCategory.inl' ⦋0⦌ ⦋b⦌).toOrderHom (z.1 i)).val = 0 := by
    rw [AugmentedSimplexCategory.inl'_eval]
    simp only [Fin.val_cast, Fin.val_castAdd]
    exact Nat.lt_one_iff.1 (z.1 i).isLt
  change collapseLeftOrdinal b n ((AugmentedSimplexCategory.inl' ⦋0⦌ ⦋b⦌).toOrderHom (z.1 i), z.2 i) =
    (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋b⦌).toOrderHom (z.2 i)
  simp only [collapseLeftOrdinal, OrderHom.coe_mk, dite_eq_left hz]

private theorem collapseLeft_inr (b n : ℕ) :
    (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[b] ▷ Δ[n]) ≫ collapseLeft b n =
      CartesianMonoidalCategory.fst Δ[b] Δ[n] ≫ simplicialJoinInr Δ[n] Δ[b] := by
  apply (cancel_mono (simplicialJoinStdIso n b).hom).1
  simp only [collapseLeft, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    simplicialJoinStdIso_inr, ← comp_whiskerRight_assoc]
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply stdSimplex.ext
  intro i
  have hz : ((AugmentedSimplexCategory.inr' ⦋0⦌ ⦋b⦌).toOrderHom (z.1 i)).val = (z.1 i).val + 1 := by
    rw [AugmentedSimplexCategory.inr'_eval]
    simp only [Fin.val_cast, Fin.val_natAdd]
    omega
  change collapseLeftOrdinal b n ((AugmentedSimplexCategory.inr' ⦋0⦌ ⦋b⦌).toOrderHom (z.1 i), z.2 i) =
    (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋b⦌).toOrderHom (z.1 i)
  simp only [collapseLeftOrdinal, OrderHom.coe_mk]
  rw [dite_eq_right (by rw [hz]; omega)]
  congr 1
  apply Fin.ext
  dsimp only
  omega

private theorem collapseLeft_natural_right {b m n : ℕ} (k : ⦋m⦌ ⟶ ⦋n⦌) :
    (simplicialJoin (Δ[0] : SSet.{u}) Δ[b] ◁ stdSimplex.map k) ≫ collapseLeft b n =
      collapseLeft b m ≫ simplicialJoinBifunctor.map (stdSimplex.map k ×ₘ 𝟙 Δ[b]) := by
  apply (cancel_mono (simplicialJoinStdIso n b).hom).1
  simp only [collapseLeft, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hnat : simplicialJoinBifunctor.map (stdSimplex.map k ×ₘ 𝟙 (Δ[b] : SSet.{u})) ≫
      (simplicialJoinStdIso n b).hom =
      (simplicialJoinStdIso m b).hom ≫
        stdSimplex.map (AugmentedSimplexCategory.tensorHomOf k (𝟙 ⦋b⦌)) := by
    rw [← stdSimplex.map_id]
    exact simplicialJoinStdIso_naturality k (𝟙 ⦋b⦌)
  rw [hnat, Iso.inv_hom_id_assoc]
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply stdSimplex.ext
  intro i
  let v := ((simplicialJoinStdIso 0 b).hom.app (op ⦋d⦌) z.1) i
  change collapseLeftOrdinal b n (v, k.toOrderHom (z.2 i)) =
    (AugmentedSimplexCategory.tensorHomOf k (𝟙 ⦋b⦌)).toOrderHom (collapseLeftOrdinal b m (v, z.2 i))
  simp only [collapseLeftOrdinal, OrderHom.coe_mk]
  split_ifs with hv
  · have hl := AugmentedSimplexCategory.inl_comp_tensorHom
      (x₁ := .of ⦋m⦌) (y₁ := .of ⦋n⦌) (x₂ := .of ⦋b⦌) (y₂ := .of ⦋b⦌) k (𝟙 ⦋b⦌)
    exact (congrArg (fun α ↦ α.toOrderHom (z.2 i)) hl).symm
  · have hr := AugmentedSimplexCategory.inr_comp_tensorHom
      (x₁ := .of ⦋m⦌) (y₁ := .of ⦋n⦌) (x₂ := .of ⦋b⦌) (y₂ := .of ⦋b⦌) k (𝟙 ⦋b⦌)
    exact (congrArg (fun α ↦ α.toOrderHom ⟨v.val - 1, by have := v.isLt; dsimp only [SimplexCategory.len_mk]; omega⟩) hr).symm

private theorem collapseLeft_natural_left {b₀ b n : ℕ} (φ : ⦋b₀⦌ ⟶ ⦋b⦌) :
    (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.map φ) ▷ Δ[n]) ≫
        collapseLeft b n =
      collapseLeft b₀ n ≫ simplicialJoinBifunctor.map (𝟙 Δ[n] ×ₘ stdSimplex.map φ) := by
  apply (cancel_mono (simplicialJoinStdIso n b).hom).1
  simp only [collapseLeft, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hnat1 : simplicialJoinBifunctor.map (𝟙 (Δ[n] : SSet.{u}) ×ₘ stdSimplex.map φ) ≫
      (simplicialJoinStdIso n b).hom =
      (simplicialJoinStdIso n b₀).hom ≫
        stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋n⦌) φ) := by
    rw [← stdSimplex.map_id]
    exact simplicialJoinStdIso_naturality (𝟙 ⦋n⦌) φ
  have hnat0 : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.map φ) ≫
      (simplicialJoinStdIso 0 b).hom =
      (simplicialJoinStdIso 0 b₀).hom ≫
        stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) φ) := by
    rw [← stdSimplex.map_id]
    exact simplicialJoinStdIso_naturality (𝟙 ⦋0⦌) φ
  rw [hnat1, Iso.inv_hom_id_assoc, ← comp_whiskerRight_assoc, hnat0, comp_whiskerRight_assoc]
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply stdSimplex.ext
  intro i
  let v := ((simplicialJoinStdIso 0 b₀).hom.app (op ⦋d⦌) z.1) i
  change collapseLeftOrdinal b n
      ((AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) φ).toOrderHom v, z.2 i) =
    (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋n⦌) φ).toOrderHom
      (collapseLeftOrdinal b₀ n (v, z.2 i))
  have hl0 := AugmentedSimplexCategory.inl_comp_tensorHom
    (x₁ := .of ⦋0⦌) (y₁ := .of ⦋0⦌) (x₂ := .of ⦋b₀⦌) (y₂ := .of ⦋b⦌) (𝟙 ⦋0⦌) φ
  have hr0 := AugmentedSimplexCategory.inr_comp_tensorHom
    (x₁ := .of ⦋0⦌) (y₁ := .of ⦋0⦌) (x₂ := .of ⦋b₀⦌) (y₂ := .of ⦋b⦌) (𝟙 ⦋0⦌) φ
  have hln := AugmentedSimplexCategory.inl_comp_tensorHom
    (x₁ := .of ⦋n⦌) (y₁ := .of ⦋n⦌) (x₂ := .of ⦋b₀⦌) (y₂ := .of ⦋b⦌) (𝟙 ⦋n⦌) φ
  have hrn := AugmentedSimplexCategory.inr_comp_tensorHom
    (x₁ := .of ⦋n⦌) (y₁ := .of ⦋n⦌) (x₂ := .of ⦋b₀⦌) (y₂ := .of ⦋b⦌) (𝟙 ⦋n⦌) φ
  by_cases hv : v.val = 0
  · have hv0 : v = (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋b₀⦌).toOrderHom 0 := by
      apply Fin.ext
      rw [hv, AugmentedSimplexCategory.inl'_eval]
      rfl
    have hmap : (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) φ).toOrderHom v =
        (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋b⦌).toOrderHom 0 := by
      rw [hv0]
      exact congrArg (fun α ↦ α.toOrderHom 0) hl0
    have hmap0 : ((AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) φ).toOrderHom v).val = 0 := by
      rw [hmap, AugmentedSimplexCategory.inl'_eval]
      rfl
    simp only [collapseLeftOrdinal, OrderHom.coe_mk, dite_eq_left hv, dite_eq_left hmap0]
    exact (congrArg (fun α ↦ α.toOrderHom (z.2 i)) hln).symm
  · let j : Fin (b₀ + 1) := ⟨v.val - 1, by have := v.isLt; omega⟩
    have hvj : v = (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋b₀⦌).toOrderHom j := by
      apply Fin.ext
      rw [AugmentedSimplexCategory.inr'_eval]
      simp only [Fin.val_cast, Fin.val_natAdd, j]
      omega
    have hmap : (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) φ).toOrderHom v =
        (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋b⦌).toOrderHom (φ.toOrderHom j) := by
      rw [hvj]
      exact congrArg (fun α ↦ α.toOrderHom j) hr0
    have hmapval : ((AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) φ).toOrderHom v).val =
        (φ.toOrderHom j).val + 1 := by
      rw [hmap, AugmentedSimplexCategory.inr'_eval]
      simp only [Fin.val_cast, Fin.val_natAdd]
      omega
    have hmapne : ((AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) φ).toOrderHom v).val ≠ 0 := by
      rw [hmapval]; omega
    simp only [collapseLeftOrdinal, OrderHom.coe_mk]
    rw [dite_eq_right hv, dite_eq_right hmapne]
    have hidx : (⟨((AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) φ).toOrderHom v).val - 1,
        by
          have hlt : (φ.toOrderHom j).val < b + 1 := (φ.toOrderHom j).isLt
          rw [hmapval]; omega⟩ :
        Fin (b + 1)) = φ.toOrderHom j := by
      apply Fin.ext
      dsimp only
      omega
    rw [hidx]
    exact (congrArg (fun α ↦ α.toOrderHom j) hrn).symm

/-- Natural comparison from strict overcategory fiber `Y_{/v} ×_Y {a}` to `joinCylinderFiber a v`. -/
private def overFiberToJoinCylinder {Y : SSet.{u}} (a : Y _⦋0⦌) {b : ℕ}
    (v : (Δ[b] : SSet.{u}) ⟶ Y) :
    simplicialOvercategoryFiber v (SSet.const a) ⟶
      joinCylinderFiber (SSet.const a : (Δ[0] : SSet.{u}) ⟶ Y) v where
  app d := ↾fun s ↦
    let g : stdSimplex.obj d.unop ⟶ simplicialOvercategoryFiber v (SSet.const a) :=
      SSet.yonedaEquiv.symm s
    let f := simplicialOvercategoryFiberHomEquiv v (SSet.const a) (stdSimplex.obj d.unop) g
    SSet.yonedaEquiv ((joinCylinderFiberHomEquiv (SSet.const a) v (stdSimplex.obj d.unop)).symm
      ⟨collapseLeft b d.unop.len ≫ f.val,
        by rw [← Category.assoc, collapseLeft_inl, Category.assoc, f.property.1,
            SSet.comp_const, SSet.comp_const, SSet.comp_const],
        by rw [← Category.assoc, collapseLeft_inr, Category.assoc, f.property.2]⟩)
  naturality d e k := by
    obtain ⟨⟨n⟩⟩ := d
    obtain ⟨⟨m⟩⟩ := e
    obtain ⟨k⟩ := k
    let k' : ⦋m⦌ ⟶ ⦋n⦌ := k
    apply ConcreteCategory.hom_ext
    intro s
    change SSet.yonedaEquiv _ =
      (joinCylinderFiber (SSet.const a) v).map k'.op (SSet.yonedaEquiv _)
    rw [SSet.yonedaEquiv_naturality]
    congr 1
    apply joinCylinderFiber_hom_ext
    rw [joinCylinderFiberHomEquiv_naturality]
    simp only [Equiv.apply_symm_apply]
    change collapseLeft b m ≫
        (simplicialOvercategoryFiberHomEquiv v (SSet.const a) Δ[m]
          (SSet.yonedaEquiv.symm ((simplicialOvercategoryFiber v (SSet.const a)).map k'.op s))).val = _
    rw [← SSet.yonedaEquiv_symm_naturality_left k' s,
      simplicialOvercategoryFiberHomEquiv_naturality, ← Category.assoc,
      ← collapseLeft_natural_right k', Category.assoc]

private theorem overFiberToJoinCylinder_val {Y : SSet.{u}} (a : Y _⦋0⦌) {b n : ℕ}
    (v : (Δ[b] : SSet.{u}) ⟶ Y) (g : (Δ[n] : SSet.{u}) ⟶ simplicialOvercategoryFiber v (SSet.const a)) :
    (joinCylinderFiberHomEquiv (SSet.const a) v Δ[n] (g ≫ overFiberToJoinCylinder a v)).val =
      collapseLeft b n ≫ (simplicialOvercategoryFiberHomEquiv v (SSet.const a) Δ[n] g).val := by
  have h : g ≫ overFiberToJoinCylinder a v =
      SSet.yonedaEquiv.symm ((overFiberToJoinCylinder a v).app (op ⦋n⦌) (SSet.yonedaEquiv g)) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [h]
  change (joinCylinderFiberHomEquiv (SSet.const a) v Δ[n]
    (SSet.yonedaEquiv.symm (SSet.yonedaEquiv _))).val = _
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  exact congrArg (collapseLeft b n ≫ ·)
    (congrArg (fun f ↦ (simplicialOvercategoryFiberHomEquiv v (SSet.const a) Δ[n] f).val)
      (Equiv.symm_apply_apply SSet.yonedaEquiv g))

private theorem overFiberToJoinCylinder_natural {Y : SSet.{u}} (a : Y _⦋0⦌) {b₀ b : ℕ}
    (φ : ⦋b₀⦌ ⟶ ⦋b⦌) (v : (Δ[b] : SSet.{u}) ⟶ Y) :
    simplicialOvercategoryFiberRestrict (stdSimplex.map φ) rfl (SSet.const a) ≫
        overFiberToJoinCylinder a (stdSimplex.map φ ≫ v) =
      overFiberToJoinCylinder a v ≫
        joinCylinderFiberRestrictRight (SSet.const a) (stdSimplex.map φ) v := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro s
  let g : (Δ[n] : SSet.{u}) ⟶ simplicialOvercategoryFiber v (SSet.const a) :=
    SSet.yonedaEquiv.symm s
  have h : g ≫ simplicialOvercategoryFiberRestrict (stdSimplex.map φ) rfl (SSet.const a) ≫
      overFiberToJoinCylinder a (stdSimplex.map φ ≫ v) =
    g ≫ overFiberToJoinCylinder a v ≫
      joinCylinderFiberRestrictRight (SSet.const a) (stdSimplex.map φ) v := by
    apply joinCylinderFiber_hom_ext
    calc
      (joinCylinderFiberHomEquiv (SSet.const a) (stdSimplex.map φ ≫ v) Δ[n]
          (g ≫ simplicialOvercategoryFiberRestrict (stdSimplex.map φ) rfl (SSet.const a) ≫
            overFiberToJoinCylinder a (stdSimplex.map φ ≫ v))).val
        = (joinCylinderFiberHomEquiv (SSet.const a) (stdSimplex.map φ ≫ v) Δ[n]
            ((g ≫ simplicialOvercategoryFiberRestrict (stdSimplex.map φ) rfl (SSet.const a)) ≫
              overFiberToJoinCylinder a (stdSimplex.map φ ≫ v))).val := by
            rw [Category.assoc]
      _ = collapseLeft b₀ n ≫
            simplicialJoinBifunctor.map (𝟙 Δ[n] ×ₘ stdSimplex.map φ) ≫
              (simplicialOvercategoryFiberHomEquiv v (SSet.const a) Δ[n] g).val := by
            rw [overFiberToJoinCylinder_val, simplicialOvercategoryFiberHomEquiv_restrict]
      _ = (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.map φ) ▷ Δ[n]) ≫
            collapseLeft b n ≫
              (simplicialOvercategoryFiberHomEquiv v (SSet.const a) Δ[n] g).val := by
            rw [← Category.assoc, ← collapseLeft_natural_left φ, Category.assoc]
      _ = (joinCylinderFiberHomEquiv (SSet.const a) (stdSimplex.map φ ≫ v) Δ[n]
            (g ≫ overFiberToJoinCylinder a v ≫
              joinCylinderFiberRestrictRight (SSet.const a) (stdSimplex.map φ) v)).val := by
            rw [← Category.assoc g, joinCylinderFiberHomEquiv_restrictRight,
              overFiberToJoinCylinder_val]
  simpa only [g, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using congrArg SSet.yonedaEquiv h

private theorem collapseLeft_zero_eq_suffix (n : ℕ) :
    ((simplicialJoinStdIso.{u} 0 0).inv ▷ Δ[n]) ≫ collapseLeft 0 n =
      cylinderToSuffixPointJoin n := by
  apply (cancel_mono (simplicialJoinStdIso n 0).hom).1
  have hIso : IsIso (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u})) := by
    refine ⟨⟨CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from Δ[n]) (𝟙 _), ?_, ?_⟩⟩
    · apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id, Category.id_comp]
    · rw [CartesianMonoidalCategory.lift_snd]
  let c : (Δ[1] : SSet.{u}) ⊗ Δ[n] ⟶ simplicialJoin Δ[n] Δ[0] :=
    cylinderToSuffixPointJoin n
  change (((simplicialJoinStdIso.{u} 0 0).inv ▷ Δ[n]) ≫ collapseLeft 0 n) ≫
      (simplicialJoinStdIso n 0).hom =
    c ≫ (simplicialJoinStdIso n 0).hom
  apply cylinder_stdSimplex_hom_ext
  · apply (cancel_epi (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}))).1
    have h0 : leftCylinderEndpoint 0 (Δ[n] : SSet.{u}) ≫ c = simplicialJoinInl Δ[n] Δ[0] :=
      (cylinderToSuffixPointJoin_endpoints n).1
    calc
      CartesianMonoidalCategory.snd Δ[0] Δ[n] ≫ leftCylinderEndpoint 0 Δ[n] ≫
          (((simplicialJoinStdIso 0 0).inv ▷ Δ[n]) ≫ collapseLeft 0 n) ≫
            (simplicialJoinStdIso n 0).hom
        = (simplicialJoinInl Δ[0] Δ[0] ▷ Δ[n]) ≫ ((simplicialJoinStdIso 0 0).hom ▷ Δ[n]) ≫
            ((simplicialJoinStdIso 0 0).inv ▷ Δ[n]) ≫ collapseLeft 0 n ≫
              (simplicialJoinStdIso n 0).hom := by
            rw [← Category.assoc, ← leftCylinderEndpoint_eq_comp_joinStd 0 Δ[n]]
            simp only [Category.assoc]
      _ = CartesianMonoidalCategory.snd Δ[0] Δ[n] ≫
            simplicialJoinInl Δ[n] Δ[0] ≫ (simplicialJoinStdIso n 0).hom := by
            rw [← Category.assoc ((simplicialJoinStdIso 0 0).hom ▷ Δ[n]),
              ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.id_comp,
              ← Category.assoc, collapseLeft_inl, Category.assoc]
      _ = CartesianMonoidalCategory.snd Δ[0] Δ[n] ≫
            leftCylinderEndpoint 0 Δ[n] ≫ c ≫ (simplicialJoinStdIso n 0).hom := by
            rw [← h0, Category.assoc]
  · apply (cancel_epi (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}))).1
    have h1 : leftCylinderEndpoint 1 (Δ[n] : SSet.{u}) ≫ c =
        stdSimplex.isTerminalObj₀.from Δ[n] ≫ simplicialJoinInr Δ[n] Δ[0] :=
      (cylinderToSuffixPointJoin_endpoints n).2
    calc
      CartesianMonoidalCategory.snd Δ[0] Δ[n] ≫ leftCylinderEndpoint 1 Δ[n] ≫
          (((simplicialJoinStdIso 0 0).inv ▷ Δ[n]) ≫ collapseLeft 0 n) ≫
            (simplicialJoinStdIso n 0).hom
        = (simplicialJoinInr Δ[0] Δ[0] ▷ Δ[n]) ≫ ((simplicialJoinStdIso 0 0).hom ▷ Δ[n]) ≫
            ((simplicialJoinStdIso 0 0).inv ▷ Δ[n]) ≫ collapseLeft 0 n ≫
              (simplicialJoinStdIso n 0).hom := by
            rw [← Category.assoc, ← leftCylinderEndpoint_eq_comp_joinStd 1 Δ[n]]
            simp only [Category.assoc]
      _ = CartesianMonoidalCategory.fst Δ[0] Δ[n] ≫
            simplicialJoinInr Δ[n] Δ[0] ≫ (simplicialJoinStdIso n 0).hom := by
            rw [← Category.assoc ((simplicialJoinStdIso 0 0).hom ▷ Δ[n]),
              ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.id_comp,
              ← Category.assoc, collapseLeft_inr, Category.assoc]
      _ = CartesianMonoidalCategory.snd Δ[0] Δ[n] ≫
            leftCylinderEndpoint 1 Δ[n] ≫ c ≫ (simplicialJoinStdIso n 0).hom := by
            rw [stdSimplex.isTerminalObj₀.hom_ext
                (CartesianMonoidalCategory.fst (Δ[0] : SSet.{u}) Δ[n])
                (CartesianMonoidalCategory.snd Δ[0] Δ[n] ≫ stdSimplex.isTerminalObj₀.from Δ[n]),
              Category.assoc, ← Category.assoc (stdSimplex.isTerminalObj₀.from Δ[n]), ← h1,
              Category.assoc]

private theorem overFiberToJoinCylinder_point_comp_iso {Y : SSet.{u}} (a y : Y _⦋0⦌) :
    overFiberToJoinCylinder a (SSet.const y) ≫ (joinCylinderPointIso a y).hom =
      (rightMappingSpaceIso a y).hom ≫ rightMappingSpaceToCylinderFiber a y := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro s
  let g : (Δ[n] : SSet.{u}) ⟶ simplicialOvercategoryFiber (SSet.const y) (SSet.const a) :=
    SSet.yonedaEquiv.symm s
  have h : g ≫ overFiberToJoinCylinder a (SSet.const y) ≫ (joinCylinderPointIso a y).hom =
      g ≫ (rightMappingSpaceIso a y).hom ≫ rightMappingSpaceToCylinderFiber a y := by
    apply (cylinderMappingFiberHomEquiv a y).injective
    apply Subtype.ext
    rw [← Category.assoc, joinCylinderPointIso_hom_val, overFiberToJoinCylinder_val,
      ← Category.assoc, collapseLeft_zero_eq_suffix, ← Category.assoc,
      rightMappingSpaceToCylinderFiber_computation, rightMappingSpaceIso_probe,
      rightMappingSpaceHomEquiv_val]
    rfl
  simpa only [g, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using congrArg SSet.yonedaEquiv h

private theorem hasSimplicialHomotopyInverse_overFiberToJoinCylinder_edge {Y : SSet.{u}}
    [Y.Quasicategory] (a : Y _⦋0⦌) (g : (Δ[1] : SSet.{u}) ⟶ Y) :
    HasSimplicialHomotopyInverse (overFiberToJoinCylinder a g) := by
  let y₀ : Y _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ g)
  have hy₀ : stdSimplex.δ (1 : Fin 2) ≫ g = SSet.const y₀ := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have : (simplicialOvercategoryFiber g (SSet.const a)).KanComplex :=
    kanComplex_simplicialOvercategoryFiber g (SSet.const a)
  have : (simplicialOvercategoryFiber (stdSimplex.δ (1 : Fin 2) ≫ g) (SSet.const a)).KanComplex :=
    kanComplex_simplicialOvercategoryFiber _ (SSet.const a)
  have : (joinCylinderFiber (SSet.const a : (Δ[0] : SSet.{u}) ⟶ Y)
      (stdSimplex.δ (1 : Fin 2) ≫ g)).KanComplex := by
    rw [hy₀]
    exact kanComplex_joinCylinderPoint a y₀
  have hLeft : IsLeftAnodyne (stdSimplex.δ.{u} (1 : Fin 2)) := isLeftAnodyne_stdSimplex_δ_one
  have hRightTriv : trivialKanFibrations
      (joinCylinderFiberRestrictRight (SSet.const a : (Δ[0] : SSet.{u}) ⟶ Y)
        (stdSimplex.δ (1 : Fin 2)) g) :=
    trivialKanFibrations_joinCylinderFiberRestrictRight (SSet.const a) (stdSimplex.δ 1) hLeft g
  have : (joinCylinderFiber (SSet.const a : (Δ[0] : SSet.{u}) ⟶ Y) g).KanComplex :=
    kanComplex_of_trivialKanFibrations hRightTriv
  have hOverTriv : trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (stdSimplex.δ (1 : Fin 2)) rfl (SSet.const a)
        (p := g)) :=
    trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_leftAnodyne (stdSimplex.δ 1)
      ((isLeftAnodyne_iff_leftAnodyneExtensions _).1 hLeft) g (SSet.const a)
  have hBot : HasSimplicialHomotopyInverse
      (overFiberToJoinCylinder a (stdSimplex.δ (1 : Fin 2) ≫ g)) := by
    rw [hy₀]
    have : (LeanFormalizations.Quasicategories.rightMappingSpace a y₀).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex a y₀
    have : (cylinderMappingFiber a y₀).KanComplex := cylinderMappingFiber_kanComplex a y₀
    have : (simplicialOvercategoryFiber (SSet.const y₀ : (Δ[0] : SSet.{u}) ⟶ Y) (SSet.const a)).KanComplex :=
      kanComplex_simplicialOvercategoryFiber (SSet.const y₀ : (Δ[0] : SSet.{u}) ⟶ Y) (SSet.const a)
    have : (joinCylinderFiber (SSet.const a : (Δ[0] : SSet.{u}) ⟶ Y)
        (SSet.const y₀ : (Δ[0] : SSet.{u}) ⟶ Y)).KanComplex :=
      kanComplex_joinCylinderPoint a y₀
    exact hasSimplicialHomotopyInverse_of_iso_square _ _
      (rightMappingSpaceIso a y₀).inv (joinCylinderPointIso a y₀).inv
      (by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        exact (overFiberToJoinCylinder_point_comp_iso a y₀).symm)
      (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber a y₀)
  exact (hasSimplicialHomotopyInverse_iff_of_square
    (hasSimplicialHomotopyInverse_of_trivialKanFibrations hOverTriv)
    (hasSimplicialHomotopyInverse_of_trivialKanFibrations hRightTriv)
    (overFiberToJoinCylinder_natural a (SimplexCategory.δ (1 : Fin 2)) g).symm).2 hBot

private theorem hasSimplicialHomotopyInverse_joinCylinderRestrictRight_iff_over {Y : SSet.{u}}
    [Y.Quasicategory] (a : Y _⦋0⦌) (g : (Δ[1] : SSet.{u}) ⟶ Y) :
    HasSimplicialHomotopyInverse
        (joinCylinderFiberRestrictRight (SSet.const a : (Δ[0] : SSet.{u}) ⟶ Y)
          (stdSimplex.δ (0 : Fin 2)) g) ↔
      HasSimplicialHomotopyInverse (cartesianEdgeFiberSquareTop g (SSet.const a)) := by
  let y₀ : Y _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ g)
  let y₁ : Y _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ g)
  have hy₀ : stdSimplex.δ (1 : Fin 2) ≫ g = SSet.const y₀ := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hy₁ : stdSimplex.δ (0 : Fin 2) ≫ g = SSet.const y₁ := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have : (simplicialOvercategoryFiber g (SSet.const a)).KanComplex :=
    kanComplex_simplicialOvercategoryFiber g (SSet.const a)
  have : (simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ g) (SSet.const a)).KanComplex :=
    kanComplex_simplicialOvercategoryFiber _ (SSet.const a)
  have : (joinCylinderFiber (SSet.const a : (Δ[0] : SSet.{u}) ⟶ Y)
      (stdSimplex.δ (0 : Fin 2) ≫ g)).KanComplex := by
    rw [hy₁]; exact kanComplex_joinCylinderPoint a y₁
  have hLeft : IsLeftAnodyne (stdSimplex.δ.{u} (1 : Fin 2)) := isLeftAnodyne_stdSimplex_δ_one
  have : (joinCylinderFiber (SSet.const a : (Δ[0] : SSet.{u}) ⟶ Y)
      (stdSimplex.δ (1 : Fin 2) ≫ g)).KanComplex := by
    rw [hy₀]; exact kanComplex_joinCylinderPoint a y₀
  have : (joinCylinderFiber (SSet.const a : (Δ[0] : SSet.{u}) ⟶ Y) g).KanComplex :=
    kanComplex_of_trivialKanFibrations
      (trivialKanFibrations_joinCylinderFiberRestrictRight (SSet.const a) (stdSimplex.δ 1) hLeft g)
  have hBot : HasSimplicialHomotopyInverse
      (overFiberToJoinCylinder a (stdSimplex.δ (0 : Fin 2) ≫ g)) := by
    rw [hy₁]
    have : (LeanFormalizations.Quasicategories.rightMappingSpace a y₁).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex a y₁
    have : (cylinderMappingFiber a y₁).KanComplex := cylinderMappingFiber_kanComplex a y₁
    have : (simplicialOvercategoryFiber (SSet.const y₁ : (Δ[0] : SSet.{u}) ⟶ Y) (SSet.const a)).KanComplex :=
      kanComplex_simplicialOvercategoryFiber (SSet.const y₁ : (Δ[0] : SSet.{u}) ⟶ Y) (SSet.const a)
    have : (joinCylinderFiber (SSet.const a : (Δ[0] : SSet.{u}) ⟶ Y)
        (SSet.const y₁ : (Δ[0] : SSet.{u}) ⟶ Y)).KanComplex :=
      kanComplex_joinCylinderPoint a y₁
    exact hasSimplicialHomotopyInverse_of_iso_square _ _
      (rightMappingSpaceIso a y₁).inv (joinCylinderPointIso a y₁).inv
      (by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        exact (overFiberToJoinCylinder_point_comp_iso a y₁).symm)
      (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber a y₁)
  exact (hasSimplicialHomotopyInverse_iff_of_square
    (hasSimplicialHomotopyInverse_overFiberToJoinCylinder_edge a g) hBot
    (overFiberToJoinCylinder_natural a (SimplexCategory.δ (0 : Fin 2)) g)).symm

/-! #### Collapse maps from join cylinders to undercategory joins -/

private def collapseRightOrdinal (a n : ℕ) :
    (Fin (a + 0 + 2) × Fin (n + 1)) →o Fin (a + n + 2) where
  toFun p :=
    if h : p.1.val ≤ a then
      (AugmentedSimplexCategory.inl' ⦋a⦌ ⦋n⦌).toOrderHom
        ⟨p.1.val, by dsimp only [SimplexCategory.len_mk]; omega⟩
    else
      (AugmentedSimplexCategory.inr' ⦋a⦌ ⦋n⦌).toOrderHom p.2
  monotone' p q hpq := by
    dsimp only
    split_ifs with hp hq hq
    · exact (AugmentedSimplexCategory.inl' ⦋a⦌ ⦋n⦌).toOrderHom.monotone
        (by rw [Fin.le_def]; dsimp only; exact hpq.1)
    · rw [AugmentedSimplexCategory.inl'_eval, AugmentedSimplexCategory.inr'_eval, Fin.le_def]
      simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
      omega
    · have : p.1.val ≤ q.1.val := hpq.1
      omega
    · exact (AugmentedSimplexCategory.inr' ⦋a⦌ ⦋n⦌).toOrderHom.monotone hpq.2

private def collapseRightStd (a n : ℕ) :
    ((Δ[a + 0 + 1] : SSet.{u}) ⊗ Δ[n]) ⟶ Δ[a + n + 1] where
  app d := ↾fun z ↦ stdSimplex.objMk
    ((collapseRightOrdinal a n).comp
      ((stdSimplex.asOrderHom z.1).prod (stdSimplex.asOrderHom z.2)))
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro z
    apply stdSimplex.ext
    intro i
    rfl

/-- Canonical collapse `(Δ[a] ⋆ Δ[0]) ⊗ Δ[n] ⟶ Δ[a] ⋆ Δ[n]`. -/
private def collapseRight (a n : ℕ) :
    (simplicialJoin (Δ[a] : SSet.{u}) Δ[0]) ⊗ Δ[n] ⟶ simplicialJoin Δ[a] Δ[n] :=
  ((simplicialJoinStdIso a 0).hom ▷ Δ[n]) ≫ collapseRightStd a n ≫ (simplicialJoinStdIso a n).inv

private theorem collapseRight_inl (a n : ℕ) :
    (simplicialJoinInl (Δ[a] : SSet.{u}) Δ[0] ▷ Δ[n]) ≫ collapseRight a n =
      CartesianMonoidalCategory.fst Δ[a] Δ[n] ≫ simplicialJoinInl Δ[a] Δ[n] := by
  apply (cancel_mono (simplicialJoinStdIso a n).hom).1
  simp only [collapseRight, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    simplicialJoinStdIso_inl, ← comp_whiskerRight_assoc]
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply stdSimplex.ext
  intro i
  have hz : ((AugmentedSimplexCategory.inl' ⦋a⦌ ⦋0⦌).toOrderHom (z.1 i)).val = (z.1 i).val := by
    rw [AugmentedSimplexCategory.inl'_eval]
    simp only [Fin.val_cast, Fin.val_castAdd]
  have hle : ((AugmentedSimplexCategory.inl' ⦋a⦌ ⦋0⦌).toOrderHom (z.1 i)).val ≤ a := by
    rw [hz]; exact Nat.le_of_lt_succ (z.1 i).isLt
  change collapseRightOrdinal a n ((AugmentedSimplexCategory.inl' ⦋a⦌ ⦋0⦌).toOrderHom (z.1 i), z.2 i) =
    (AugmentedSimplexCategory.inl' ⦋a⦌ ⦋n⦌).toOrderHom (z.1 i)
  simp only [collapseRightOrdinal, OrderHom.coe_mk, dite_eq_left hle]
  exact congrArg (AugmentedSimplexCategory.inl' ⦋a⦌ ⦋n⦌).toOrderHom (Fin.ext hz)

private theorem collapseRight_inr (a n : ℕ) :
    (simplicialJoinInr (Δ[a] : SSet.{u}) Δ[0] ▷ Δ[n]) ≫ collapseRight a n =
      CartesianMonoidalCategory.snd Δ[0] Δ[n] ≫ simplicialJoinInr Δ[a] Δ[n] := by
  apply (cancel_mono (simplicialJoinStdIso a n).hom).1
  simp only [collapseRight, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    simplicialJoinStdIso_inr, ← comp_whiskerRight_assoc]
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply stdSimplex.ext
  intro i
  have hz : ((AugmentedSimplexCategory.inr' ⦋a⦌ ⦋0⦌).toOrderHom (z.1 i)).val = a + 1 := by
    rw [AugmentedSimplexCategory.inr'_eval]
    simp only [Fin.val_cast, Fin.val_natAdd]
    have := Nat.lt_one_iff.1 (z.1 i).isLt
    omega
  change collapseRightOrdinal a n ((AugmentedSimplexCategory.inr' ⦋a⦌ ⦋0⦌).toOrderHom (z.1 i), z.2 i) =
    (AugmentedSimplexCategory.inr' ⦋a⦌ ⦋n⦌).toOrderHom (z.2 i)
  simp only [collapseRightOrdinal, OrderHom.coe_mk]
  rw [dite_eq_right (by rw [hz]; omega)]

private theorem collapseRight_natural_right {a m n : ℕ} (k : ⦋m⦌ ⟶ ⦋n⦌) :
    (simplicialJoin (Δ[a] : SSet.{u}) Δ[0] ◁ stdSimplex.map k) ≫ collapseRight a n =
      collapseRight a m ≫ simplicialJoinBifunctor.map (𝟙 Δ[a] ×ₘ stdSimplex.map k) := by
  apply (cancel_mono (simplicialJoinStdIso a n).hom).1
  simp only [collapseRight, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hnat : simplicialJoinBifunctor.map (𝟙 (Δ[a] : SSet.{u}) ×ₘ stdSimplex.map k) ≫
      (simplicialJoinStdIso a n).hom =
      (simplicialJoinStdIso a m).hom ≫
        stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋a⦌) k) := by
    rw [← stdSimplex.map_id]
    exact simplicialJoinStdIso_naturality (𝟙 ⦋a⦌) k
  rw [hnat, Iso.inv_hom_id_assoc]
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply stdSimplex.ext
  intro i
  let v := ((simplicialJoinStdIso a 0).hom.app (op ⦋d⦌) z.1) i
  change collapseRightOrdinal a n (v, k.toOrderHom (z.2 i)) =
    (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋a⦌) k).toOrderHom (collapseRightOrdinal a m (v, z.2 i))
  simp only [collapseRightOrdinal, OrderHom.coe_mk]
  split_ifs with hv
  · have hl := AugmentedSimplexCategory.inl_comp_tensorHom
      (x₁ := .of ⦋a⦌) (y₁ := .of ⦋a⦌) (x₂ := .of ⦋m⦌) (y₂ := .of ⦋n⦌) (𝟙 ⦋a⦌) k
    exact (congrArg (fun α ↦ α.toOrderHom ⟨v.val, by dsimp only [SimplexCategory.len_mk]; omega⟩) hl).symm
  · have hr := AugmentedSimplexCategory.inr_comp_tensorHom
      (x₁ := .of ⦋a⦌) (y₁ := .of ⦋a⦌) (x₂ := .of ⦋m⦌) (y₂ := .of ⦋n⦌) (𝟙 ⦋a⦌) k
    exact (congrArg (fun α ↦ α.toOrderHom (z.2 i)) hr).symm

private theorem collapseRight_natural_left {a₀ a n : ℕ} (φ : ⦋a₀⦌ ⟶ ⦋a⦌) :
    (simplicialJoinBifunctor.map (stdSimplex.map φ ×ₘ 𝟙 (Δ[0] : SSet.{u})) ▷ Δ[n]) ≫
        collapseRight a n =
      collapseRight a₀ n ≫ simplicialJoinBifunctor.map (stdSimplex.map φ ×ₘ 𝟙 Δ[n]) := by
  apply (cancel_mono (simplicialJoinStdIso a n).hom).1
  simp only [collapseRight, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hnat1 : simplicialJoinBifunctor.map (stdSimplex.map φ ×ₘ 𝟙 (Δ[n] : SSet.{u})) ≫
      (simplicialJoinStdIso a n).hom =
      (simplicialJoinStdIso a₀ n).hom ≫
        stdSimplex.map (AugmentedSimplexCategory.tensorHomOf φ (𝟙 ⦋n⦌)) := by
    rw [← stdSimplex.map_id]
    exact simplicialJoinStdIso_naturality φ (𝟙 ⦋n⦌)
  have hnat0 : simplicialJoinBifunctor.map (stdSimplex.map φ ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (simplicialJoinStdIso a 0).hom =
      (simplicialJoinStdIso a₀ 0).hom ≫
        stdSimplex.map (AugmentedSimplexCategory.tensorHomOf φ (𝟙 ⦋0⦌)) := by
    rw [← stdSimplex.map_id]
    exact simplicialJoinStdIso_naturality φ (𝟙 ⦋0⦌)
  rw [hnat1, Iso.inv_hom_id_assoc, ← comp_whiskerRight_assoc, hnat0, comp_whiskerRight_assoc]
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply stdSimplex.ext
  intro i
  let v := ((simplicialJoinStdIso a₀ 0).hom.app (op ⦋d⦌) z.1) i
  change collapseRightOrdinal a n
      ((AugmentedSimplexCategory.tensorHomOf φ (𝟙 ⦋0⦌)).toOrderHom v, z.2 i) =
    (AugmentedSimplexCategory.tensorHomOf φ (𝟙 ⦋n⦌)).toOrderHom
      (collapseRightOrdinal a₀ n (v, z.2 i))
  have hl0 := AugmentedSimplexCategory.inl_comp_tensorHom
    (x₁ := .of ⦋a₀⦌) (y₁ := .of ⦋a⦌) (x₂ := .of ⦋0⦌) (y₂ := .of ⦋0⦌) φ (𝟙 ⦋0⦌)
  have hr0 := AugmentedSimplexCategory.inr_comp_tensorHom
    (x₁ := .of ⦋a₀⦌) (y₁ := .of ⦋a⦌) (x₂ := .of ⦋0⦌) (y₂ := .of ⦋0⦌) φ (𝟙 ⦋0⦌)
  have hln := AugmentedSimplexCategory.inl_comp_tensorHom
    (x₁ := .of ⦋a₀⦌) (y₁ := .of ⦋a⦌) (x₂ := .of ⦋n⦌) (y₂ := .of ⦋n⦌) φ (𝟙 ⦋n⦌)
  have hrn := AugmentedSimplexCategory.inr_comp_tensorHom
    (x₁ := .of ⦋a₀⦌) (y₁ := .of ⦋a⦌) (x₂ := .of ⦋n⦌) (y₂ := .of ⦋n⦌) φ (𝟙 ⦋n⦌)
  by_cases hv : v.val ≤ a₀
  · let j : Fin (a₀ + 1) := ⟨v.val, by omega⟩
    have hvj : v = (AugmentedSimplexCategory.inl' ⦋a₀⦌ ⦋0⦌).toOrderHom j := by
      apply Fin.ext
      rw [AugmentedSimplexCategory.inl'_eval]
      rfl
    have hmap : (AugmentedSimplexCategory.tensorHomOf φ (𝟙 ⦋0⦌)).toOrderHom v =
        (AugmentedSimplexCategory.inl' ⦋a⦌ ⦋0⦌).toOrderHom (φ.toOrderHom j) := by
      rw [hvj]
      exact congrArg (fun α ↦ α.toOrderHom j) hl0
    have hmapval : ((AugmentedSimplexCategory.tensorHomOf φ (𝟙 ⦋0⦌)).toOrderHom v).val =
        (φ.toOrderHom j).val := by
      rw [hmap, AugmentedSimplexCategory.inl'_eval]
      rfl
    have hle : ((AugmentedSimplexCategory.tensorHomOf φ (𝟙 ⦋0⦌)).toOrderHom v).val ≤ a := by
      rw [hmapval]; exact Nat.le_of_lt_succ (φ.toOrderHom j).isLt
    simp only [collapseRightOrdinal, OrderHom.coe_mk, dite_eq_left hv, dite_eq_left hle]
    have hidx : (⟨((AugmentedSimplexCategory.tensorHomOf φ (𝟙 ⦋0⦌)).toOrderHom v).val,
        by dsimp only [SimplexCategory.len_mk]; omega⟩ : Fin (a + 1)) = φ.toOrderHom j := by
      apply Fin.ext
      exact hmapval
    rw [hidx]
    exact (congrArg (fun α ↦ α.toOrderHom j) hln).symm
  · have hv1 : v = (AugmentedSimplexCategory.inr' ⦋a₀⦌ ⦋0⦌).toOrderHom 0 := by
      apply Fin.ext
      rw [AugmentedSimplexCategory.inr'_eval]
      simp only [Fin.val_cast, Fin.val_natAdd]
      have := v.isLt
      omega
    have hmap : (AugmentedSimplexCategory.tensorHomOf φ (𝟙 ⦋0⦌)).toOrderHom v =
        (AugmentedSimplexCategory.inr' ⦋a⦌ ⦋0⦌).toOrderHom 0 := by
      rw [hv1]
      exact congrArg (fun α ↦ α.toOrderHom 0) hr0
    have hmapval : ((AugmentedSimplexCategory.tensorHomOf φ (𝟙 ⦋0⦌)).toOrderHom v).val = a + 1 := by
      rw [hmap, AugmentedSimplexCategory.inr'_eval]
      simp only [Fin.val_cast, Fin.val_natAdd]
      omega
    have hmapgt : ¬ ((AugmentedSimplexCategory.tensorHomOf φ (𝟙 ⦋0⦌)).toOrderHom v).val ≤ a := by
      rw [hmapval]; omega
    simp only [collapseRightOrdinal, OrderHom.coe_mk]
    rw [dite_eq_right hv, dite_eq_right hmapgt]
    exact (congrArg (fun α ↦ α.toOrderHom (z.2 i)) hrn).symm

/-- Universal property of `simplicialUndercategoryFiber u (SSet.const b)` on standard simplices:
an `n`-simplex is a map `A ⋆ Δ[n] ⟶ Y` restricting to `u` on `A` and `const b` on `Δ[n]`. -/
private def underFiberSimplexMap {A Y : SSet.{u}} (u : A ⟶ Y) (b : Y _⦋0⦌) (n : ℕ)
    (s : (simplicialUndercategoryFiber u (SSet.const b)) _⦋n⦌) :
    { f : simplicialJoin A (Δ[n] : SSet.{u}) ⟶ Y //
      simplicialJoinInl A Δ[n] ≫ f = u ∧
      simplicialJoinInr A Δ[n] ≫ f = SSet.const b } := by
  let g : (Δ[n] : SSet.{u}) ⟶ simplicialUndercategoryFiber u (SSet.const b) :=
    SSet.yonedaEquiv.symm s
  let t : (LeanFormalizations.Quasicategories.joinExtensions u) _⦋n⦌ :=
    SSet.yonedaEquiv (g ≫ (simplicialUndercategoryFiberIsoShared u (SSet.const b)).hom ≫
      pullback.fst (joinExtensionsProjection u) (SSet.const b))
  refine ⟨t.right, t.w, ?_⟩
  have hproj : simplicialJoinInr A Δ[n] ≫ t.right =
      SSet.yonedaEquiv.symm ((joinExtensionsProjection u).app (op ⦋n⦌) t) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [hproj]
  have hp : SSet.yonedaEquiv.symm ((joinExtensionsProjection u).app (op ⦋n⦌) t) =
      g ≫ (simplicialUndercategoryFiberIsoShared u (SSet.const b)).hom ≫
        pullback.fst (joinExtensionsProjection u) (SSet.const b) ≫
          joinExtensionsProjection u := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, ← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp,
      Category.assoc]
  rw [hp, pullback.condition, ← Category.assoc, ← Category.assoc, SSet.comp_const]

private theorem underFiberSimplexMap_natural {A Y : SSet.{u}} (u : A ⟶ Y) (b : Y _⦋0⦌)
    {m n : ℕ} (k : ⦋m⦌ ⟶ ⦋n⦌) (s : (simplicialUndercategoryFiber u (SSet.const b)) _⦋n⦌) :
    (underFiberSimplexMap u b m ((simplicialUndercategoryFiber u (SSet.const b)).map k.op s)).val =
      simplicialJoinBifunctor.map (𝟙 A ×ₘ stdSimplex.map k) ≫ (underFiberSimplexMap u b n s).val := by
  dsimp only [underFiberSimplexMap]
  have h1 : SSet.yonedaEquiv.symm ((simplicialUndercategoryFiber u (SSet.const b)).map k.op s) =
      stdSimplex.map k ≫ SSet.yonedaEquiv.symm s :=
    (SSet.yonedaEquiv_symm_naturality_left k s).symm
  rw [h1, Category.assoc, ← SSet.yonedaEquiv_naturality k]
  rfl

/-- Natural comparison from strict undercategory fiber `Y_{u/} ×_Y {b}` to `joinCylinderFiber u b`. -/
private def underFiberToJoinCylinder {Y : SSet.{u}} {a : ℕ} (u : (Δ[a] : SSet.{u}) ⟶ Y)
    (b : Y _⦋0⦌) :
    simplicialUndercategoryFiber u (SSet.const b) ⟶
      joinCylinderFiber u (SSet.const b : (Δ[0] : SSet.{u}) ⟶ Y) where
  app d := ↾fun s ↦
    let f := underFiberSimplexMap u b d.unop.len s
    SSet.yonedaEquiv ((joinCylinderFiberHomEquiv u (SSet.const b) (stdSimplex.obj d.unop)).symm
      ⟨collapseRight a d.unop.len ≫ f.val,
        by rw [← Category.assoc, collapseRight_inl, Category.assoc, f.property.1],
        by rw [← Category.assoc, collapseRight_inr, Category.assoc, f.property.2,
            SSet.comp_const, SSet.comp_const]⟩)
  naturality d e k := by
    obtain ⟨⟨n⟩⟩ := d
    obtain ⟨⟨m⟩⟩ := e
    obtain ⟨k⟩ := k
    let k' : ⦋m⦌ ⟶ ⦋n⦌ := k
    apply ConcreteCategory.hom_ext
    intro s
    change SSet.yonedaEquiv _ =
      (joinCylinderFiber u (SSet.const b)).map k'.op (SSet.yonedaEquiv _)
    rw [SSet.yonedaEquiv_naturality]
    congr 1
    apply joinCylinderFiber_hom_ext
    rw [joinCylinderFiberHomEquiv_naturality]
    simp only [Equiv.apply_symm_apply]
    change collapseRight a m ≫
        (underFiberSimplexMap u b m
          ((simplicialUndercategoryFiber u (SSet.const b)).map k'.op s)).val = _
    rw [underFiberSimplexMap_natural u b k' s, ← Category.assoc,
      ← collapseRight_natural_right k', Category.assoc]

private theorem underFiberToJoinCylinder_val {Y : SSet.{u}} {a n : ℕ}
    (u : (Δ[a] : SSet.{u}) ⟶ Y) (b : Y _⦋0⦌)
    (g : (Δ[n] : SSet.{u}) ⟶ simplicialUndercategoryFiber u (SSet.const b)) :
    (joinCylinderFiberHomEquiv u (SSet.const b) Δ[n] (g ≫ underFiberToJoinCylinder u b)).val =
      collapseRight a n ≫ (underFiberSimplexMap u b n (SSet.yonedaEquiv g)).val := by
  have h : g ≫ underFiberToJoinCylinder u b =
      SSet.yonedaEquiv.symm ((underFiberToJoinCylinder u b).app (op ⦋n⦌) (SSet.yonedaEquiv g)) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [h]
  change (joinCylinderFiberHomEquiv u (SSet.const b) Δ[n]
    (SSet.yonedaEquiv.symm (SSet.yonedaEquiv _))).val = _
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

private theorem underFiberToJoinCylinder_natural {Y : SSet.{u}} {a₀ a : ℕ}
    (φ : ⦋a₀⦌ ⟶ ⦋a⦌) (u : (Δ[a] : SSet.{u}) ⟶ Y) (b : Y _⦋0⦌) :
    simplicialUndercategoryFiberRestrict u (stdSimplex.map φ) (SSet.const b) ≫
        underFiberToJoinCylinder (stdSimplex.map φ ≫ u) b =
      underFiberToJoinCylinder u b ≫
        joinCylinderFiberRestrictLeft (stdSimplex.map φ) u (SSet.const b) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro s
  let g : (Δ[n] : SSet.{u}) ⟶ simplicialUndercategoryFiber u (SSet.const b) :=
    SSet.yonedaEquiv.symm s
  have h : g ≫ simplicialUndercategoryFiberRestrict u (stdSimplex.map φ) (SSet.const b) ≫
      underFiberToJoinCylinder (stdSimplex.map φ ≫ u) b =
    g ≫ underFiberToJoinCylinder u b ≫
      joinCylinderFiberRestrictLeft (stdSimplex.map φ) u (SSet.const b) := by
    apply joinCylinderFiber_hom_ext
    have hResVal : (underFiberSimplexMap (stdSimplex.map φ ≫ u) b n
        (SSet.yonedaEquiv (g ≫ simplicialUndercategoryFiberRestrict u (stdSimplex.map φ)
          (SSet.const b)))).val =
      simplicialJoinBifunctor.map (stdSimplex.map φ ×ₘ 𝟙 Δ[n]) ≫
        (underFiberSimplexMap u b n (SSet.yonedaEquiv g)).val := by
      dsimp only [underFiberSimplexMap]
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      have hr : simplicialUndercategoryFiberRestrict u (stdSimplex.map φ) (SSet.const b) ≫
          (simplicialUndercategoryFiberIsoShared (stdSimplex.map φ ≫ u) (SSet.const b)).hom =
          (simplicialUndercategoryFiberIsoShared u (SSet.const b)).hom ≫
            LeanFormalizations.Quasicategories.coconeFiberRestrictTo (stdSimplex.map φ) rfl b :=
        (simplicialUndercategoryFiberIsoShared_restrict u (stdSimplex.map φ) rfl b).symm
      have hcomp : (g ≫ simplicialUndercategoryFiberRestrict u (stdSimplex.map φ) (SSet.const b)) ≫
          (simplicialUndercategoryFiberIsoShared (stdSimplex.map φ ≫ u) (SSet.const b)).hom ≫
            pullback.fst (joinExtensionsProjection (stdSimplex.map φ ≫ u)) (SSet.const b) =
          (g ≫ (simplicialUndercategoryFiberIsoShared u (SSet.const b)).hom ≫
            pullback.fst (joinExtensionsProjection u) (SSet.const b)) ≫
            LeanFormalizations.Quasicategories.joinExtensionsRestrict (stdSimplex.map φ) u := by
        rw [Category.assoc, reassoc_of% hr,
          LeanFormalizations.Quasicategories.coconeFiberRestrictTo_fst,
          Category.assoc, Category.assoc]
        rfl
      rw [hcomp, SSet.yonedaEquiv_comp]
      rfl
    calc
      (joinCylinderFiberHomEquiv (stdSimplex.map φ ≫ u) (SSet.const b) Δ[n]
          (g ≫ simplicialUndercategoryFiberRestrict u (stdSimplex.map φ) (SSet.const b) ≫
            underFiberToJoinCylinder (stdSimplex.map φ ≫ u) b)).val
        = (joinCylinderFiberHomEquiv (stdSimplex.map φ ≫ u) (SSet.const b) Δ[n]
            ((g ≫ simplicialUndercategoryFiberRestrict u (stdSimplex.map φ) (SSet.const b)) ≫
              underFiberToJoinCylinder (stdSimplex.map φ ≫ u) b)).val := by
            rw [Category.assoc]
      _ = collapseRight a₀ n ≫ simplicialJoinBifunctor.map (stdSimplex.map φ ×ₘ 𝟙 Δ[n]) ≫
            (underFiberSimplexMap u b n (SSet.yonedaEquiv g)).val := by
            rw [underFiberToJoinCylinder_val, hResVal]
      _ = (simplicialJoinBifunctor.map (stdSimplex.map φ ×ₘ 𝟙 (Δ[0] : SSet.{u})) ▷ Δ[n]) ≫
            collapseRight a n ≫ (underFiberSimplexMap u b n (SSet.yonedaEquiv g)).val := by
            rw [← Category.assoc, ← collapseRight_natural_left φ, Category.assoc]
      _ = (joinCylinderFiberHomEquiv (stdSimplex.map φ ≫ u) (SSet.const b) Δ[n]
            (g ≫ underFiberToJoinCylinder u b ≫
              joinCylinderFiberRestrictLeft (stdSimplex.map φ) u (SSet.const b))).val := by
            rw [← Category.assoc g, joinCylinderFiberHomEquiv_restrictLeft,
              underFiberToJoinCylinder_val]
  simpa only [g, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using congrArg SSet.yonedaEquiv h

private theorem collapseRight_zero_eq_prefix (n : ℕ) :
    ((simplicialJoinStdIso.{u} 0 0).inv ▷ Δ[n]) ≫ collapseRight 0 n =
      cylinderToPrefixPointJoin n := by
  apply (cancel_mono (simplicialJoinStdIso 0 n).hom).1
  have hIso : IsIso (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u})) := by
    refine ⟨⟨CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from Δ[n]) (𝟙 _), ?_, ?_⟩⟩
    · apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id, Category.id_comp]
    · rw [CartesianMonoidalCategory.lift_snd]
  let c : (Δ[1] : SSet.{u}) ⊗ Δ[n] ⟶ simplicialJoin Δ[0] Δ[n] :=
    cylinderToPrefixPointJoin n
  change (((simplicialJoinStdIso.{u} 0 0).inv ▷ Δ[n]) ≫ collapseRight 0 n) ≫
      (simplicialJoinStdIso 0 n).hom =
    c ≫ (simplicialJoinStdIso 0 n).hom
  apply cylinder_stdSimplex_hom_ext
  · apply (cancel_epi (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}))).1
    have h0 : leftCylinderEndpoint 0 (Δ[n] : SSet.{u}) ≫ c =
        stdSimplex.isTerminalObj₀.from Δ[n] ≫ simplicialJoinInl Δ[0] Δ[n] :=
      (cylinderToPrefixPointJoin_endpoints n).1
    calc
      CartesianMonoidalCategory.snd Δ[0] Δ[n] ≫ leftCylinderEndpoint 0 Δ[n] ≫
          (((simplicialJoinStdIso 0 0).inv ▷ Δ[n]) ≫ collapseRight 0 n) ≫
            (simplicialJoinStdIso 0 n).hom
        = (simplicialJoinInl Δ[0] Δ[0] ▷ Δ[n]) ≫ ((simplicialJoinStdIso 0 0).hom ▷ Δ[n]) ≫
            ((simplicialJoinStdIso 0 0).inv ▷ Δ[n]) ≫ collapseRight 0 n ≫
              (simplicialJoinStdIso 0 n).hom := by
            rw [← Category.assoc, ← leftCylinderEndpoint_eq_comp_joinStd 0 Δ[n]]
            simp only [Category.assoc]
      _ = CartesianMonoidalCategory.fst Δ[0] Δ[n] ≫
            simplicialJoinInl Δ[0] Δ[n] ≫ (simplicialJoinStdIso 0 n).hom := by
            rw [← Category.assoc ((simplicialJoinStdIso 0 0).hom ▷ Δ[n]),
              ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.id_comp,
              ← Category.assoc, collapseRight_inl, Category.assoc]
      _ = CartesianMonoidalCategory.snd Δ[0] Δ[n] ≫
            leftCylinderEndpoint 0 Δ[n] ≫ c ≫ (simplicialJoinStdIso 0 n).hom := by
            rw [stdSimplex.isTerminalObj₀.hom_ext
                (CartesianMonoidalCategory.fst (Δ[0] : SSet.{u}) Δ[n])
                (CartesianMonoidalCategory.snd Δ[0] Δ[n] ≫ stdSimplex.isTerminalObj₀.from Δ[n]),
              Category.assoc, ← Category.assoc (stdSimplex.isTerminalObj₀.from Δ[n]), ← h0,
              Category.assoc]
  · apply (cancel_epi (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}))).1
    have h1 : leftCylinderEndpoint 1 (Δ[n] : SSet.{u}) ≫ c = simplicialJoinInr Δ[0] Δ[n] :=
      (cylinderToPrefixPointJoin_endpoints n).2
    calc
      CartesianMonoidalCategory.snd Δ[0] Δ[n] ≫ leftCylinderEndpoint 1 Δ[n] ≫
          (((simplicialJoinStdIso 0 0).inv ▷ Δ[n]) ≫ collapseRight 0 n) ≫
            (simplicialJoinStdIso 0 n).hom
        = (simplicialJoinInr Δ[0] Δ[0] ▷ Δ[n]) ≫ ((simplicialJoinStdIso 0 0).hom ▷ Δ[n]) ≫
            ((simplicialJoinStdIso 0 0).inv ▷ Δ[n]) ≫ collapseRight 0 n ≫
              (simplicialJoinStdIso 0 n).hom := by
            rw [← Category.assoc, ← leftCylinderEndpoint_eq_comp_joinStd 1 Δ[n]]
            simp only [Category.assoc]
      _ = CartesianMonoidalCategory.snd Δ[0] Δ[n] ≫
            simplicialJoinInr Δ[0] Δ[n] ≫ (simplicialJoinStdIso 0 n).hom := by
            rw [← Category.assoc ((simplicialJoinStdIso 0 0).hom ▷ Δ[n]),
              ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.id_comp,
              ← Category.assoc, collapseRight_inr, Category.assoc]
      _ = CartesianMonoidalCategory.snd Δ[0] Δ[n] ≫
            leftCylinderEndpoint 1 Δ[n] ≫ c ≫ (simplicialJoinStdIso 0 n).hom := by
            rw [← h1, Category.assoc]

private theorem underFiberToJoinCylinder_point_comp_iso {Y : SSet.{u}} (x b : Y _⦋0⦌) :
    underFiberToJoinCylinder (SSet.const x) b ≫ (joinCylinderPointIso x b).hom =
      (simplicialUndercategoryFiberIsoShared (SSet.const x) (SSet.const b)).hom ≫
        leftMappingSpaceToCylinderFiber x b := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro s
  let g : (Δ[n] : SSet.{u}) ⟶ simplicialUndercategoryFiber (SSet.const x) (SSet.const b) :=
    SSet.yonedaEquiv.symm s
  have h : g ≫ underFiberToJoinCylinder (SSet.const x) b ≫ (joinCylinderPointIso x b).hom =
      g ≫ (simplicialUndercategoryFiberIsoShared (SSet.const x) (SSet.const b)).hom ≫
        leftMappingSpaceToCylinderFiber x b := by
    apply (cylinderMappingFiberHomEquiv x b).injective
    apply Subtype.ext
    rw [← Category.assoc, joinCylinderPointIso_hom_val, underFiberToJoinCylinder_val,
      ← Category.assoc, collapseRight_zero_eq_prefix]
    let g' : (Δ[n] : SSet.{u}) ⟶ leftMappingSpace x b :=
      g ≫ (simplicialUndercategoryFiberIsoShared (SSet.const x) (SSet.const b)).hom
    have hRHS : (cylinderMappingFiberHomEquiv x b
          (g ≫ (simplicialUndercategoryFiberIsoShared (SSet.const x) (SSet.const b)).hom ≫
            leftMappingSpaceToCylinderFiber x b)).val =
        cylinderToPrefixPointJoin n ≫
          (LeanFormalizations.Quasicategories.leftMappingSpaceHomEquiv Δ[n] x b g').val := by
      change (cylinderMappingFiberHomEquiv x b (g' ≫ leftMappingSpaceToCylinderFiber x b)).val = _
      exact leftMappingSpaceToCylinderFiber_computation x b g'
    rw [hRHS, LeanFormalizations.Quasicategories.leftMappingSpaceHomEquiv_standard_val]
    congr 1
    dsimp only [underFiberSimplexMap, g']
    rw [Equiv.symm_apply_apply]
    have hEq : g ≫ (simplicialUndercategoryFiberIsoShared (SSet.const x) (SSet.const b)).hom ≫
        pullback.fst (joinExtensionsProjection (SSet.const x)) (SSet.const b) =
      (g ≫ (simplicialUndercategoryFiberIsoShared (SSet.const x) (SSet.const b)).hom) ≫
        pullback.fst (joinExtensionsProjection (SSet.const x)) (SSet.const b) :=
      (Category.assoc _ _ _).symm
    exact congrArg (fun k : (Δ[n] : SSet.{u}) ⟶
        LeanFormalizations.Quasicategories.joinExtensions (SSet.const x) ↦
      (SSet.yonedaEquiv k).right) hEq
  simpa only [g, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using congrArg SSet.yonedaEquiv h

private theorem hasSimplicialHomotopyInverse_underFiberToJoinCylinder_edge {Y : SSet.{u}}
    [Y.Quasicategory] (u : (Δ[1] : SSet.{u}) ⟶ Y) (b : Y _⦋0⦌) :
    HasSimplicialHomotopyInverse (underFiberToJoinCylinder u b) := by
  let x₁ : Y _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ u)
  have hx₁ : stdSimplex.δ (0 : Fin 2) ≫ u = SSet.const x₁ := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have : (simplicialUndercategoryFiber u (SSet.const b)).KanComplex :=
    kanComplex_simplicialUndercategoryFiber u (SSet.const b)
  have : (simplicialUndercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ u) (SSet.const b)).KanComplex :=
    kanComplex_simplicialUndercategoryFiber _ (SSet.const b)
  have : (joinCylinderFiber (stdSimplex.δ (0 : Fin 2) ≫ u)
      (SSet.const b : (Δ[0] : SSet.{u}) ⟶ Y)).KanComplex := by
    rw [hx₁]; exact kanComplex_joinCylinderPoint x₁ b
  have hRight : IsRightAnodyne (stdSimplex.δ.{u} (0 : Fin 2)) := by
    have h := isRightAnodyne_const_stdSimplex_last.{u} 1
    have hEq : (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
        stdSimplex.δ (0 : Fin 2) := by
      apply SSet.yonedaEquiv.injective
      ext i
      fin_cases i
      rfl
    rwa [hEq] at h
  have hLeftTriv : trivialKanFibrations
      (joinCylinderFiberRestrictLeft (stdSimplex.δ (0 : Fin 2)) u
        (SSet.const b : (Δ[0] : SSet.{u}) ⟶ Y)) :=
    trivialKanFibrations_joinCylinderFiberRestrictLeft (stdSimplex.δ 0) hRight u (SSet.const b)
  have : (joinCylinderFiber u (SSet.const b : (Δ[0] : SSet.{u}) ⟶ Y)).KanComplex :=
    kanComplex_of_trivialKanFibrations hLeftTriv
  have hUnderTriv : trivialKanFibrations
      (simplicialUndercategoryFiberRestrict u (stdSimplex.δ (0 : Fin 2)) (SSet.const b)) :=
    trivialKanFibrations_simplicialUndercategoryFiberRestrict u (stdSimplex.δ 0) hRight
      (SSet.const b)
  have hBot : HasSimplicialHomotopyInverse
      (underFiberToJoinCylinder (stdSimplex.δ (0 : Fin 2) ≫ u) b) := by
    rw [hx₁]
    have : (leftMappingSpace x₁ b).KanComplex := leftMappingSpace_kanComplex x₁ b
    have : (cylinderMappingFiber x₁ b).KanComplex := cylinderMappingFiber_kanComplex x₁ b
    have : (simplicialUndercategoryFiber (SSet.const x₁ : (Δ[0] : SSet.{u}) ⟶ Y) (SSet.const b)).KanComplex :=
      kanComplex_simplicialUndercategoryFiber (SSet.const x₁ : (Δ[0] : SSet.{u}) ⟶ Y) (SSet.const b)
    have : (joinCylinderFiber (SSet.const x₁ : (Δ[0] : SSet.{u}) ⟶ Y)
        (SSet.const b : (Δ[0] : SSet.{u}) ⟶ Y)).KanComplex :=
      kanComplex_joinCylinderPoint x₁ b
    let iso₁ : simplicialUndercategoryFiber (SSet.const x₁ : (Δ[0] : SSet.{u}) ⟶ Y) (SSet.const b) ≅
        leftMappingSpace x₁ b :=
      simplicialUndercategoryFiberIsoShared (SSet.const x₁) (SSet.const b)
    exact hasSimplicialHomotopyInverse_of_iso_square _ _
      iso₁.inv
      (joinCylinderPointIso x₁ b).inv
      (by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        exact (underFiberToJoinCylinder_point_comp_iso x₁ b).symm)
      (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber x₁ b)
  exact (hasSimplicialHomotopyInverse_iff_of_square
    (hasSimplicialHomotopyInverse_of_trivialKanFibrations hUnderTriv)
    (hasSimplicialHomotopyInverse_of_trivialKanFibrations hLeftTriv)
    (underFiberToJoinCylinder_natural (SimplexCategory.δ (0 : Fin 2)) u b).symm).2 hBot

private theorem hasSimplicialHomotopyInverse_joinCylinderRestrictLeft_iff_under {Y : SSet.{u}}
    [Y.Quasicategory] (u : (Δ[1] : SSet.{u}) ⟶ Y) (b : Y _⦋0⦌) :
    HasSimplicialHomotopyInverse
        (joinCylinderFiberRestrictLeft (stdSimplex.δ (1 : Fin 2)) u
          (SSet.const b : (Δ[0] : SSet.{u}) ⟶ Y)) ↔
      HasSimplicialHomotopyInverse
        (simplicialUndercategoryFiberRestrict u (stdSimplex.δ (1 : Fin 2)) (SSet.const b)) := by
  let x₀ : Y _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ u)
  let x₁ : Y _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ u)
  have hx₀ : stdSimplex.δ (1 : Fin 2) ≫ u = SSet.const x₀ := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hx₁ : stdSimplex.δ (0 : Fin 2) ≫ u = SSet.const x₁ := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have : (simplicialUndercategoryFiber u (SSet.const b)).KanComplex :=
    kanComplex_simplicialUndercategoryFiber u (SSet.const b)
  have : (simplicialUndercategoryFiber (stdSimplex.δ (1 : Fin 2) ≫ u) (SSet.const b)).KanComplex :=
    kanComplex_simplicialUndercategoryFiber _ (SSet.const b)
  have : (joinCylinderFiber (stdSimplex.δ (1 : Fin 2) ≫ u)
      (SSet.const b : (Δ[0] : SSet.{u}) ⟶ Y)).KanComplex := by
    rw [hx₀]; exact kanComplex_joinCylinderPoint x₀ b
  have hRight : IsRightAnodyne (stdSimplex.δ.{u} (0 : Fin 2)) := by
    have h := isRightAnodyne_const_stdSimplex_last.{u} 1
    have hEq : (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
        stdSimplex.δ (0 : Fin 2) := by
      apply SSet.yonedaEquiv.injective
      ext i
      fin_cases i
      rfl
    rwa [hEq] at h
  have : (joinCylinderFiber (stdSimplex.δ (0 : Fin 2) ≫ u)
      (SSet.const b : (Δ[0] : SSet.{u}) ⟶ Y)).KanComplex := by
    rw [hx₁]; exact kanComplex_joinCylinderPoint x₁ b
  have : (joinCylinderFiber u (SSet.const b : (Δ[0] : SSet.{u}) ⟶ Y)).KanComplex :=
    kanComplex_of_trivialKanFibrations
      (trivialKanFibrations_joinCylinderFiberRestrictLeft (stdSimplex.δ 0) hRight u (SSet.const b))
  have hBot : HasSimplicialHomotopyInverse
      (underFiberToJoinCylinder (stdSimplex.δ (1 : Fin 2) ≫ u) b) := by
    rw [hx₀]
    have : (leftMappingSpace x₀ b).KanComplex := leftMappingSpace_kanComplex x₀ b
    have : (cylinderMappingFiber x₀ b).KanComplex := cylinderMappingFiber_kanComplex x₀ b
    have : (simplicialUndercategoryFiber (SSet.const x₀ : (Δ[0] : SSet.{u}) ⟶ Y) (SSet.const b)).KanComplex :=
      kanComplex_simplicialUndercategoryFiber (SSet.const x₀ : (Δ[0] : SSet.{u}) ⟶ Y) (SSet.const b)
    have : (joinCylinderFiber (SSet.const x₀ : (Δ[0] : SSet.{u}) ⟶ Y)
        (SSet.const b : (Δ[0] : SSet.{u}) ⟶ Y)).KanComplex :=
      kanComplex_joinCylinderPoint x₀ b
    let iso₀ : simplicialUndercategoryFiber (SSet.const x₀ : (Δ[0] : SSet.{u}) ⟶ Y) (SSet.const b) ≅
        leftMappingSpace x₀ b :=
      simplicialUndercategoryFiberIsoShared (SSet.const x₀) (SSet.const b)
    exact hasSimplicialHomotopyInverse_of_iso_square _ _
      iso₀.inv
      (joinCylinderPointIso x₀ b).inv
      (by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        exact (underFiberToJoinCylinder_point_comp_iso x₀ b).symm)
      (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber x₀ b)
  exact (hasSimplicialHomotopyInverse_iff_of_square
    (hasSimplicialHomotopyInverse_underFiberToJoinCylinder_edge u b) hBot
    (underFiberToJoinCylinder_natural (SimplexCategory.δ (1 : Fin 2)) u b)).symm

/-! #### Opposite duality between undercategory restriction and `cartesianEdgeFiberSquareTop` -/

private def underToOverOpIso {Y : SSet.{u}} {m : ℕ} (u : (Δ[m] : SSet.{u}) ⟶ Y)
    {uOp : (Δ[m] : SSet.{u}) ⟶ Y.op} (hu : (stdSimplex.opIso ⦋m⦌).inv ≫ opFunctor.map u = uOp)
    (b : Y _⦋0⦌) :
    (simplicialUndercategoryFiber u (SSet.const b)).op ≅
      simplicialOvercategoryFiber uOp (SSet.const (SSet.opObjEquiv.symm b)) := by
  let k := (stdSimplex.opIso.{u} ⦋m⦌).inv
  have : IsIso (leftJoinExtensionsRestrict k (opFunctor.map u)) :=
    LeanFormalizations.Quasicategories.isIso_leftJoinExtensionsRestrict k (opFunctor.map u)
  let eSlice : (simplicialUndercategory u).op ≅ simplicialOvercategory uOp :=
    (opFunctor.mapIso (simplicialUndercategoryIsoShared u)) ≪≫
      joinExtensionsOpIso u ≪≫
      asIso (leftJoinExtensionsRestrict k (opFunctor.map u)) ≪≫
      eqToIso (congrArg leftJoinExtensions hu) ≪≫
      (simplicialOvercategoryIsoShared uOp).symm
  have hProj : eSlice.hom ≫ simplicialOvercategoryProjection uOp =
      opFunctor.map (simplicialUndercategoryProjection u) := by
    simp only [eSlice, Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Iso.symm_hom, eqToIso.hom,
      Category.assoc]
    rw [← simplicialOvercategoryIsoShared_projection uOp, Iso.inv_hom_id_assoc,
      leftJoinExtensions_transport_projection hu, leftJoinExtensionsRestrict_projection,
      joinExtensionsOpIso_projection, ← Functor.map_comp, simplicialUndercategoryIsoShared_projection]
  exact (isPullback_oppositeVertexFiber (simplicialUndercategoryProjection u) b
    (simplicialOvercategoryProjection uOp) eSlice hProj).isoPullback

private theorem opEdgeMap_delta_zero_eq {Y : SSet.{u}} (u : (Δ[1] : SSet.{u}) ⟶ Y) :
    (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ (1 : Fin 2) ≫ u) =
      stdSimplex.δ (0 : Fin 2) ≫ opEdgeMap u := by
  have hrev : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)) =
      SimplexCategory.δ (1 : Fin 2) := by decide
  rw [opEdgeMap, ← Category.assoc, Functor.map_comp, ← Category.assoc]
  congr 1
  have h := (stdSimplex_opIso_inv_naturality.{u} (SimplexCategory.δ (0 : Fin 2))).symm
  rwa [hrev] at h

private theorem leftJoinExtensions_eqToHom_app_right {A Y : SSet.{u}} {u₁ u₂ : A ⟶ Y}
    (h : u₁ = u₂) (d : SimplexCategoryᵒᵖ) (z : (leftJoinExtensions u₁).obj d) :
    ((eqToHom (congrArg leftJoinExtensions h)).app d z).right = z.right := by
  subst h; rfl

private theorem opEdgeMap_def {Y : SSet.{u}} (u : (Δ[1] : SSet.{u}) ⟶ Y) :
    (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map u = opEdgeMap u := rfl

private theorem underToOverOpIso_natural_delta_one {Y : SSet.{u}}
    (u : (Δ[1] : SSet.{u}) ⟶ Y) (b : Y _⦋0⦌) :
    opFunctor.map (simplicialUndercategoryFiberRestrict u (stdSimplex.δ (1 : Fin 2)) (SSet.const b)) ≫
        (underToOverOpIso (stdSimplex.δ (1 : Fin 2) ≫ u) (opEdgeMap_delta_zero_eq u) b).hom =
      (underToOverOpIso u (opEdgeMap_def u) b).hom ≫
        cartesianEdgeFiberSquareTop (opEdgeMap u) (SSet.const (SSet.opObjEquiv.symm b)) := by
  apply pullback.hom_ext
  · simp only [Category.assoc]
    have hL : (underToOverOpIso (stdSimplex.δ (1 : Fin 2) ≫ u) (opEdgeMap_delta_zero_eq u) b).hom ≫
        pullback.fst (simplicialOvercategoryProjection (stdSimplex.δ (0 : Fin 2) ≫ opEdgeMap u))
          (SSet.const (SSet.opObjEquiv.symm b)) =
        opFunctor.map (pullback.fst (simplicialUndercategoryProjection (stdSimplex.δ (1 : Fin 2) ≫ u))
          (SSet.const b) ≫
          (simplicialUndercategoryIsoShared (stdSimplex.δ (1 : Fin 2) ≫ u)).hom) ≫
          (joinExtensionsOpIso (stdSimplex.δ (1 : Fin 2) ≫ u)).hom ≫
          leftJoinExtensionsRestrict (stdSimplex.opIso ⦋0⦌).inv
            (opFunctor.map (stdSimplex.δ (1 : Fin 2) ≫ u)) ≫
          eqToHom (congrArg leftJoinExtensions (opEdgeMap_delta_zero_eq u)) ≫
          (simplicialOvercategoryIsoShared (stdSimplex.δ (0 : Fin 2) ≫ opEdgeMap u)).inv := by
      unfold underToOverOpIso
      rw [IsPullback.isoPullback_hom_fst]
      simp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom, eqToIso.hom, Iso.symm_hom,
        Functor.map_comp, Category.assoc]
    have hR : (underToOverOpIso u (opEdgeMap_def u) b).hom ≫
        pullback.fst (simplicialOvercategoryProjection (opEdgeMap u))
          (SSet.const (SSet.opObjEquiv.symm b)) =
        opFunctor.map (pullback.fst (simplicialUndercategoryProjection u) (SSet.const b) ≫
          (simplicialUndercategoryIsoShared u).hom) ≫
          (joinExtensionsOpIso u).hom ≫
          leftJoinExtensionsRestrict (stdSimplex.opIso ⦋1⦌).inv (opFunctor.map u) ≫
          eqToHom (congrArg leftJoinExtensions (opEdgeMap_def u)) ≫
          (simplicialOvercategoryIsoShared (opEdgeMap u)).inv := by
      unfold underToOverOpIso
      rw [IsPullback.isoPullback_hom_fst]
      simp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom, eqToIso.hom, Iso.symm_hom,
        Functor.map_comp, Category.assoc]
    rw [hL, ← Functor.map_comp_assoc]
    have hRes : simplicialUndercategoryFiberRestrict u (stdSimplex.δ (1 : Fin 2)) (SSet.const b) ≫
        pullback.fst (simplicialUndercategoryProjection (stdSimplex.δ (1 : Fin 2) ≫ u)) (SSet.const b) ≫
        (simplicialUndercategoryIsoShared (stdSimplex.δ (1 : Fin 2) ≫ u)).hom =
      (pullback.fst (simplicialUndercategoryProjection u) (SSet.const b) ≫
        (simplicialUndercategoryIsoShared u).hom) ≫
        LeanFormalizations.Quasicategories.joinExtensionsRestrict (stdSimplex.δ (1 : Fin 2)) u := by
      rw [← simplicialUndercategoryFiberIsoShared_fst, ← Category.assoc,
        ← simplicialUndercategoryFiberIsoShared_restrict u (stdSimplex.δ (1 : Fin 2)) rfl b,
        Category.assoc, LeanFormalizations.Quasicategories.coconeFiberRestrictTo_fst,
        simplicialUndercategoryFiberIsoShared_fst_assoc, Category.assoc]
      rfl
    rw [hRes, Functor.map_comp, Category.assoc]
    apply (cancel_mono (simplicialOvercategoryIsoShared
      (stdSimplex.δ (0 : Fin 2) ≫ opEdgeMap u)).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [simplicialOvercategoryFiberRestrict_fst_assoc, simplicialOvercategoryRestrict_isoShared,
      ← Category.assoc (underToOverOpIso u (opEdgeMap_def u) b).hom, hR]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% LeanFormalizations.Quasicategories.joinExtensionsOpIso_restrict]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro s
    apply Under.UnderMorphism.ext
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    rw [leftJoinExtensions_eqToHom_app_right (opEdgeMap_delta_zero_eq u)]
    change simplicialJoinBifunctor.map (𝟙 (stdSimplex.obj d.unop) ×ₘ (stdSimplex.opIso ⦋0⦌).inv) ≫
        ((eqToHom (congrArg leftJoinExtensions
          (opFunctor.map_comp (stdSimplex.δ (1 : Fin 2)) u).symm)).app d
          ((leftJoinExtensionsRestrict (opFunctor.map (stdSimplex.δ (1 : Fin 2)))
            (opFunctor.map u)).app d s)).right =
      simplicialJoinBifunctor.map (𝟙 (stdSimplex.obj d.unop) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
        ((eqToHom (congrArg leftJoinExtensions (opEdgeMap_def u))).app d
          ((leftJoinExtensionsRestrict (stdSimplex.opIso ⦋1⦌).inv
            (opFunctor.map u)).app d s)).right
    rw [leftJoinExtensions_eqToHom_app_right (opFunctor.map_comp (stdSimplex.δ (1 : Fin 2)) u).symm,
      leftJoinExtensions_eqToHom_app_right (opEdgeMap_def u)]
    let sr : simplicialJoin (stdSimplex.obj d.unop) (Δ[1] : SSet.{u}).op ⟶ Y.op := s.right
    change simplicialJoinBifunctor.map (𝟙 (stdSimplex.obj d.unop) ×ₘ (stdSimplex.opIso ⦋0⦌).inv) ≫
        simplicialJoinBifunctor.map (𝟙 (stdSimplex.obj d.unop) ×ₘ opFunctor.map (stdSimplex.δ (1 : Fin 2))) ≫
        sr =
      simplicialJoinBifunctor.map (𝟙 (stdSimplex.obj d.unop) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
        simplicialJoinBifunctor.map (𝟙 (stdSimplex.obj d.unop) ×ₘ (stdSimplex.opIso ⦋1⦌).inv) ≫
        sr
    rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      prod_comp, prod_comp, Category.id_comp]
    have hrev : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)) =
        SimplexCategory.δ (1 : Fin 2) := by decide
    have hδ : (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ.{u} (1 : Fin 2)) =
        stdSimplex.δ (0 : Fin 2) ≫ (stdSimplex.opIso ⦋1⦌).inv := by
      have h := (stdSimplex_opIso_inv_naturality.{u} (SimplexCategory.δ (0 : Fin 2))).symm
      rwa [hrev] at h
    rw [hδ]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem hasSimplicialHomotopyInverse_under_iff_overOp {Y : SSet.{u}} [Y.Quasicategory]
    (u : (Δ[1] : SSet.{u}) ⟶ Y) (b : Y _⦋0⦌) :
    HasSimplicialHomotopyInverse
        (simplicialUndercategoryFiberRestrict u (stdSimplex.δ (1 : Fin 2)) (SSet.const b)) ↔
      HasSimplicialHomotopyInverse
        (cartesianEdgeFiberSquareTop (opEdgeMap u) (SSet.const (SSet.opObjEquiv.symm b))) := by
  have : Y.op.Quasicategory := quasicategory_op
  have : (simplicialUndercategoryFiber u (SSet.const b)).KanComplex :=
    kanComplex_simplicialUndercategoryFiber u (SSet.const b)
  have : (simplicialUndercategoryFiber (stdSimplex.δ (1 : Fin 2) ≫ u) (SSet.const b)).KanComplex :=
    kanComplex_simplicialUndercategoryFiber _ (SSet.const b)
  have : (simplicialOvercategoryFiber (opEdgeMap u)
      (SSet.const (SSet.opObjEquiv.symm b))).KanComplex :=
    kanComplex_simplicialOvercategoryFiber _ _
  have : (simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ opEdgeMap u)
      (SSet.const (SSet.opObjEquiv.symm b))).KanComplex :=
    kanComplex_simplicialOvercategoryFiber _ _
  let e₁ := underToOverOpIso u (opEdgeMap_def u) b
  let e₂ := underToOverOpIso (stdSimplex.δ (1 : Fin 2) ≫ u) (opEdgeMap_delta_zero_eq u) b
  have : (simplicialUndercategoryFiber u (SSet.const b)).op.KanComplex :=
    kanComplex_of_iso e₁.hom
  have : (simplicialUndercategoryFiber (stdSimplex.δ (1 : Fin 2) ≫ u) (SSet.const b)).op.KanComplex :=
    kanComplex_of_iso e₂.hom
  rw [hasSimplicialHomotopyInverse_iff_op_map]
  have hsq : opFunctor.map
        (simplicialUndercategoryFiberRestrict u (stdSimplex.δ (1 : Fin 2)) (SSet.const b)) ≫
        e₂.hom =
      e₁.hom ≫
        cartesianEdgeFiberSquareTop (opEdgeMap u) (SSet.const (SSet.opObjEquiv.symm b)) :=
    underToOverOpIso_natural_delta_one u b
  exact ⟨fun h ↦ hasSimplicialHomotopyInverse_of_iso_square _ _ e₁.hom e₂.hom hsq h,
    fun h ↦ hasSimplicialHomotopyInverse_of_iso_square _ _ e₁.inv e₂.inv
      (by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        exact hsq.symm)
      h⟩

end JoinCylinderFiber

/-! ### HTT Lemma 5.2.2.3 over a standard simplex -/

section StdSimplexBase

private theorem stdSimplex_vertex_ext {m : ℕ} {x y : (Δ[0] : SSet.{u}) ⟶ Δ[m]}
    (h : SSet.yonedaEquiv x 0 = SSet.yonedaEquiv y 0) : x = y := by
  apply SSet.yonedaEquiv.injective
  exact stdSimplex.ext _ _ fun i ↦ by fin_cases i; exact h

private theorem yonedaEquiv_stdSimplex_map_comp {k l m : ℕ} (φ : ⦋k⦌ ⟶ ⦋l⦌)
    (c : (Δ[l] : SSet.{u}) ⟶ Δ[m]) (i : Fin (k + 1)) :
    SSet.yonedaEquiv (stdSimplex.map φ ≫ c) i = SSet.yonedaEquiv c (φ.toOrderHom i) := by
  obtain ⟨ρ, rfl⟩ : ∃ ρ : ⦋l⦌ ⟶ ⦋m⦌, stdSimplex.map ρ = c :=
    ⟨stdSimplex.fullyFaithful.preimage c, stdSimplex.fullyFaithful.map_preimage c⟩
  rw [← Functor.map_comp]
  rfl

private theorem yonedaEquiv_δ_one_comp {m : ℕ} (c : (Δ[1] : SSet.{u}) ⟶ Δ[m]) :
    SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ c) 0 = SSet.yonedaEquiv c 0 :=
  yonedaEquiv_stdSimplex_map_comp (SimplexCategory.δ 1) c 0

private theorem yonedaEquiv_δ_zero_comp {m : ℕ} (c : (Δ[1] : SSet.{u}) ⟶ Δ[m]) :
    SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ c) 0 = SSet.yonedaEquiv c 1 :=
  yonedaEquiv_stdSimplex_map_comp (SimplexCategory.δ 0) c 0

private theorem stdSimplex_δ_one_comp_δ_two :
    stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
  simpa only [CosimplicialObject.δ, Functor.map_comp] using
    congrArg stdSimplex.{u}.map (by decide :
      SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
        SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3))

private theorem isIso_of_isEmpty_zero {A B : SSet.{u}} (φ : A ⟶ B) (hA : IsEmpty (A _⦋0⦌))
    (hB : IsEmpty (B _⦋0⦌)) : IsIso φ := by
  exact isIso_of_isInitial
    (SSet.isInitialOfNotNonempty (X := A) (fun ⟨x⟩ ↦ hA.false x))
    (SSet.isInitialOfNotNonempty (X := B) (fun ⟨x⟩ ↦ hB.false x)) φ

private theorem hasSimplicialHomotopyInverse_cartesianEdgeFiberComparison_of_top
    {C D : SSet.{u}} (p : C ⟶ D) (f : (Δ[1] : SSet.{u}) ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C)
    [IsIso (cartesianEdgeFiberSquareBottom p f x)]
    (h : HasSimplicialHomotopyInverse (cartesianEdgeFiberSquareTop f x)) :
    HasSimplicialHomotopyInverse (cartesianEdgeFiberComparison p f x) := by
  have : IsIso (pullback.fst (cartesianEdgeFiberSquareRight p f x)
      (cartesianEdgeFiberSquareBottom p f x)) :=
    (IsPullback.of_hasPullback _ _).isIso_fst_of_isIso
  have := isIso_cartesianEdgeFiberPullbackComparison p f x
  let e : relativeSimplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2)) f p x ≅
      simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ f) x :=
    asIso (cartesianEdgeFiberPullbackComparison p f x ≫ pullback.fst _ _)
  have he : cartesianEdgeFiberComparison p f x = cartesianEdgeFiberSquareTop f x ≫ e.inv := by
    rw [Iso.eq_comp_inv]
    change cartesianEdgeFiberComparison p f x ≫
      (cartesianEdgeFiberPullbackComparison p f x ≫ pullback.fst _ _) = _
    rw [cartesianEdgeFiberComparison_comp_pullbackComparison_assoc, pullback.lift_fst]
  obtain ⟨g, ⟨hg₁⟩, ⟨hg₂⟩⟩ := h
  refine ⟨e.hom ≫ g, ?_, ?_⟩
  · rw [he, Category.assoc, Iso.inv_hom_id_assoc]
    exact ⟨hg₁⟩
  · rw [he]
    refine ⟨{
      h := (e.hom ▷ (Δ[1] : SSet.{u})) ≫ hg₂.h ≫ e.inv
      h₀ := by
        rw [SSet.ι₀_comp_assoc]
        have hh₀ : SSet.ι₀ ≫ hg₂.h = g ≫ cartesianEdgeFiberSquareTop f x := hg₂.h₀
        rw [← Category.assoc SSet.ι₀, hh₀]
        simp only [Category.assoc]
        rfl
      h₁ := by
        rw [SSet.ι₁_comp_assoc]
        have hh₁ : SSet.ι₁ ≫ hg₂.h = 𝟙 _ := hg₂.h₁
        rw [← Category.assoc SSet.ι₁, hh₁, Category.id_comp, Iso.hom_inv_id]
        rfl
      rel := by
        apply NatTrans.ext
        funext d
        apply ConcreteCategory.hom_ext
        rintro ⟨v, _⟩
        exact v.property.elim }⟩

/-- The 3×3 grid chase of HTT Lemma 5.2.2.3 inside a quasicategory `Y`: given edges
`eBar : x ⟶ y` and `g : y' ⟶ z`, if the three restrictions `(eBar, y') → (x, y')`,
`(y, g) → (y, z)`, and `(x, g) → (x, z)` are homotopy equivalences, then so is
`(eBar, z) → (x, z)`. -/
private theorem hasSimplicialHomotopyInverse_grid_chase {Y : SSet.{u}} [Y.Quasicategory]
    (eBar : (Δ[1] : SSet.{u}) ⟶ Y) (g : (Δ[1] : SSet.{u}) ⟶ Y)
    (heBar_y' : HasSimplicialHomotopyInverse
      (cartesianEdgeFiberSquareTop (opEdgeMap eBar)
        (SSet.const (SSet.opObjEquiv.symm (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ g))))))
    (hy_g : HasSimplicialHomotopyInverse
      (cartesianEdgeFiberSquareTop g (stdSimplex.δ (0 : Fin 2) ≫ eBar)))
    (hx_g : HasSimplicialHomotopyInverse
      (cartesianEdgeFiberSquareTop g (stdSimplex.δ (1 : Fin 2) ≫ eBar))) :
    HasSimplicialHomotopyInverse
      (cartesianEdgeFiberSquareTop (opEdgeMap eBar)
        (SSet.const (SSet.opObjEquiv.symm (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ g))))) := by
  let x : Y _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ eBar)
  let y : Y _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ eBar)
  let y' : Y _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ g)
  let z : Y _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ g)
  have hx : stdSimplex.δ (1 : Fin 2) ≫ eBar = SSet.const x := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hy : stdSimplex.δ (0 : Fin 2) ≫ eBar = SSet.const y := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hy' : stdSimplex.δ (1 : Fin 2) ≫ g = SSet.const y' := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hz : stdSimplex.δ (0 : Fin 2) ≫ g = SSet.const z := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hLeft : IsLeftAnodyne (stdSimplex.δ.{u} (1 : Fin 2)) := isLeftAnodyne_stdSimplex_δ_one
  have hRight : IsRightAnodyne (stdSimplex.δ.{u} (0 : Fin 2)) := by
    have h := isRightAnodyne_const_stdSimplex_last.{u} 1
    have hEq : (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
        stdSimplex.δ (0 : Fin 2) := by
      apply SSet.yonedaEquiv.injective
      ext i; fin_cases i; rfl
    rwa [hEq] at h
  -- Trivial Kan fibrations in the 3×3 grid
  have t_eBar_y' : trivialKanFibrations (joinCylinderFiberRestrictRight eBar (stdSimplex.δ 1) g) :=
    trivialKanFibrations_joinCylinderFiberRestrictRight eBar (stdSimplex.δ 1) hLeft g
  have t_y_y' : trivialKanFibrations
      (joinCylinderFiberRestrictRight (stdSimplex.δ 0 ≫ eBar) (stdSimplex.δ 1) g) :=
    trivialKanFibrations_joinCylinderFiberRestrictRight _ (stdSimplex.δ 1) hLeft g
  have t_x_y' : trivialKanFibrations
      (joinCylinderFiberRestrictRight (stdSimplex.δ 1 ≫ eBar) (stdSimplex.δ 1) g) :=
    trivialKanFibrations_joinCylinderFiberRestrictRight _ (stdSimplex.δ 1) hLeft g
  have t_eBar_g_y : trivialKanFibrations (joinCylinderFiberRestrictLeft (stdSimplex.δ 0) eBar g) :=
    trivialKanFibrations_joinCylinderFiberRestrictLeft (stdSimplex.δ 0) hRight eBar g
  have t_eBar_y'_y : trivialKanFibrations
      (joinCylinderFiberRestrictLeft (stdSimplex.δ 0) eBar (stdSimplex.δ 1 ≫ g)) :=
    trivialKanFibrations_joinCylinderFiberRestrictLeft (stdSimplex.δ 0) hRight eBar _
  have t_eBar_z_y : trivialKanFibrations
      (joinCylinderFiberRestrictLeft (stdSimplex.δ 0) eBar (stdSimplex.δ 0 ≫ g)) :=
    trivialKanFibrations_joinCylinderFiberRestrictLeft (stdSimplex.δ 0) hRight eBar _
  -- All 9 objects are Kan complexes
  have : (joinCylinderFiber (stdSimplex.δ 1 ≫ eBar) (stdSimplex.δ 1 ≫ g)).KanComplex := by
    rw [hx, hy']; exact kanComplex_joinCylinderPoint x y'
  have : (joinCylinderFiber (stdSimplex.δ 0 ≫ eBar) (stdSimplex.δ 1 ≫ g)).KanComplex := by
    rw [hy, hy']; exact kanComplex_joinCylinderPoint y y'
  have : (joinCylinderFiber (stdSimplex.δ 1 ≫ eBar) (stdSimplex.δ 0 ≫ g)).KanComplex := by
    rw [hx, hz]; exact kanComplex_joinCylinderPoint x z
  have : (joinCylinderFiber (stdSimplex.δ 0 ≫ eBar) (stdSimplex.δ 0 ≫ g)).KanComplex := by
    rw [hy, hz]; exact kanComplex_joinCylinderPoint y z
  have : (joinCylinderFiber eBar (stdSimplex.δ 1 ≫ g)).KanComplex :=
    kanComplex_of_trivialKanFibrations t_eBar_y'_y
  have : (joinCylinderFiber eBar (stdSimplex.δ 0 ≫ g)).KanComplex :=
    kanComplex_of_trivialKanFibrations t_eBar_z_y
  have : (joinCylinderFiber (stdSimplex.δ 0 ≫ eBar) g).KanComplex :=
    kanComplex_of_trivialKanFibrations t_y_y'
  have : (joinCylinderFiber (stdSimplex.δ 1 ≫ eBar) g).KanComplex :=
    kanComplex_of_trivialKanFibrations t_x_y'
  have : (joinCylinderFiber eBar g).KanComplex :=
    kanComplex_of_trivialKanFibrations t_eBar_y'
  -- Transport the 3 input homotopy equivalences into `joinCylinderFiber`
  have h1 : HasSimplicialHomotopyInverse
      (joinCylinderFiberRestrictLeft (stdSimplex.δ (1 : Fin 2)) eBar (stdSimplex.δ 1 ≫ g)) := by
    rw [hy']
    exact (hasSimplicialHomotopyInverse_joinCylinderRestrictLeft_iff_under eBar y').2
      ((hasSimplicialHomotopyInverse_under_iff_overOp eBar y').2 heBar_y')
  have h2 : HasSimplicialHomotopyInverse
      (joinCylinderFiberRestrictRight (stdSimplex.δ (0 : Fin 2) ≫ eBar) (stdSimplex.δ 0) g) := by
    rw [hy]
    rw [hy] at hy_g
    exact (hasSimplicialHomotopyInverse_joinCylinderRestrictRight_iff_over y g).2 hy_g
  have h3 : HasSimplicialHomotopyInverse
      (joinCylinderFiberRestrictRight (stdSimplex.δ (1 : Fin 2) ≫ eBar) (stdSimplex.δ 0) g) := by
    rw [hx]
    rw [hx] at hx_g
    exact (hasSimplicialHomotopyInverse_joinCylinderRestrictRight_iff_over x g).2 hx_g
  -- Chase the 3 squares in `KanHomotopyCategory`
  have h_eBar_g_to_x_g : HasSimplicialHomotopyInverse
      (joinCylinderFiberRestrictLeft (stdSimplex.δ (1 : Fin 2)) eBar g) :=
    hasSimplicialHomotopyInverse_of_comp_right
      (hasSimplicialHomotopyInverse_of_trivialKanFibrations t_x_y')
      (by
        rw [joinCylinderFiberRestrictLeft_comp_restrictRight]
        exact hasSimplicialHomotopyInverse_comp
          (hasSimplicialHomotopyInverse_of_trivialKanFibrations t_eBar_y') h1)
  have h_eBar_g_to_eBar_z : HasSimplicialHomotopyInverse
      (joinCylinderFiberRestrictRight eBar (stdSimplex.δ (0 : Fin 2)) g) :=
    hasSimplicialHomotopyInverse_of_comp_right
      (hasSimplicialHomotopyInverse_of_trivialKanFibrations t_eBar_z_y)
      (by
        rw [← joinCylinderFiberRestrictLeft_comp_restrictRight]
        exact hasSimplicialHomotopyInverse_comp
          (hasSimplicialHomotopyInverse_of_trivialKanFibrations t_eBar_g_y) h2)
  have h_eBar_z_to_x_z : HasSimplicialHomotopyInverse
      (joinCylinderFiberRestrictLeft (stdSimplex.δ (1 : Fin 2)) eBar (stdSimplex.δ 0 ≫ g)) :=
    hasSimplicialHomotopyInverse_of_comp_left h_eBar_g_to_eBar_z
      (by
        rw [← joinCylinderFiberRestrictLeft_comp_restrictRight]
        exact hasSimplicialHomotopyInverse_comp h_eBar_g_to_x_g h3)
  rw [hz] at h_eBar_z_to_x_z
  exact (hasSimplicialHomotopyInverse_under_iff_overOp eBar z).1
    ((hasSimplicialHomotopyInverse_joinCylinderRestrictLeft_iff_under eBar z).1 h_eBar_z_to_x_z)

/-- HTT Lemma 5.2.2.3 over a standard simplex `Δ[0 + n + 2]` with `e = Δ^{0,1}`. -/
private theorem isCocartesianEdge_of_isLocallyCocartesianEdge_stdSimplex {Y : SSet.{u}} {n : ℕ}
    (q : Y ⟶ Δ[0 + n + 2]) (hq : IsLocallyCartesianFibration q)
    {eBar : (Δ[1] : SSet.{u}) ⟶ Y} (heBar : eBar ≫ q = stdSimplexFirstEdge n)
    (hloc : IsLocallyCocartesianEdge q eBar)
    (hcomp : ∀ σ : (Δ[2] : SSet.{u}) ⟶ Y,
      (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ q = stdSimplexFirstEdge n →
      IsLocallyCartesianEdge q (stdSimplex.δ (2 : Fin 3) ≫ σ) →
      IsLocallyCartesianEdge q (stdSimplex.δ (0 : Fin 3) ≫ σ) →
      IsLocallyCartesianEdge q (stdSimplex.δ (1 : Fin 3) ≫ σ)) :
    IsCocartesianEdge q eBar := by
  have := hq.innerFibration
  have : Y.Quasicategory := SSet.quasicategory_of_innerFibration q
  have : Y.op.Quasicategory := quasicategory_op
  let qOp : Y.op ⟶ Δ[0 + n + 2] := opFunctor.map q ≫ (stdSimplex.opIso ⦋0 + n + 2⦌).hom
  have : InnerFibration qOp := by
    have : InnerFibration (opFunctor.map q) := by
      rw [SSet.innerFibration_iff]
      exact (LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations q).1
        ((SSet.innerFibration_iff q).1 inferInstance)
    exact (SSet.innerFibration_iff _).2
      (SSet.innerFibrations.comp_mem _ _ ((SSet.innerFibration_iff _).1 inferInstance)
        (SSet.innerFibrations.of_isIso _))
  -- Reduce `IsCocartesianEdge q eBar` to `IsCartesianEdge qOp (opEdgeMap eBar)`
  suffices hCart : IsCartesianEdge qOp (opEdgeMap eBar) by
    change IsCartesianEdge (opFunctor.map q) (opEdgeMap eBar)
    exact (isCartesianEdge_iff_of_iso (Iso.refl Y.op) (stdSimplex.opIso ⦋0 + n + 2⦌)
      (by simp [qOp]) (Category.comp_id _)).2 hCart
  -- Locally `qOp`-Cartesian property of `opEdgeMap eBar`
  have hlocOp : IsLocallyCartesianEdge qOp (opEdgeMap eBar) := by
    have h1 : IsLocallyCartesianEdge (opFunctor.map q) (opEdgeMap eBar) :=
      (isLocallyCocartesianEdge_iff_op q eBar).1 hloc
    have pb : IsPullback (𝟙 Y.op) qOp (opFunctor.map q) (stdSimplex.opIso ⦋0 + n + 2⦌).inv :=
      IsPullback.of_horiz_isIso ⟨by simp [qOp]⟩
    exact (isLocallyCartesianEdge_iff_of_isPullback pb (opEdgeMap eBar)).2
      (by simpa only [Category.comp_id] using h1)
  -- Endpoints of `eBar ≫ q` in `Δ[0 + n + 2]`
  have he₀ : SSet.yonedaEquiv (eBar ≫ q) 0 = (0 : Fin (0 + n + 3)) := by
    rw [heBar, stdSimplexFirstEdge_eq]; rfl
  have he₁ : SSet.yonedaEquiv (eBar ≫ q) 1 = (1 : Fin (0 + n + 3)) := by
    rw [heBar, stdSimplexFirstEdge_eq]; rfl
  -- Compute `opEdgeMap eBar ≫ qOp` on endpoints in `Δ[0 + n + 2]`
  have hop_val (v : (Δ[0] : SSet.{u}) ⟶ Y) :
      SSet.yonedaEquiv
        ((SSet.const (SSet.opObjEquiv.symm (SSet.yonedaEquiv v)) : (Δ[0] : SSet.{u}) ⟶ Y.op) ≫
          qOp) 0 =
        (SSet.yonedaEquiv (v ≫ q) 0).rev := by
    have hv : v = SSet.const (SSet.yonedaEquiv v) := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    have h1 : (SSet.const (SSet.opObjEquiv.symm (SSet.yonedaEquiv v)) : (Δ[0] : SSet.{u}) ⟶ Y.op) ≫
        qOp =
        (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (v ≫ q) ≫ (stdSimplex.opIso ⦋0 + n + 2⦌).hom := by
      conv_rhs => rw [hv]
      rw [Functor.map_comp, opFunctor_map_const_vertex, Category.assoc, Category.assoc,
        Iso.inv_hom_id_assoc]
    rw [h1]
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ⦋0⦌ ⟶ ⦋0 + n + 2⦌, stdSimplex.map ρ = v ≫ q :=
      ⟨stdSimplex.fullyFaithful.preimage (v ≫ q), stdSimplex.fullyFaithful.map_preimage _⟩
    rw [← hρ]
    have hrev : SimplexCategory.rev.map (SimplexCategory.rev.map ρ) = ρ := by
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext i
      change Fin.rev (Fin.rev (ρ.toOrderHom (Fin.rev (Fin.rev i)))) = ρ.toOrderHom i
      rw [Fin.rev_rev, Fin.rev_rev]
    have hnat : (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.map ρ) =
        stdSimplex.map (SimplexCategory.rev.map ρ) ≫ (stdSimplex.opIso ⦋0 + n + 2⦌).inv := by
      have h := (stdSimplex_opIso_inv_naturality.{u} (SimplexCategory.rev.map ρ)).symm
      rwa [hrev] at h
    rw [← Category.assoc, hnat, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  have heOp₀ : SSet.yonedaEquiv (opEdgeMap eBar ≫ qOp) 0 = (1 : Fin (0 + n + 3)).rev := by
    rw [← yonedaEquiv_δ_one_comp, ← Category.assoc, opEdgeMap_endpoint eBar 1]
    have hrev1 : (1 : Fin 2).rev = 0 := by decide
    rw [hrev1]
    have hEq : opVertexMap (stdSimplex.δ (0 : Fin 2) ≫ eBar) =
        SSet.const (SSet.opObjEquiv.symm (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ eBar))) := by
      rw [opVertexMap]
      have hv : stdSimplex.δ (0 : Fin 2) ≫ eBar =
          SSet.const (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ eBar)) := by
        rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
      conv_lhs => rw [hv]
      rw [opFunctor_map_const_vertex, Iso.inv_hom_id_assoc]
    rw [hEq, hop_val, Category.assoc, yonedaEquiv_δ_zero_comp, he₁]
  have heOp₁ : SSet.yonedaEquiv (opEdgeMap eBar ≫ qOp) 1 = (0 : Fin (0 + n + 3)).rev := by
    rw [← yonedaEquiv_δ_zero_comp, ← Category.assoc, opEdgeMap_endpoint eBar 0]
    have hrev0 : (0 : Fin 2).rev = 1 := by decide
    rw [hrev0]
    have hEq : opVertexMap (stdSimplex.δ (1 : Fin 2) ≫ eBar) =
        SSet.const (SSet.opObjEquiv.symm (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ eBar))) := by
      rw [opVertexMap]
      have hv : stdSimplex.δ (1 : Fin 2) ≫ eBar =
          SSet.const (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ eBar)) := by
        rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
      conv_lhs => rw [hv]
      rw [opFunctor_map_const_vertex, Iso.inv_hom_id_assoc]
    rw [hEq, hop_val, Category.assoc, yonedaEquiv_δ_one_comp, he₀]
  -- Apply HTT Proposition 2.4.4.3 to `opEdgeMap eBar` over `qOp`
  refine (isPCartesianEdge_iff_hasSimplicialHomotopyInverse_cartesianEdgeFiberComparison
    qOp (opEdgeMap eBar)).2 fun zOp ↦ ?_
  let z0 : Y _⦋0⦌ := SSet.opObjEquiv (SSet.yonedaEquiv zOp)
  let z : (Δ[0] : SSet.{u}) ⟶ Y := SSet.const z0
  have hzOp : zOp = SSet.const (SSet.opObjEquiv.symm z0) := by
    rw [← SSet.yonedaEquiv_symm_zero]
    simp only [z0, Equiv.symm_apply_apply]
  have hzOp_val : SSet.yonedaEquiv (zOp ≫ qOp) 0 = (SSet.yonedaEquiv (z ≫ q) 0).rev := by
    rw [hzOp]
    simpa only [z, SSet.yonedaEquiv_const] using hop_val z
  -- Split into `q(z) = 0` vs `1 ≤ q(z)`
  by_cases hz0 : (SSet.yonedaEquiv (z ≫ q) 0).val = 0
  · -- Case 1: `q(z) = 0`, so `qOp(zOp) = Fin.last`, and both fibers of `φ_{zOp}` are empty
    have hlt : SSet.yonedaEquiv (opEdgeMap eBar ≫ qOp) 0 < SSet.yonedaEquiv (zOp ≫ qOp) 0 := by
      rw [heOp₀, hzOp_val, Fin.lt_def, Fin.val_rev, Fin.val_rev, hz0]
      change 0 + n + 3 - (1 + 1) < 0 + n + 3 - (0 + 1)
      omega
    have hE : IsEmpty ((simplicialOvercategoryFiber (opEdgeMap eBar ≫ qOp) (zOp ≫ qOp)) _⦋0⦌) :=
      isEmpty_simplicialOvercategoryFiber_stdSimplex _ _ hlt
    have hS : IsEmpty ((simplicialOvercategoryFiber (opEdgeMap eBar) zOp) _⦋0⦌) :=
      ⟨fun a ↦ hE.false ((cartesianEdgeFiberSquareLeft qOp (opEdgeMap eBar) zOp).app _ a)⟩
    have hT : IsEmpty ((relativeSimplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2))
        (opEdgeMap eBar) qOp zOp) _⦋0⦌) :=
      ⟨fun a ↦ hE.false
        ((cartesianEdgeFiberPullbackComparison qOp (opEdgeMap eBar) zOp ≫ pullback.snd _ _).app _ a)⟩
    have := isIso_of_isEmpty_zero (cartesianEdgeFiberComparison qOp (opEdgeMap eBar) zOp) hS hT
    exact hasSimplicialHomotopyInverse_of_trivialKanFibrations (trivialKanFibrations.of_isIso _)
  · -- Case 2: `1 ≤ q(z)`
    have h1le : (1 : Fin (0 + n + 3)) ≤ SSet.yonedaEquiv (z ≫ q) 0 := by
      rw [Fin.le_def]
      change 1 ≤ (SSet.yonedaEquiv (z ≫ q) 0).val
      omega
    -- Step 2a: Choose locally `q`-Cartesian `g : y' ⟶ z` over `1 ≤ q(z)`
    let eg : (Δ[1] : SSet.{u}) ⟶ Δ[0 + n + 2] :=
      stdSimplex.map (SimplexCategory.mkOfLe (1 : Fin (0 + n + 3)) _ h1le)
    have hzg_base : z ≫ q = stdSimplex.δ (0 : Fin 2) ≫ eg := by
      apply stdSimplex_vertex_ext
      rw [yonedaEquiv_δ_zero_comp]
      rfl
    obtain ⟨g, hg₀, hg₁, hg_loc⟩ := (isLocallyCartesianFibration_iff q).1 hq eg z hzg_base
    -- Step 2b: Choose locally `q`-Cartesian `e' : x' ⟶ y'` over `0 ≤ 1`
    have hy'_base : (stdSimplex.δ (1 : Fin 2) ≫ g) ≫ q =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplexFirstEdge n := by
      apply stdSimplex_vertex_ext
      rw [Category.assoc, yonedaEquiv_δ_one_comp, hg₁, yonedaEquiv_δ_zero_comp,
        stdSimplexFirstEdge_eq]
      rfl
    obtain ⟨e', he'₀, he'₁, he'_loc⟩ :=
      (isLocallyCartesianFibration_iff q).1 hq (stdSimplexFirstEdge n) (stdSimplex.δ 1 ≫ g) hy'_base
    -- Step 2c: Fill inner horn `Λ²₁` with `(e', g)` to `τ : Δ[2] ⟶ Y`, and apply `(*)`
    obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling (by decide : (0 : Fin 3) < 1)
      (by decide : (1 : Fin 3) < Fin.last 2) (horn₂₁.isPushout.desc e' g he'₀)
    have hτ₂ : stdSimplex.δ 2 ≫ τ = e' := by
      rw [← horn.ι_ι (1 : Fin 3) 2 (by decide), Category.assoc, ← hτ,
        horn₂₁.isPushout.inl_desc]
    have hτ₀ : stdSimplex.δ 0 ≫ τ = g := by
      rw [← horn.ι_ι (1 : Fin 3) 0 (by decide), Category.assoc, ← hτ,
        horn₂₁.isPushout.inr_desc]
    have hh_loc : IsLocallyCartesianEdge q (stdSimplex.δ 1 ≫ τ) :=
      hcomp τ (by rw [hτ₂, he'₁]) (by rw [hτ₂]; exact he'_loc) (by rw [hτ₀]; exact hg_loc)
    -- Step 2d: Check the 3 trivial-Kan-fibration inputs for the 3×3 grid chase
    let y' : Y _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ g)
    have hy'_op_base :
        (SSet.const (SSet.opObjEquiv.symm y') : (Δ[0] : SSet.{u}) ⟶ Y.op) ≫ qOp =
          stdSimplex.δ (1 : Fin 2) ≫ opEdgeMap eBar ≫ qOp := by
      apply stdSimplex_vertex_ext
      rw [yonedaEquiv_δ_one_comp, heOp₀]
      have htmp := hop_val (stdSimplex.δ (1 : Fin 2) ≫ g)
      change SSet.yonedaEquiv
        ((SSet.const (SSet.opObjEquiv.symm y') : (Δ[0] : SSet.{u}) ⟶ Y.op) ≫ qOp) 0 = _ at htmp
      rw [htmp, Category.assoc, yonedaEquiv_δ_one_comp, hg₁]
      rfl
    have heBar_y' : HasSimplicialHomotopyInverse
        (cartesianEdgeFiberSquareTop (opEdgeMap eBar) (SSet.const (SSet.opObjEquiv.symm y'))) :=
      hasSimplicialHomotopyInverse_of_trivialKanFibrations
        (trivialKanFibrations_cartesianEdgeFiberSquareTop_of_isLocallyCartesianEdge
          qOp hlocOp _ hy'_op_base)
    have hy_g_base : (stdSimplex.δ (0 : Fin 2) ≫ eBar) ≫ q = stdSimplex.δ (1 : Fin 2) ≫ g ≫ q := by
      apply stdSimplex_vertex_ext
      rw [Category.assoc, yonedaEquiv_δ_zero_comp, he₁, yonedaEquiv_δ_one_comp, hg₁]
      rfl
    have hy_g : HasSimplicialHomotopyInverse
        (cartesianEdgeFiberSquareTop g (stdSimplex.δ (0 : Fin 2) ≫ eBar)) :=
      hasSimplicialHomotopyInverse_of_trivialKanFibrations
        (trivialKanFibrations_cartesianEdgeFiberSquareTop_of_isLocallyCartesianEdge
          q hg_loc _ hy_g_base)
    have hx_e'_base : (stdSimplex.δ (1 : Fin 2) ≫ eBar) ≫ q =
        stdSimplex.δ (1 : Fin 2) ≫ e' ≫ q := by
      apply stdSimplex_vertex_ext
      rw [Category.assoc, yonedaEquiv_δ_one_comp, he₀, yonedaEquiv_δ_one_comp, he'₁,
        stdSimplexFirstEdge_eq]
      rfl
    have hx_h_base : (stdSimplex.δ (1 : Fin 2) ≫ eBar) ≫ q =
        stdSimplex.δ (1 : Fin 2) ≫ (stdSimplex.δ 1 ≫ τ) ≫ q := by
      rw [hx_e'_base, ← hτ₂]
      simp only [← Category.assoc, stdSimplex_δ_one_comp_δ_two]
    have hx_g_triv : trivialKanFibrations
        (cartesianEdgeFiberSquareTop g (stdSimplex.δ (1 : Fin 2) ≫ eBar)) := by
      have hte' := trivialKanFibrations_cartesianEdgeFiberSquareTop_of_isLocallyCartesianEdge
        q he'_loc (stdSimplex.δ (1 : Fin 2) ≫ eBar) hx_e'_base
      have hth := trivialKanFibrations_cartesianEdgeFiberSquareTop_of_isLocallyCartesianEdge
        q hh_loc (stdSimplex.δ (1 : Fin 2) ≫ eBar) hx_h_base
      have htg := trivialKanFibrations_cartesianEdgeFiberSquareTop_of_triangle τ
        (stdSimplex.δ (1 : Fin 2) ≫ eBar) (by rwa [hτ₂]) hth
      rwa [hτ₀] at htg
    have hx_g : HasSimplicialHomotopyInverse
        (cartesianEdgeFiberSquareTop g (stdSimplex.δ (1 : Fin 2) ≫ eBar)) :=
      hasSimplicialHomotopyInverse_of_trivialKanFibrations hx_g_triv
    -- Step 2e: Chase the 3×3 grid to get `cartesianEdgeFiberSquareTop (opEdgeMap eBar) zOp` is a HE
    have hTop : HasSimplicialHomotopyInverse
        (cartesianEdgeFiberSquareTop (opEdgeMap eBar) zOp) := by
      have hChased := hasSimplicialHomotopyInverse_grid_chase eBar g heBar_y' hy_g hx_g
      have hzg : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ g) = z0 := by
        rw [hg₀, SSet.yonedaEquiv_const]
      rw [hzg] at hChased
      rwa [hzOp]
    -- Step 2f: Base fibers over `zOp ≫ qOp` are terminal, so `cartesianEdgeFiberComparison` is a HE
    have hleOp : SSet.yonedaEquiv (zOp ≫ qOp) 0 ≤ SSet.yonedaEquiv (opEdgeMap eBar ≫ qOp) 0 := by
      rw [hzOp_val, heOp₀]
      exact Fin.rev_le_rev.2 h1le
    let T₁ := isTerminalSimplicialOvercategoryFiberStdSimplex
      (opEdgeMap eBar ≫ qOp) (zOp ≫ qOp) hleOp
    let T₀ := isTerminalSimplicialOvercategoryFiberStdSimplex
      (stdSimplex.δ (0 : Fin 2) ≫ opEdgeMap eBar ≫ qOp) (zOp ≫ qOp) (by
        rw [yonedaEquiv_δ_zero_comp, heOp₁]
        exact Fin.le_last _)
    have : IsIso (cartesianEdgeFiberSquareBottom qOp (opEdgeMap eBar) zOp) :=
      isIso_of_isTerminal T₁ T₀ _
    exact hasSimplicialHomotopyInverse_cartesianEdgeFiberComparison_of_top qOp (opEdgeMap eBar)
      zOp hTop

end StdSimplexBase

/-! ### HTT Lemma 5.2.2.3 and Corollary 5.2.2.4 -/

/-- HTT Lemma 5.2.2.3 (April 9, 2017, printed pp. 340–341, PDF pp. 358–359).
Let `p : X ⟶ S` be a locally Cartesian fibration of simplicial sets, and let `e : s ⟶ s'` be
an edge of `S` satisfying:
`(*)` for every 2-simplex `σ : Δ² ⟶ X` with `p(d₂σ) = e`, if `d₂σ` and `d₀σ` are locally
`p`-Cartesian then `d₁σ` is locally `p`-Cartesian.
Then every locally `p`-coCartesian edge `eBar : x ⟶ y` with `p(eBar) = e` is `p`-coCartesian. -/
theorem IsLocallyCartesianFibration.isCocartesianEdge_of_isLocallyCocartesianEdge
    {X S : SSet.{u}} {p : X ⟶ S} (hp : IsLocallyCartesianFibration p)
    {e : (Δ[1] : SSet.{u}) ⟶ S}
    (hcomp : ∀ σ : (Δ[2] : SSet.{u}) ⟶ X,
      (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ p = e →
      IsLocallyCartesianEdge p (stdSimplex.δ (2 : Fin 3) ≫ σ) →
      IsLocallyCartesianEdge p (stdSimplex.δ (0 : Fin 3) ≫ σ) →
      IsLocallyCartesianEdge p (stdSimplex.δ (1 : Fin 3) ≫ σ))
    {eBar : (Δ[1] : SSet.{u}) ⟶ X} (heBar : eBar ≫ p = e)
    (hloc : IsLocallyCocartesianEdge p eBar) :
    IsCocartesianEdge p eBar := by
  apply isCocartesianEdge_of_forall_stdSimplex
  intro n c hc
  have pb := IsPullback.of_hasPullback p c
  have hloc' : IsLocallyCocartesianEdge (pullback.snd p c)
      (pullback.lift eBar (stdSimplexFirstEdge n) hc.symm) := by
    rw [isLocallyCocartesianEdge_iff_of_isPullback pb, pullback.lift_fst]
    exact hloc
  refine isCocartesianEdge_of_isLocallyCocartesianEdge_stdSimplex (pullback.snd p c)
    (hp.of_isPullback pb) (pullback.lift_snd _ _ _) hloc' fun σ hσ h₂ h₀ ↦ ?_
  rw [isLocallyCartesianEdge_iff_of_isPullback pb, Category.assoc] at h₂ h₀ ⊢
  refine hcomp (σ ≫ pullback.fst p c) ?_ h₂ h₀
  rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc,
    hσ, hc, heBar]

/-- HTT Corollary 5.2.2.4 (April 9, 2017, printed p. 341, PDF p. 359).
Let `p : X ⟶ S` be a Cartesian fibration of simplicial sets. An edge `e : x ⟶ y` of `X` is
`p`-coCartesian if and only if it is locally `p`-coCartesian. -/
theorem IsCartesianFibration.isCocartesianEdge_iff_isLocallyCocartesianEdge
    {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p) (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsCocartesianEdge p e ↔ IsLocallyCocartesianEdge p e :=
  ⟨IsCocartesianEdge.isLocallyCocartesianEdge,
    hp.isLocallyCartesianFibration.isCocartesianEdge_of_isLocallyCocartesianEdge
      (fun σ _ h₂ h₀ ↦ hp.isLocallyCartesianEdge_long σ h₂ h₀) rfl⟩

end

end HigherToposTheory
