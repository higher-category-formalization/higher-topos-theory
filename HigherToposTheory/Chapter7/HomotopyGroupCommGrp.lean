module

public import HigherToposTheory.Chapter6.SiteSheafUniversalProperty
public import HigherToposTheory.Chapter7.HomotopyGroupBasePoint
public import HigherToposTheory.Chapter7.SphereComultiplication
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter1.FullSubcategory
import HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.HomotopyCategoryEvaluation
import HigherToposTheory.Chapter6.SphereEvaluationFunctors
import HigherToposTheory.Chapter6.TruncatedObjectLocalizations
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import HigherToposTheory.Chapter7.SlicePullbackFunctors
import HigherToposTheory.Foundations.NaturalMonoidStructures
import all HigherToposTheory.Chapter2.NCategories
import all HigherToposTheory.Chapter4.FiniteCofinalDesingularization
import all HigherToposTheory.Chapter7.FunctorFilteredColimits
import all HigherToposTheory.Chapter7.HomotopyGroupBasePoint
import all HigherToposTheory.Chapter7.HomotopyGroupLoopObjects
import all HigherToposTheory.Chapter7.IteratedLoopObjects
import all HigherToposTheory.Chapter7.PointedGroupObjects

/-!
# The group structure of the homotopy group functor in degrees at least two

This is clause (3) of
[HTT Proposition 7.2.2.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=746) (April 9, 2017,
printed p. 728) with the group structure of the homotopy groups. Let `X` be an ∞-topos and `n ≥ 0`.
The functor `eilenbergMacLaneToCommGrp` from `EM_{n+2}(X)` to the nerve of `CommGrp(Disc X)` is an
equivalence. Its underlying functor is `Ωⁿ⁺²`, and the group structure in its construction comes
from the Čech nerve of `1 ⟶ x`. The homotopy group `πₙ₊₂(x)` of
[Definition 6.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=676) is a group object of
the slice over `x`, by the group structure of the cotensor `x ^ Sⁿ⁺² ⟶ x`. We prove that the two
agree.

The group structure of `x ^ Sⁿ⁺² ⟶ x` used here is `sphereEvaluationGrpObj`, which is defined by the
simplicial homotopy groups of the spaces of morphisms. HTT defines the multiplication of `πₙ₊₂(x)`
by the comultiplication `Sⁿ⁺² ⟶ Sⁿ⁺² ∨ Sⁿ⁺²`. The two agree by
`IsSphereComultiplication.isCotensorMap_iff` and `IsInfinityTopos.sphereHomotopyGroup_mul_iff` of
`HigherToposTheory.Chapter7.SphereComultiplication`, and
`IsInfinityTopos.exists_iso_eilenbergMacLaneToCommGrp_comultiplication` combines this with
clause (3).

- `IsInfinityTopos.nonempty_iso_eilenbergMacLaneToCommGrp`: the value of the functor at
  `v : 1 ⟶ x` is the pullback along `v` of the group object `πₙ₊₂(x)`.
- `IsInfinityTopos.exists_homotopyGroupFunctor_commGrp`: clause (3). It is the equivalence, together
  with its values. The isomorphism with the pullback of `πₙ₊₂(x)` is stated for each `v` separately.
- `IsInfinityTopos.exists_iso_eilenbergMacLaneToCommGrp_comultiplication`: the same for each `v`,
  where the multiplication of `πₙ₊₂(x)` is the one induced by the comultiplication of the sphere.
- `eilenbergMacLaneCommGrpFunctor`: the functor from the homotopy category of `EM_{n+2}(C)` to
  `CommGrp(Disc C)` which is induced by `eilenbergMacLaneToCommGrp`, see
  `eilenbergMacLaneCommGrpFunctor_eq`, and `eilenbergMacLaneCommGrpFunctor_obj` and
  `eilenbergMacLaneCommGrpFunctor_map` for its values on objects and morphisms.
- `exists_natIso_eilenbergMacLaneCommGrpFunctor`: the natural form. Let `x : EM_{n+2}(C) ⟶ C` be the
  functor `(1 ⟶ x) ↦ x`, an object of `Fun(EM_{n+2}(C), C)`. The group object `x ^ Sⁿ⁺² ⟶ x` of the
  slice over `x` pulls back along the base points to a functor on `EM_{n+2}(C)`. There is a natural
  isomorphism from the functor to `CommGrp(Disc C)` to this pullback, and its value at every `v` is
  a homomorphism. This concerns the pullback of `x ^ Sⁿ⁺²`, before the truncation to `πₙ₊₂(x)`. At
  each `v` the pullback of the truncation is an isomorphism, since the pullback `Ωⁿ⁺² x` of
  `x ^ Sⁿ⁺²` is discrete. The naturality in `v` of the isomorphism with the pullback of `πₙ₊₂(x)` is
  proved in `HigherToposTheory.Chapter7.HomotopyGroupCommGrpNatural`.

## The argument

The group structure of the pullback `v^*(x ^ Sⁿ⁺²)` is natural in `v`: a morphism `v ⟶ w` of
`EM_{n+2}(C)` gives a natural transformation between functors which preserve finite products
(`exists_natTrans_evalAtVertex`), and its value at a group object is a homomorphism. Let `A` be the
commutative group object which belongs to `v` under the equivalence with `CommGrp(Disc C)`. The
multiplication `A × A ⟶ A` is a homomorphism of commutative group objects, so it comes from a
morphism `w ⟶ v` of `EM_{n+2}(C)`. By naturality it is a homomorphism for the other structure as
well, and the two structures agree by the Eckmann-Hilton argument (`isMonHom_of_natural`).

For `n = 1` the multiplication is not a homomorphism, and this argument does not apply. The
comparison for `π₁` is in `HigherToposTheory.Chapter7.HomotopyGroupGrp`.

The cartesian monoidal structures on the homotopy categories, and the monoidal structures on the
functors which preserve finite products, are parameters. They exist by
`IsInfinityTopos.hasFiniteProducts_homotopyCategory`,
`SlicePullback.preservesFiniteProducts_fibreFunctor`,
`preservesFiniteProducts_discreteObjectsInclusion` and `Functor.Monoidal.ofChosenFiniteProducts`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial MonObj

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Fibres at a base point -/

section Fibre

variable {C : SSet.{u}}

/-- Let `P` be the functor of slices given by pullback along `z : s ⟶ t`. This is the functor
`a ↦ s ×_t a` from the homotopy category of the slice over `t` to the homotopy category of `C`. If
`s` is final, this is the fibre at the point `z` of `t`. -/
@[expose] def SlicePullback.fibreFunctor {s t : C _⦋0⦌} {z : Edge s t}
    (P : SlicePullback (SSet.const s) (SSet.const t) (SSet.yonedaEquiv.symm z.edge)) :
    (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory ⥤
      C.HomotopyCategory :=
  mapHomotopyCategory (P.functor ≫ simplicialOvercategoryProjection _)

private theorem hasFiniteProductDiagrams_of_admits [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) : HasFiniteProductDiagrams C := fun A _ d ↦
  have : (nerve (Discrete A)).Finite := SSet.finite_of_iso (discreteNerveIsoCoproduct A).symm
  exists_isLimitDiagram_of_admitsFiniteColimits_op hC _ d

private theorem hasFiniteProductDiagrams_overcategory [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) (t : C _⦋0⦌) : HasFiniteProductDiagrams
      (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)) := fun A _ d ↦ by
  have : (nerve (Discrete A)).Finite := SSet.finite_of_iso (discreteNerveIsoCoproduct A).symm
  have : (simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u})).Finite :=
    finite_rightCone (nerve (Discrete A))
  obtain ⟨r, hr, hlim⟩ := exists_isLimitDiagram_of_admitsFiniteColimits_op hC _
    (overcategoryJoinDiagram _ d)
  obtain ⟨q, hq, -, hq'⟩ := exists_limitDiagram_overcategory _ d hr hlim
  exact ⟨q, hq, hq'⟩

/-- If `s` is final, then the fibre functor along `s ⟶ t` preserves finite products. -/
theorem SlicePullback.preservesFiniteProducts_fibreFunctor [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) {s t : C _⦋0⦌} {z : Edge s t} (hs : IsFinal C s)
    (P : SlicePullback (SSet.const s) (SSet.const t) (SSet.yonedaEquiv.symm z.edge)) :
    PreservesFiniteProducts P.fibreFunctor := by
  let : (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  refine preservesFiniteProducts_mapHomotopyCategory _ fun A _ d ↦ ?_
  obtain ⟨q, hq, hlim⟩ := hasFiniteProductDiagrams_overcategory hC t A d
  exact ⟨q, hq, hlim, P.isLimitDiagram_comp_functor_projection hs hlim⟩

variable (C) in
/-- The inclusion of the category of discrete objects in the homotopy category. -/
@[expose] def discreteObjectsInclusion : discreteObjectsCategory C ⥤ C.HomotopyCategory :=
  mapHomotopyCategory (truncatedObjects 0 C).ι

/-- The inclusion of the discrete objects preserves finite products. -/
theorem preservesFiniteProducts_discreteObjectsInclusion [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) : PreservesFiniteProducts (discreteObjectsInclusion C) := by
  have : (truncatedObjects 0 C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  refine preservesFiniteProducts_mapHomotopyCategory _ fun A _ d ↦ ?_
  have : (nerve (Discrete A)).Finite := SSet.finite_of_iso (discreteNerveIsoCoproduct A).symm
  exact exists_isLimitDiagram_truncatedObjects hC 0 d

/-- An object which is isomorphic to a discrete object is discrete. -/
private theorem isTruncatedObject_of_iso_discrete [C.Quasicategory] (D : discreteObjectsCategory C)
    {a : C _⦋0⦌} (i : (discreteObjectsInclusion C).obj D ≅ HomotopyCategory.mk a) :
    IsTruncatedObject 0 a := by
  induction D using HomotopyCategory.rec with | mk d => ?_
  exact (isTruncatedObject_iff_of_iso i 0).1 ((mem_fullSubcategory_obj_zero _ _).1 d.property)

end Fibre

/-! ### Functors to nerves and homotopy categories -/

section Transpose

/-- The functor from the homotopy category of `Z` to `E` given by a map `Z ⟶ N(E)`. -/
private def transposed {Z : SSet.{u}} {E : Cat.{u, u}} (p : Z ⟶ nerveFunctor.obj E) :
    hoFunctor.obj Z ⟶ E :=
  hoFunctor.map p ≫ nerveAdjunction.counit.app E

private theorem unit_comp_transposed {Z : SSet.{u}} {E : Cat.{u, u}}
    (p : Z ⟶ nerveFunctor.obj E) :
    nerveAdjunction.unit.app Z ≫ nerveFunctor.map (transposed p) = p := by
  have h := (nerveAdjunction.homEquiv Z E).apply_symm_apply p
  rwa [Adjunction.homEquiv_unit, Adjunction.homEquiv_counit] at h

private theorem transposed_obj {Z : SSet.{u}} {E : Cat.{u, u}} (p : Z ⟶ nerveFunctor.obj E)
    (v : Z _⦋0⦌) : (transposed p).toFunctor.obj (HomotopyCategory.mk v) =
      nerveEquiv (C := E) (p.app (op ⦋0⦌) v) := by
  have h' := congrArg (nerveEquiv (C := E))
    (ConcreteCategory.congr_hom (congr_app (unit_comp_transposed p) (op ⦋0⦌)) v)
  exact (congrArg (transposed p).toFunctor.obj (nerveAdjunction_unit_vertex v).symm).trans h'

/-- Let `T` be a functor on the homotopy category of `Z`, and `p` the corresponding map to the
nerve. The value of `T` at an edge of `Z` is the morphism given by its image under `p`. -/
private theorem map_homMk_eq {Z : SSet.{u}} {E : Type u} [SmallCategory E]
    (T : Z.HomotopyCategory ⥤ E) {p : Z ⟶ nerve E}
    (h : nerveAdjunction.unit.app Z ≫ nerveMap T = p) {v w : Z _⦋0⦌} (f : Edge v w)
    (hv : T.obj (HomotopyCategory.mk v) = nerveEquiv (p.app (op ⦋0⦌) v))
    (hw : T.obj (HomotopyCategory.mk w) = nerveEquiv (p.app (op ⦋0⦌) w)) :
    T.map (homMk f) = eqToHom hv ≫ nerve.homEquiv (f.map p) ≫ eqToHom hw.symm := by
  suffices h : ComposableArrows.mk₁ (T.map (homMk f)) =
      ComposableArrows.mk₁ (nerve.homEquiv (f.map p)) by
    obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 (congrArg ComposableArrows.arrowEquiv h)
    exact h
  obtain ⟨a, rfl, rfl⟩ := f
  have ha : p.app (op ⦋1⦌) a = ComposableArrows.mk₁ (T.map (homMk (Edge.mk' a))) := by
    rw [← h]
    exact (congrArg ((nerveMap T).app (op ⦋1⦌)) (nerveAdjunction_unit_edge a)).trans
      (nerveMap_app_mk₁ _ _)
  refine Eq.trans ?_ (nerve.mk₁_homEquiv_apply ((Edge.mk' a).map p)).symm
  exact (congrArg (fun x : ComposableArrows E 1 ↦ ComposableArrows.mk₁ x.hom) ha).symm

private theorem isEquivalence_transposed {Z : SSet.{u}} {E : Cat.{u, u}}
    {p : Z ⟶ nerveFunctor.obj E} (hp : SimplicialMap.IsCategoricalEquivalence p) :
    (transposed p).toFunctor.IsEquivalence := by
  have := hp.isEquivalence_mapHomotopyCategory
  have : (Cat.equivOfIso (asIso (nerveAdjunction.counit.app E))).functor.IsEquivalence :=
    inferInstance
  exact Functor.isEquivalence_trans (mapHomotopyCategory p)
    (Cat.equivOfIso (asIso (nerveAdjunction.counit.app E))).functor

private theorem nonempty_transposed_iso {Z : SSet.{u}} {E : Cat.{u, u}}
    {p p' : Z ⟶ nerveFunctor.obj E} (hp : AreHomotopic p p') :
    Nonempty ((transposed p).toFunctor ≅ (transposed p').toFunctor) := by
  have : SSet.Quasicategory (nerveFunctor.obj E) := inferInstanceAs (SSet.Quasicategory (nerve E))
  obtain ⟨e⟩ := hp.nonempty_mapHomotopyCategory_iso
  exact ⟨Functor.isoWhiskerRight e (nerveAdjunction.counit.app E).toFunctor⟩

private theorem transposed_comp_map {Z : SSet.{u}} {E E' : Cat.{u, u}}
    (p : Z ⟶ nerveFunctor.obj E) (H : E ⟶ E') :
    transposed (p ≫ nerveFunctor.map H) = transposed p ≫ H := by
  have h := nerveAdjunction.counit.naturality H
  rw [transposed, transposed, Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (hoFunctor.map p ≫ ·) h

private theorem transposed_comp_unit {Z : SSet.{u}} (Y : SSet.{u}) (k : Z ⟶ Y) :
    transposed (E := hoFunctor.obj Y) (k ≫ nerveAdjunction.unit.app Y) = hoFunctor.map k := by
  have h : hoFunctor.map (k ≫ nerveAdjunction.unit.app Y) =
      hoFunctor.map k ≫ hoFunctor.map (nerveAdjunction.unit.app Y) := Functor.map_comp _ _ _
  exact ((congrArg (· ≫ nerveAdjunction.counit.app (hoFunctor.obj Y)) h).trans
    (Category.assoc _ _ _)).trans ((congrArg (hoFunctor.map k ≫ ·)
      (nerveAdjunction.left_triangle_components Y)).trans (Category.comp_id _))

end Transpose

/-! ### The functor to commutative group objects -/

section Functor

variable {C : SSet.{u}} [CartesianMonoidalCategory (discreteObjectsCategory C)]
  [BraidedCategory (discreteObjectsCategory C)] (hC : ConnectivityAmbient C)
  (hEffective : ∀ U : SimplicialObjectIn C, IsGroupoidObject U → IsEffectiveGroupoid U) (n : ℕ)

/-- The functor `h(EM_{n+2}(C)) ⥤ CommGrp(Disc C)` given by the functor `eilenbergMacLaneToCommGrp`
of [HTT Proposition 7.2.2.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=746) to the
nerve of `CommGrp(Disc C)`. -/
def eilenbergMacLaneCommGrpFunctor :
    (eilenbergMacLaneObjects C (n + 2) : SSet.{u}).HomotopyCategory ⥤
    CommGrp (discreteObjectsCategory C) :=
  (transposed (E := Cat.of (CommGrp (discreteObjectsCategory C)))
    (eilenbergMacLaneToCommGrp hC hEffective n)).toFunctor

/-- The value at `v` of the functor on homotopy categories is the vertex of the nerve which is the
image of `v`. -/
theorem eilenbergMacLaneCommGrpFunctor_obj
    (v : (eilenbergMacLaneObjects C (n + 2) : SSet.{u}) _⦋0⦌) :
    (eilenbergMacLaneCommGrpFunctor hC hEffective n).obj (HomotopyCategory.mk v) =
      nerveEquiv ((eilenbergMacLaneToCommGrp hC hEffective n).app (op ⦋0⦌) v) :=
  transposed_obj (E := Cat.of (CommGrp (discreteObjectsCategory C))) _ v

/-- The value at an edge `f` of the functor on homotopy categories is the morphism which is the
image of `f` in the nerve of `CommGrp(Disc C)`. The functors `eilenbergMacLaneCommGrpFunctor` and
`eilenbergMacLaneToCommGrp` have the same values on objects by `eilenbergMacLaneCommGrpFunctor_obj`,
which gives the two outer morphisms. -/
theorem eilenbergMacLaneCommGrpFunctor_map
    {v w : (eilenbergMacLaneObjects C (n + 2) : SSet.{u}) _⦋0⦌} (f : Edge v w) :
    (eilenbergMacLaneCommGrpFunctor hC hEffective n).map (homMk f) =
      eqToHom (eilenbergMacLaneCommGrpFunctor_obj hC hEffective n v) ≫
        nerve.homEquiv (f.map (eilenbergMacLaneToCommGrp hC hEffective n)) ≫
          eqToHom (eilenbergMacLaneCommGrpFunctor_obj hC hEffective n w).symm :=
  map_homMk_eq _ (unit_comp_transposed (E := Cat.of (CommGrp (discreteObjectsCategory C)))
    (eilenbergMacLaneToCommGrp hC hEffective n)) f
    (transposed_obj (E := Cat.of (CommGrp (discreteObjectsCategory C))) _ v)
    (transposed_obj (E := Cat.of (CommGrp (discreteObjectsCategory C))) _ w)

/-- `eilenbergMacLaneCommGrpFunctor` is the functor on homotopy categories induced by
`eilenbergMacLaneToCommGrp`, followed by the isomorphism from the homotopy category of the nerve of
`CommGrp(Disc C)` to `CommGrp(Disc C)`. -/
theorem eilenbergMacLaneCommGrpFunctor_eq :
    eilenbergMacLaneCommGrpFunctor hC hEffective n =
      mapHomotopyCategory (eilenbergMacLaneToCommGrp hC hEffective n) ⋙
        (nerveAdjunction.counit.app (Cat.of (CommGrp (discreteObjectsCategory C)))).toFunctor := by
  exact rfl

/-- The functor `h(EM_{n+2}(C)) ⥤ CommGrp(Disc C)` is an equivalence of categories. -/
theorem isEquivalence_eilenbergMacLaneCommGrpFunctor :
    (eilenbergMacLaneCommGrpFunctor hC hEffective n).IsEquivalence :=
  isEquivalence_transposed (E := Cat.of (CommGrp (discreteObjectsCategory C)))
    (hC.isCategoricalEquivalence_eilenbergMacLaneToCommGrp hEffective n)

/-- The object of `C` underlying the value of the functor is `Ωⁿ⁺²`, naturally. -/
private theorem nonempty_iso_underlying :
    letI := hC.quasicategory
    Nonempty (eilenbergMacLaneCommGrpFunctor hC hEffective n ⋙ CommGrp.forget _ ⋙
      discreteObjectsInclusion C ≅ mapHomotopyCategory
        (Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (n + 2)) ≫
          iteratedLoopObject C hC.hasZeroTruncationLimits (n + 2) ≫ pointedObjectsTarget C)) := by
  have := hC.quasicategory
  have : (truncatedObjects 0 C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have h := areHomotopic_eilenbergMacLaneToCommGrp_forget hC hEffective n
  rw [← eilenbergMacLaneLoopDiscrete_comp] at h
  obtain ⟨e⟩ := nonempty_transposed_iso (E := Cat.of (discreteObjectsCategory C)) h
  let U : Cat.of (CommGrp (discreteObjectsCategory C)) ⟶ Cat.of (discreteObjectsCategory C) :=
    (CommGrp.forget (discreteObjectsCategory C)).toCatHom
  have h₁ := congrArg Cat.Hom.toFunctor
    (transposed_comp_map (eilenbergMacLaneToCommGrp hC hEffective n) U)
  have h₂ := congrArg Cat.Hom.toFunctor (transposed_comp_unit (truncatedObjects 0 C : SSet.{u})
    (eilenbergMacLaneLoopDiscrete hC (n + 2)))
  let e' : eilenbergMacLaneCommGrpFunctor hC hEffective n ⋙ CommGrp.forget _ ≅
      mapHomotopyCategory (eilenbergMacLaneLoopDiscrete hC (n + 2)) :=
    eqToIso h₁.symm ≪≫ e ≪≫ eqToIso h₂
  rw [← eilenbergMacLaneLoopDiscrete_ι hC (n + 2)]
  exact ⟨Functor.isoWhiskerRight e' (discreteObjectsInclusion C) ≪≫
    (IntervalCorrespondence.mapHomotopyCategoryCompIso _ _).symm⟩

end Functor

/-! ### The comparison of the group structures -/

section Comparison

variable {C : SSet.{u}} [C.Quasicategory] {Z : SSet.{u}}

/-- Let `P` be the pullback of slices of `Fun(Z, C)` along `e : s ⟶ g`. This is the functor
`a ↦ (s ×_g a)(z)`, the value of the pullback at the vertex `z` of `Z`. -/
abbrev SlicePullback.fibreFunctorAt {s g : ((ihom Z).obj C) _⦋0⦌} {e : Edge s g}
    (P : SlicePullback (SSet.const s) (SSet.const g) (SSet.yonedaEquiv.symm e.edge)) (z : Z _⦋0⦌) :
    (simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u}) ⟶ (ihom Z).obj C)).HomotopyCategory ⥤
      C.HomotopyCategory :=
  P.fibreFunctor ⋙ mapHomotopyCategory (evalAtVertex z C)

private theorem preservesFiniteProducts_fibreAt (hC : AdmitsFiniteColimits C.op)
    {s g : ((ihom Z).obj C) _⦋0⦌} (hs : IsFinal _ s) {e : Edge s g}
    (P : SlicePullback (SSet.const s) (SSet.const g) (SSet.yonedaEquiv.symm e.edge)) (z : Z _⦋0⦌) :
    PreservesFiniteProducts (P.fibreFunctorAt z) := by
  have : ((ihom Z).obj C).Quasicategory := functorSimplicialSet_quasicategory Z C
  have hD := FunctorFilteredColimits.admitsFiniteLimits_functor Z C hC
  have := P.preservesFiniteProducts_fibreFunctor hD hs
  have : PreservesFiniteProducts (mapHomotopyCategory (evalAtVertex z C)) := by
    refine preservesFiniteProducts_mapHomotopyCategory _ fun A _ d ↦ ?_
    obtain ⟨q, hq, hlim, h⟩ := exists_pointwiseLimitDiagram d fun z ↦
      hasFiniteProductDiagrams_of_admits hC A (d ≫ evalAtVertex z C)
    exact ⟨q, hq, hlim, h z⟩
  exact Limits.comp_preservesFiniteProducts _ _

/-- Let `P` and `P'` be the pullbacks along `e : s ⟶ g` and along a morphism to `g(z)`. A natural
isomorphism `θ` from the value at `z` of the first to the second is compatible with the group
structures of `g ^ Sⁿ⁺¹` and `g(z) ^ Sⁿ⁺¹`. -/
private theorem isMonHom_fibreAt_natIso
    [CartesianMonoidalCategory C.HomotopyCategory] {s g : ((ihom Z).obj C) _⦋0⦌}
    [CartesianMonoidalCategory (simplicialOvercategory
      (SSet.const g : (Δ[0] : SSet.{u}) ⟶ (ihom Z).obj C)).HomotopyCategory] {e : Edge s g}
    (P : SlicePullback (SSet.const s) (SSet.const g) (SSet.yonedaEquiv.symm e.edge))
    {n : ℕ} {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ (ihom Z).obj C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const g) (hlim : IsLimitDiagram q) (z : Z _⦋0⦌)
    [(P.fibreFunctorAt z).Monoidal]
    (hqF : simplicialJoinInr _ _ ≫ q ≫ evalAtVertex z C =
      SSet.const ((evalAtVertex z C).app (op ⦋0⦌) g))
    (hlim' : IsLimitDiagram (q ≫ evalAtVertex z C))
    {s' : C _⦋0⦌} {e' : Edge s' ((evalAtVertex z C).app (op ⦋0⦌) g)}
    [CartesianMonoidalCategory (simplicialOvercategory
      (SSet.const ((evalAtVertex z C).app (op ⦋0⦌) g) : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory]
    (P' : SlicePullback (SSet.const s') (SSet.const _) (SSet.yonedaEquiv.symm e'.edge))
    [P'.fibreFunctor.Monoidal]
    (θ : P.fibreFunctorAt z ≅
      mapHomotopyCategory (pointSliceMap (evalAtVertex z C) g) ⋙ P'.fibreFunctor) :
    letI := functorSimplicialSet_quasicategory Z C
    letI := sphereEvaluationGrpObj hq hlim
    letI := sphereEvaluationGrpObj hqF hlim'
    letI := (P.fibreFunctorAt z).monObjObj
      (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1))))
    letI := P'.fibreFunctor.monObjObj
      (HomotopyCategory.mk (cotensorEvaluation _ hqF (boundaryLastVertex (n + 1))))
    IsMonHom (θ.hom.app
        (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1)))) ≫
      P'.fibreFunctor.map (eqToHom (congrArg HomotopyCategory.mk
        (pointSliceMap_cotensorEvaluation _ hq hqF (boundaryLastVertex (n + 1)))))) := by
  let F := evalAtVertex z C
  have : ((ihom Z).obj C).Quasicategory := functorSimplicialSet_quasicategory Z C
  let _ := sphereEvaluationGrpObj hq hlim
  let _ := sphereEvaluationGrpObj hqF hlim'
  let W := HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1)))
  let W₁ := HomotopyCategory.mk (cotensorEvaluation (q ≫ F) hqF (boundaryLastVertex (n + 1)))
  let _ := (P.fibreFunctorAt z).monObjObj W
  let _ := P'.fibreFunctor.monObjObj W₁
  let Φ := mapHomotopyCategory (pointSliceMap F g)
  let ε : Φ.obj W ≅ W₁ := eqToIso (congrArg HomotopyCategory.mk
    (pointSliceMap_cotensorEvaluation F hq hqF (boundaryLastVertex (n + 1))))
  let i₁ : (P.fibreFunctorAt z).obj W ≅ P'.fibreFunctor.obj W₁ :=
    θ.app W ≪≫ P'.fibreFunctor.mapIso ε
  refine isMonHom_of_map_fst_mul_snd (P.fibreFunctorAt z) i₁ ?_
  have key (f : W ⊗ W ⟶ W) : (P.fibreFunctorAt z).map f ≫ i₁.hom =
      θ.hom.app (W ⊗ W) ≫ P'.fibreFunctor.map (Φ.map f ≫ ε.hom) := by
    change _ ≫ θ.hom.app W ≫ _ = _
    rw [← Category.assoc, θ.hom.naturality, Category.assoc, Functor.map_comp]
    rfl
  rw [key, key, key, ← MonObj.comp_mul, ← Functor.map_mul]
  exact congrArg (fun f ↦ θ.hom.app (W ⊗ W) ≫ P'.fibreFunctor.map f)
    (map_mul_cotensorEvaluation F hq hlim hqF hlim' (fst W W) (snd W W))

/-- **The pullback at a vertex.** The value at `z` of the pullback of the group object
`g ^ Sⁿ⁺¹ ⟶ g` along `e : s ⟶ g` is the pullback of the group object `g(z) ^ Sⁿ⁺¹ ⟶ g(z)` along
`e(z)`. -/
private theorem exists_iso_fibreAt (hC : AdmitsFiniteColimits C.op)
    [CartesianMonoidalCategory C.HomotopyCategory] {s g : ((ihom Z).obj C) _⦋0⦌}
    [CartesianMonoidalCategory (simplicialOvercategory
      (SSet.const g : (Δ[0] : SSet.{u}) ⟶ (ihom Z).obj C)).HomotopyCategory] {e : Edge s g}
    (P : SlicePullback (SSet.const s) (SSet.const g) (SSet.yonedaEquiv.symm e.edge))
    {n : ℕ} {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ (ihom Z).obj C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const g) (hlim : IsLimitDiagram q) (z : Z _⦋0⦌)
    (hlim' : IsLimitDiagram (q ≫ evalAtVertex z C)) [(P.fibreFunctorAt z).Monoidal]
    {x s' : C _⦋0⦌} (hx : (evalAtVertex z C).app (op ⦋0⦌) g = x) {e' : Edge s' x}
    (he : (e.map (evalAtVertex z C)).edge = e'.edge)
    [CartesianMonoidalCategory (simplicialOvercategory
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory]
    (P' : SlicePullback (SSet.const s') (SSet.const x) (SSet.yonedaEquiv.symm e'.edge))
    [P'.fibreFunctor.Monoidal]
    {q' : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ C}
    (hq' : simplicialJoinInr _ _ ≫ q' = SSet.const x) (hqlim' : IsLimitDiagram q') :
    letI := functorSimplicialSet_quasicategory Z C
    letI := sphereEvaluationGrpObj hq hlim
    letI := sphereEvaluationGrpObj hq' hqlim'
    letI := (P.fibreFunctorAt z).monObjObj
      (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1))))
    letI := P'.fibreFunctor.monObjObj
      (HomotopyCategory.mk (cotensorEvaluation q' hq' (boundaryLastVertex (n + 1))))
    ∃ i : (P.fibreFunctorAt z).obj
        (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1)))) ≅
      P'.fibreFunctor.obj
        (HomotopyCategory.mk (cotensorEvaluation q' hq' (boundaryLastVertex (n + 1)))),
      IsMonHom i.hom := by
  subst hx
  let F := evalAtVertex z C
  have : ((ihom Z).obj C).Quasicategory := functorSimplicialSet_quasicategory Z C
  have hF (S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom Z).obj C) (hS : IsPullbackSquare S) :
      IsPullbackSquare (S ≫ F) :=
    SliceClassification.isPullbackSquare_evaluation (isCartesianFibration_of_admits hC) hS z
  have hqF : simplicialJoinInr _ _ ≫ q ≫ F = SSet.const (F.app (op ⦋0⦌) g) := by
    rw [← Category.assoc, hq, SSet.const_comp]
  let _ := sphereEvaluationGrpObj hq hlim
  let _ := sphereEvaluationGrpObj hq' hqlim'
  let _ := sphereEvaluationGrpObj hqF hlim'
  let W := HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1)))
  let W₁ := HomotopyCategory.mk (cotensorEvaluation (q ≫ F) hqF (boundaryLastVertex (n + 1)))
  let _ := (P.fibreFunctorAt z).monObjObj W
  let _ := P'.fibreFunctor.monObjObj W₁
  let _ := P'.fibreFunctor.monObjObj
    (HomotopyCategory.mk (cotensorEvaluation q' hq' (boundaryLastVertex (n + 1))))
  obtain ⟨θ₀⟩ := (P.areHomotopic_pointSliceMap F hF he P').nonempty_mapHomotopyCategory_iso
  let Φ := mapHomotopyCategory (pointSliceMap F g)
  let θ : P.fibreFunctorAt z ≅ Φ ⋙ P'.fibreFunctor :=
    (IntervalCorrespondence.mapHomotopyCategoryCompIso _ _).symm ≪≫ θ₀ ≪≫
      IntervalCorrespondence.mapHomotopyCategoryCompIso _ _
  let ε : Φ.obj W ≅ W₁ := eqToIso (congrArg HomotopyCategory.mk
    (pointSliceMap_cotensorEvaluation F hq hqF (boundaryLastVertex (n + 1))))
  let i₁ : (P.fibreFunctorAt z).obj W ≅ P'.fibreFunctor.obj W₁ :=
    θ.app W ≪≫ P'.fibreFunctor.mapIso ε
  have h₁ : IsMonHom i₁.hom := isMonHom_fibreAt_natIso P hq hlim z hqF hlim' P' θ
  obtain ⟨i₂, h₂⟩ := exists_iso_cotensorEvaluation hqF hlim' hq' hqlim'
  exact ⟨i₁ ≪≫ P'.fibreFunctor.mapIso i₂, inferInstanceAs
    (IsMonHom (i₁.hom ≫ P'.fibreFunctor.map i₂.hom))⟩

end Comparison

/-! ### Eilenberg-MacLane objects of degree at least two -/

section EilenbergMacLane

variable {C : SSet.{u}} [C.Quasicategory] [CartesianMonoidalCategory (discreteObjectsCategory C)]
  [BraidedCategory (discreteObjectsCategory C)] [CartesianMonoidalCategory C.HomotopyCategory]
  (hC : ConnectivityAmbient C)
  (hEffective : ∀ U : SimplicialObjectIn C, IsGroupoidObject U → IsEffectiveGroupoid U) (n : ℕ)

private theorem conj_eq {A : Type*} [Category* A] {X X' Y Y' V V' : A} (a : X ≅ Y) (a' : X' ≅ Y')
    (i : Y ≅ V) (i' : Y' ≅ V') {φ : X ⟶ X'} {ψ : Y ⟶ Y'} (h : φ ≫ a'.hom = a.hom ≫ ψ) :
    (a ≪≫ i).inv ≫ φ ≫ (a' ≪≫ i').hom = i.inv ≫ ψ ≫ i'.hom := by
  rw [Iso.trans_hom, Iso.trans_inv, reassoc_of% h, Category.assoc, Iso.inv_hom_id_assoc]

private theorem isMonHom_comp {A : Type*} [Category* A] [MonoidalCategory A] {X Y V : A}
    [MonObj X] [MonObj Y] [MonObj V] {f : X ⟶ Y} {g : Y ⟶ V} (hf : IsMonHom f)
    (hg : IsMonHom g) : IsMonHom (f ≫ g) :=
  inferInstance

private theorem isMonHom_natTrans_app {A B : Type*} [Category* A] [Category* B]
    [CartesianMonoidalCategory A] [CartesianMonoidalCategory B] {E E' : A ⥤ B} [E.Monoidal]
    [E'.Monoidal] (σ : E ⟶ E') (M : A) [MonObj M] :
    letI := E.monObjObj M
    letI := E'.monObjObj M
    IsMonHom (σ.app M) :=
  ((Functor.mapMonNatTrans σ).app (Mon.mk M)).isMonHom_hom

/-- **The group structure of `πₙ₊₂`, naturally.** Let `x` be the functor `(1 ⟶ x) ↦ x` on
`EM_{n+2}(C)`, an object of `Fun(EM_{n+2}(C), C)`, and let `q` be a limit cone which computes the
cotensor `x ^ Sⁿ⁺²`, a group object of the slice over `x`. Let `m : EM_{n+2}(C) ⟶ C` be the functor
which underlies its pullback along the base points `1 ⟶ x`. Then the functor to `CommGrp(Disc C)` of
[HTT Proposition 7.2.2.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=746) is naturally
isomorphic to `m` by an isomorphism whose value at every `z` is a homomorphism. -/
theorem exists_natIso_eilenbergMacLaneCommGrpFunctor [(discreteObjectsInclusion C).Monoidal]
    [CartesianMonoidalCategory (simplicialOvercategory (SSet.const
      (functionSpaceVertexEquiv _ C (Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects
        (C := C) (n + 2)) ≫ pointedObjectsTarget C)) : (Δ[0] : SSet.{u}) ⟶
      (ihom (eilenbergMacLaneObjects C (n + 2) : SSet.{u})).obj C)).HomotopyCategory]
    (P : SlicePullback (SSet.const _) (SSet.const _) (SSet.yonedaEquiv.symm
      (basePointEdge (Subcomplex.homOfLE
        (eilenbergMacLaneObjects_le_pointedObjects (C := C) (n + 2)))).edge))
    [∀ z, (P.fibreFunctorAt z).Monoidal]
    {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1 + 1] : SSet.{u}) ⟶
      (ihom (eilenbergMacLaneObjects C (n + 2) : SSet.{u})).obj C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const _) (hlim : IsLimitDiagram q)
    (m : (eilenbergMacLaneObjects C (n + 2) : SSet.{u}) ⟶ C)
    (hm : functionSpaceVertexEquiv _ C m =
      (simplicialOvercategoryProjection _).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌)
        (cotensorEvaluation q hq (boundaryLastVertex (n + 1 + 1))))) :
    letI := functorSimplicialSet_quasicategory (eilenbergMacLaneObjects C (n + 2) : SSet.{u}) C
    letI := sphereEvaluationGrpObj hq hlim
    ∃ A : eilenbergMacLaneCommGrpFunctor hC hEffective n ⋙ CommGrp.forget _ ⋙
        discreteObjectsInclusion C ≅ mapHomotopyCategory m,
      ∀ (z : (eilenbergMacLaneObjects C (n + 2) : SSet.{u}) _⦋0⦌)
        (h : (mapHomotopyCategory m).obj (HomotopyCategory.mk z) = (P.fibreFunctorAt z).obj
          (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1 + 1))))),
        letI := (discreteObjectsInclusion C).monObjObj
          ((eilenbergMacLaneCommGrpFunctor hC hEffective n).obj (HomotopyCategory.mk z)).X
        letI := (P.fibreFunctorAt z).monObjObj
          (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1 + 1))))
        IsMonHom (M := (discreteObjectsInclusion C).obj
          ((eilenbergMacLaneCommGrpFunctor hC hEffective n).obj (HomotopyCategory.mk z)).X)
          (N := (P.fibreFunctorAt z).obj
            (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1 + 1)))))
          (A.hom.app (HomotopyCategory.mk z) ≫ eqToHom h) := by
  let Z : SSet.{u} := eilenbergMacLaneObjects C (n + 2)
  let G : Z ⟶ (pointedObjects C : SSet.{u}) :=
    Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (n + 2))
  have hC' := hC.admitsFiniteColimits_op
  have : Z.Quasicategory := fullSubcategory_quasicategory _
  have : ((ihom Z).obj C).Quasicategory := functorSimplicialSet_quasicategory Z C
  obtain ⟨κ, h⟩ := hlim.exists_isConstantConeMorphism hq
  let _ := sphereEvaluationGrpObj hq hlim
  let W := HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1 + 1)))
  let _ (z : Z _⦋0⦌) : MonObj ((P.fibreFunctorAt z).obj W) := (P.fibreFunctorAt z).monObjObj W
  -- The underlying functor of `Ωⁿ⁺²` is the pullback of the evaluation of the cotensor.
  obtain ⟨-, j, -⟩ := isEquivalentArrow_constantPoint_iteratedLoopObject
    (hL := hC.hasZeroTruncationLimits) hC' (n + 2) G (boundaryLastVertex (n + 1 + 1)) h hlim P
  have hh : AreHomotopic ((G ≫ iteratedLoopObject C hC.hasZeroTruncationLimits (n + 2)) ≫
      pointedObjectsTarget C) m :=
    (areHomotopic_iff_nonempty_iso _ _).2
      ⟨j.symm ≪≫ eqToIso (congrArg HomotopyCategory.mk hm.symm)⟩
  obtain ⟨A₀⟩ := hh.nonempty_mapHomotopyCategory_iso
  obtain ⟨A₁⟩ := nonempty_iso_underlying hC hEffective n
  let A := A₁ ≪≫ A₀
  have hobj (z : Z _⦋0⦌) : HomotopyCategory.mk (m.app (op ⦋0⦌) z) = (P.fibreFunctorAt z).obj W :=
    congrArg HomotopyCategory.mk
      (((evalAtVertex_app_functionSpaceVertexEquiv m z).symm).trans (congrArg _ hm))
  let α (z : Z.HomotopyCategory) : (discreteObjectsInclusion C).obj
      ((eilenbergMacLaneCommGrpFunctor hC hEffective n).obj z).X ≅
        (P.fibreFunctorAt (HomotopyCategory.objEquiv z)).obj W :=
    A.app z ≪≫ eqToIso (hobj (HomotopyCategory.objEquiv z))
  have hF := isEquivalence_eilenbergMacLaneCommGrpFunctor hC hEffective n
  refine ⟨A, fun z _ ↦ ?_⟩
  exact isMonHom_of_natural (eilenbergMacLaneCommGrpFunctor hC hEffective n)
    (discreteObjectsInclusion C)
    (fun z ↦ (P.fibreFunctorAt (HomotopyCategory.objEquiv z)).obj W) α (by
      intro z w f
      induction z using HomotopyCategory.rec with | mk z => ?_
      induction w using HomotopyCategory.rec with | mk w => ?_
      obtain ⟨f, rfl⟩ := SliceClassification.exists_homMk_eq f
      obtain ⟨σ, hσ⟩ := exists_natTrans_evalAtVertex (C := C) f
      have h₁ : (α (HomotopyCategory.mk z)).inv ≫ (discreteObjectsInclusion C).map
          ((eilenbergMacLaneCommGrpFunctor hC hEffective n).map (homMk f)).hom.hom.hom ≫
            (α (HomotopyCategory.mk w)).hom =
          eqToHom (hobj z).symm ≫ homMk (f.map m) ≫ eqToHom (hobj w) := by
        have h : (discreteObjectsInclusion C).map
            ((eilenbergMacLaneCommGrpFunctor hC hEffective n).map (homMk f)).hom.hom.hom ≫
              A.hom.app (HomotopyCategory.mk w) =
            A.hom.app (HomotopyCategory.mk z) ≫ homMk (f.map m) := A.hom.naturality (homMk f)
        exact conj_eq (A.app (HomotopyCategory.mk z)) (A.app (HomotopyCategory.mk w))
          (eqToIso (hobj z)) (eqToIso (hobj w)) h
      rw [h₁]
      exact hσ m _ hm ▸ isMonHom_natTrans_app (E := P.fibreFunctorAt z) (E' := P.fibreFunctorAt w)
        (Functor.whiskerLeft P.fibreFunctor σ) W) (HomotopyCategory.mk z)

/-- The value at `z : 1 ⟶ x` of the functor to `CommGrp(Disc C)` is the pullback along `z` of the
group object `x ^ Sⁿ⁺² ⟶ x`. The morphism `z` is given as an edge `e : s ⟶ x`. -/
private theorem exists_iso_cotensorEvaluation_commGrp
    [(discreteObjectsInclusion C).Monoidal]
    (z : (eilenbergMacLaneObjects C (n + 2) : SSet.{u}) _⦋0⦌) {s x : C _⦋0⦌} {e : Edge s x}
    (he : (arrowVertexEdge z.1).edge = e.edge)
    [CartesianMonoidalCategory (simplicialOvercategory
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory]
    (P : SlicePullback (SSet.const s) (SSet.const x) (SSet.yonedaEquiv.symm e.edge))
    [P.fibreFunctor.Monoidal]
    {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1 + 1] : SSet.{u}) ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q) :
    letI := sphereEvaluationGrpObj hq hlim
    letI := (discreteObjectsInclusion C).monObjObj
      ((eilenbergMacLaneCommGrpFunctor hC hEffective n).obj (HomotopyCategory.mk z)).X
    letI := P.fibreFunctor.monObjObj
      (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1 + 1))))
    ∃ i : (discreteObjectsInclusion C).obj
        ((eilenbergMacLaneCommGrpFunctor hC hEffective n).obj (HomotopyCategory.mk z)).X ≅
      P.fibreFunctor.obj
        (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1 + 1)))),
      IsMonHom i.hom := by
  let Z : SSet.{u} := eilenbergMacLaneObjects C (n + 2)
  let G : Z ⟶ (pointedObjects C : SSet.{u}) :=
    Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (n + 2))
  let g : ((ihom Z).obj C) _⦋0⦌ := functionSpaceVertexEquiv Z C (G ≫ pointedObjectsTarget C)
  have hC' := hC.admitsFiniteColimits_op
  have : Z.Quasicategory := fullSubcategory_quasicategory _
  have : ((ihom Z).obj C).Quasicategory := functorSimplicialSet_quasicategory Z C
  have : (simplicialOvercategory
      (SSet.const g : (Δ[0] : SSet.{u}) ⟶ (ihom Z).obj C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hs := isFinal_basePointEdge_source G
  obtain ⟨P₀⟩ := nonempty_slicePullback
    (SliceClassification.isCartesianFibration_arrowEndpoint_functor
      (isCartesianFibration_of_admits hC') Z) (basePointEdge G)
  obtain ⟨q₀, hq₀, hlim₀, hq₀'⟩ := exists_pointwiseLimitDiagram
    (SSet.const g : (∂Δ[n + 1 + 1 + 1] : SSet.{u}) ⟶ (ihom Z).obj C) fun z ↦
      exists_isLimitDiagram_of_admitsFiniteColimits_op hC' (∂Δ[n + 1 + 1 + 1] : SSet.{u})
        (SSet.const g ≫ evalAtVertex z _)
  have hprod := hasFiniteProductDiagrams_overcategory
    (FunctorFilteredColimits.admitsFiniteLimits_functor Z C hC') g
  have := hprod.hasFiniteProducts
  let _ : CartesianMonoidalCategory (simplicialOvercategory
      (SSet.const g : (Δ[0] : SSet.{u}) ⟶ (ihom Z).obj C)).HomotopyCategory :=
    .ofHasFiniteProducts
  have (z : Z _⦋0⦌) := preservesFiniteProducts_fibreAt hC' hs P₀ z
  let _ (z : Z _⦋0⦌) : (P₀.fibreFunctorAt z).Monoidal := .ofChosenFiniteProducts _
  let _ := sphereEvaluationGrpObj hq₀ hlim₀
  let W := HomotopyCategory.mk (cotensorEvaluation q₀ hq₀ (boundaryLastVertex (n + 1 + 1)))
  obtain ⟨m, hm⟩ := (functionSpaceVertexEquiv Z C).surjective
    ((simplicialOvercategoryProjection _).app (op ⦋0⦌) (P₀.functor.app (op ⦋0⦌)
      (cotensorEvaluation q₀ hq₀ (boundaryLastVertex (n + 1 + 1)))))
  obtain ⟨A, hA⟩ := exists_natIso_eilenbergMacLaneCommGrpFunctor hC hEffective n P₀
    hq₀ hlim₀ m hm
  have hz : HomotopyCategory.mk (m.app (op ⦋0⦌) z) = (P₀.fibreFunctorAt z).obj W :=
    congrArg HomotopyCategory.mk
      (((evalAtVertex_app_functionSpaceVertexEquiv m z).symm).trans (congrArg _ hm))
  let _ (z : Z _⦋0⦌) : MonObj ((P₀.fibreFunctorAt z).obj W) := (P₀.fibreFunctorAt z).monObjObj W
  have hα := hA z hz
  have hx : (G ≫ pointedObjectsTarget C).app (op ⦋0⦌) z = x := by
    rw [← e.tgt_eq, ← he, (arrowVertexEdge z.1).tgt_eq]
    rfl
  obtain ⟨i, hi⟩ := exists_iso_fibreAt hC' P₀ hq₀ hlim₀ z (hq₀' z)
    ((evalAtVertex_app_functionSpaceVertexEquiv (G ≫ pointedObjectsTarget C) z).trans hx)
    ((map_basePointEdge_edge G z).trans he) P hq hlim
  let _ := sphereEvaluationGrpObj hq hlim
  let _ := (discreteObjectsInclusion C).monObjObj
    ((eilenbergMacLaneCommGrpFunctor hC hEffective n).obj (HomotopyCategory.mk z)).X
  let _ := P.fibreFunctor.monObjObj
    (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1 + 1))))
  exact ⟨(A.app (HomotopyCategory.mk z) ≪≫ eqToIso hz) ≪≫ i, isMonHom_comp hα hi⟩

end EilenbergMacLane

/-! ### Homotopy groups in an ∞-topos -/

section InfinityTopos

variable {X : SSet.{u + 1}} [X.Quasicategory] {s x : X _⦋0⦌} {e : Edge s x}

/-- **Base change of the truncation.** Let `s` be final. The pullback along `s ⟶ x` of a
`0`-truncation `τ : a ⟶ t` in the slice over `x` is a `0`-truncation in `X`. -/
private theorem isLocalizationMorphism_arrow (hX : IsInfinityTopos.{u, u + 1} X)
    (hs : IsFinal X s)
    (P : SlicePullback (SSet.const s) (SSet.const x) (SSet.yonedaEquiv.symm e.edge))
    {a t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {τ : Edge a t}
    (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ.edge)) :
    IsLocalizationMorphism (truncatedObjectProperty 0 X)
      (SSet.yonedaEquiv.symm (P.arrow τ).edge) := by
  have : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have ht : IsTruncatedObject 0 t := ((isLocalizationMorphism_zero_iff_bijective τ).1 hτ).1
  have hq : IsTruncatedMorphism 0 (overVertexEdgeStruct x t) := by
    rw [isTruncatedMorphism_iff_isTruncatedObject_overcategory,
      overcategoryVertex_overVertexEdgeStruct]
    exact ht
  have h : IsPullbackObject (homMk e) (homMk (overVertexEdgeStruct x t))
      ((simplicialOvercategoryProjection _).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t)) :=
    (((isPullbackSquare_swap _).2 (P.isPullbackSquare_objectSquare t)).isPullbackObject
      (P.isSquareWithSides_objectSquare t).swapSelfProduct).symm
  have hN : IsNConnective 1 (τ.map (simplicialOvercategoryProjection _)) :=
    hX.isNConnective_map_of_isLocalizationMorphism_zero τ hτ
  exact hX.connectivityAmbient.isLocalizationMorphism_of_isPullbackObject hs h hq hN
    ((isPullbackSquare_swap _).2 (P.isPullbackSquare_morphismSquare _))
    (P.isSquareWithSides_morphismSquare τ).swapSelfProduct
    (Iso.refl _) (Category.id_comp _).symm

variable [CartesianMonoidalCategory (discreteObjectsCategory X)]
  [BraidedCategory (discreteObjectsCategory X)] [CartesianMonoidalCategory X.HomotopyCategory]
  [CartesianMonoidalCategory
    (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
  [(discreteObjectsInclusion X).Monoidal]

/-- **HTT Proposition 7.2.2.12, clause (3), the values.** Let `v : 1 ⟶ x` be an Eilenberg-MacLane
object of degree `n + 2` of an ∞-topos, given as an edge `e : s ⟶ x`. Let `t` be the homotopy group
`πₙ₊₂(x)` of [HTT Definition 6.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=676), the
`0`-truncation `τ : x ^ Sⁿ⁺² ⟶ t` in the slice over `x`, with the group structure for which `τ` is a
homomorphism. Then the commutative group object of `Disc X` which belongs to `v` is the pullback of
the group object `t` along `v`. -/
theorem IsInfinityTopos.nonempty_iso_eilenbergMacLaneToCommGrp (hX : IsInfinityTopos.{u, u + 1} X)
    {n : ℕ} (v : (eilenbergMacLaneObjects X (n + 2) : SSet.{u + 1}) _⦋0⦌)
    (he : (arrowVertexEdge v.1).edge = e.edge)
    (P : SlicePullback (SSet.const s) (SSet.const x) (SSet.yonedaEquiv.symm e.edge))
    [P.fibreFunctor.Monoidal]
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1 + 1 + 1] : SSet.{u + 1}) ⟶ X}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q)
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {τ : Edge (cotensorEvaluation q hq (boundaryLastVertex (n + 1 + 1))) t}
    (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ.edge))
    [GrpObj (HomotopyCategory.mk t)]
    (hG : letI := sphereEvaluationGrpObj hq hlim; IsMonHom (homMk τ)) :
    Nonempty ((discreteObjectsInclusion X).mapGrp.obj
        (nerveEquiv ((eilenbergMacLaneToCommGrp hX.connectivityAmbient
          (SiteSheafUniversalProperty.giraud hX).2.2.2 n).app (op ⦋0⦌) v)).toGrp ≅
      P.fibreFunctor.mapGrp.obj ⟨HomotopyCategory.mk t⟩) := by
  let _ := sphereEvaluationGrpObj hq hlim
  let W := HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1 + 1)))
  have hs : IsFinal X s := by
    have h : s = (arrowEndpoint X 0).app (op ⦋0⦌) v.1 := by
      rw [← e.src_eq, ← he, (arrowVertexEdge v.1).src_eq]
    rw [h]
    exact isFinal_of_mem_pointedObjects (eilenbergMacLaneObjects_le_pointedObjects (n + 2) _ v.2)
  obtain ⟨i, hi⟩ := exists_iso_cotensorEvaluation_commGrp hX.connectivityAmbient
    (SiteSheafUniversalProperty.giraud hX).2.2.2 n v he P hq hlim
  have hA := transposed_obj (E := Cat.of (CommGrp (discreteObjectsCategory X)))
    (eilenbergMacLaneToCommGrp hX.connectivityAmbient
      (SiteSheafUniversalProperty.giraud hX).2.2.2 n) v
  have hiso : IsIso (P.fibreFunctor.map (homMk τ)) := by
    have h := isLocalizationMorphism_arrow hX hs P hτ
    refine isIso_homMk_of_isLocalizationMorphism_zero h ?_
    exact isTruncatedObject_of_iso_discrete _ i
  let j := i ≪≫ @asIso _ _ _ _ _ hiso
  have hj : letI := P.fibreFunctor.monObjObj (HomotopyCategory.mk t)
      letI := (discreteObjectsInclusion X).monObjObj
        ((eilenbergMacLaneCommGrpFunctor hX.connectivityAmbient
          (SiteSheafUniversalProperty.giraud hX).2.2.2 n).obj
          (HomotopyCategory.mk v)).X
      IsMonHom j.hom := by
    let _ := P.fibreFunctor.monObjObj W
    let _ := P.fibreFunctor.monObjObj (HomotopyCategory.mk t)
    let _ := (discreteObjectsInclusion X).monObjObj
        ((eilenbergMacLaneCommGrpFunctor hX.connectivityAmbient
          (SiteSheafUniversalProperty.giraud hX).2.2.2 n).obj
          (HomotopyCategory.mk v)).X
    have := hG
    have h : IsMonHom (P.fibreFunctor.map (homMk τ)) := inferInstance
    exact isMonHom_comp hi h
  exact ⟨eqToIso (congrArg (fun A : CommGrp (discreteObjectsCategory X) ↦
    (discreteObjectsInclusion X).mapGrp.obj A.toGrp) hA.symm) ≪≫
      Grp.mkIso j hj.one_hom hj.mul_hom⟩

/-- **HTT Proposition 7.2.2.12, clause (3).** Let `X` be an ∞-topos and `n ≥ 0`. There is an
equivalence `F` from `EM_{n+2}(X)` to the nerve of the category of commutative group objects of
`Disc X`, whose value at `v : 1 ⟶ x` is the homotopy group `πₙ₊₂(x)` with its group structure: for
every homotopy group `(t, b)` of `x` in the sense of
[HTT Definition 6.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=676), the object `t`
has the group structure given by a `0`-truncation `τ : x ^ Sⁿ⁺² ⟶ t`, with unit `b`, and `F(v)` is
the pullback along `v` of this group object. The isomorphism is stated for each `v` separately. The
functor `F` is `eilenbergMacLaneToCommGrp`; see `exists_natIso_eilenbergMacLaneCommGrpFunctor` for
the naturality in `v` before the truncation,
`IsInfinityTopos.exists_homotopyGroupFunctor_commGrp_natural` for the functor `πₙ₊₂`, and
`exists_iso_eilenbergMacLaneToCommGrp_comultiplication` for the description of the multiplication of
`t` by the comultiplication of the sphere. -/
theorem IsInfinityTopos.exists_homotopyGroupFunctor_commGrp (hX : IsInfinityTopos.{u, u + 1} X)
    (n : ℕ) :
    ∃ F : (eilenbergMacLaneObjects X (n + 2) : SSet.{u + 1}) ⟶
        nerve (CommGrp (discreteObjectsCategory X)),
      SimplicialMap.IsCategoricalEquivalence F ∧
      ∀ (v : (eilenbergMacLaneObjects X (n + 2) : SSet.{u + 1}) _⦋0⦌)
        [CartesianMonoidalCategory (simplicialOvercategory (SSet.const ((arrowEndpoint X 1).app
          (op ⦋0⦌) v.1) : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
        (P : SlicePullback (SSet.const _) (SSet.const _)
          (SSet.yonedaEquiv.symm (arrowVertexEdge v.1).edge)) [P.fibreFunctor.Monoidal]
        (k : (∂Δ[n + 1 + 1 + 1] : SSet.{u + 1}) _⦋0⦌)
        {t : (simplicialOvercategory (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) v.1) :
          (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
        {b : Edge (overcategoryVertex (Edge.id _)) t} (_ : IsSphereHomotopyGroup (n + 2) k b)
        {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1 + 1 + 1] : SSet.{u + 1}) ⟶ X}
        (hq : simplicialJoinInr _ _ ≫ q = SSet.const _) (hlim : IsLimitDiagram q),
        letI := sphereEvaluationGrpObj hq hlim
        ∃ (_ : GrpObj (HomotopyCategory.mk t))
          (τ : Edge (cotensorEvaluation q hq (boundaryLastVertex (n + 1 + 1))) t),
          IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ.edge) ∧
          IsMonHom (homMk τ) ∧ homMk b = toUnit _ ≫ η[HomotopyCategory.mk t] ∧
          Nonempty ((discreteObjectsInclusion X).mapGrp.obj
              (nerveEquiv (F.app (op ⦋0⦌) v)).toGrp ≅
            P.fibreFunctor.mapGrp.obj ⟨HomotopyCategory.mk t⟩) := by
  refine ⟨_, hX.isCategoricalEquivalence_eilenbergMacLaneToCommGrp n, ?_⟩
  intro v _ P _ k t b hb q hq hlim
  obtain ⟨G, τ, hτ, hG, hη⟩ := hb.exists_grpObj hX hq hlim
  exact ⟨G, τ, hτ, hG, hη, hX.nonempty_iso_eilenbergMacLaneToCommGrp v rfl P hq hlim hτ hG⟩

/-- **HTT Proposition 7.2.2.12, clause (3), the values with the multiplication of HTT.** Let
`v : 1 ⟶ x` be an Eilenberg-MacLane object of degree `n + 2` of an ∞-topos, given as an edge
`e : s ⟶ x`, and let `(t, b)` be the homotopy group `πₙ₊₂(x)`. Let `c` represent the
comultiplication of the sphere `Sⁿ⁺²`, with values in the wedge `W`. There are a group structure on
`t` with unit `b`, a `0`-truncation `τ : x ^ Sⁿ⁺² ⟶ t` which is a homomorphism, and a map
`m : x ^ W ⟶ x ^ Sⁿ⁺²` induced by the comultiplication, such that

- the multiplication of `t` is the only map `ν : t ⊗ t ⟶ t` for which the composite
  `x ^ W ≅ x ^ Sⁿ⁺² ⊗ x ^ Sⁿ⁺² ⟶ t ⊗ t ⟶ t` is `m ≫ τ`;
- the commutative group object of `Disc X` which belongs to `v` under the equivalence
  `eilenbergMacLaneToCommGrp` is the pullback of the group object `t` along `v`. -/
theorem IsInfinityTopos.exists_iso_eilenbergMacLaneToCommGrp_comultiplication
    (hX : IsInfinityTopos.{u, u + 1} X)
    {n : ℕ} (v : (eilenbergMacLaneObjects X (n + 2) : SSet.{u + 1}) _⦋0⦌)
    (he : (arrowVertexEdge v.1).edge = e.edge)
    (P : SlicePullback (SSet.const s) (SSet.const x) (SSet.yonedaEquiv.symm e.edge))
    [P.fibreFunctor.Monoidal]
    {k : (∂Δ[n + 1 + 1 + 1] : SSet.{u + 1}) _⦋0⦌}
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id x)) t} (hb : IsSphereHomotopyGroup (n + 2) k b)
    {W R : SSet.{u + 1}} [R.KanComplex] {r : R _⦋0⦌}
    {i₁ i₂ : (∂Δ[n + 1 + 1 + 1] : SSet.{u + 1}) ⟶ W} {j : W ⟶ R}
    {c : (∂Δ[n + 1 + 1 + 1] : SSet.{u + 1}) ⟶ R} (h : IsSphereComultiplication i₁ i₂ j r c)
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1 + 1 + 1] : SSet.{u + 1}) ⟶ X}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q) :
    letI := sphereEvaluationGrpObj hq hlim
    ∃ (_ : GrpObj (HomotopyCategory.mk t))
      (τ : Edge (cotensorEvaluation q hq (boundaryLastVertex (n + 1 + 1))) t)
      (p : simplicialJoin (Δ[0] : SSet.{u + 1}) W ⟶ X)
      (hp : simplicialJoinInr _ _ ≫ p = SSet.const x) (hplim : IsLimitDiagram p)
      (m : HomotopyCategory.mk (cotensorEvaluation p hp
        (i₁.app (op ⦋0⦌) (boundaryLastVertex (n + 1 + 1)))) ⟶
          HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1 + 1)))),
      IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ.edge) ∧
      IsMonHom (homMk τ) ∧ homMk b = toUnit _ ≫ η[HomotopyCategory.mk t] ∧
      IsCotensorMap hp hplim hq hlim j h.inl_app c h.comul_app m ∧
      (∀ ν : HomotopyCategory.mk t ⊗ HomotopyCategory.mk t ⟶ HomotopyCategory.mk t,
        lift (cotensorMap hp hq hlim i₁ rfl) (cotensorMap hp hq hlim i₂ h.inr_vertex) ≫
          (homMk τ ⊗ₘ homMk τ) ≫ ν = m ≫ homMk τ ↔ ν = μ[HomotopyCategory.mk t]) ∧
      Nonempty ((discreteObjectsInclusion X).mapGrp.obj
          (nerveEquiv ((eilenbergMacLaneToCommGrp hX.connectivityAmbient
            (SiteSheafUniversalProperty.giraud hX).2.2.2 n).app (op ⦋0⦌) v)).toGrp ≅
        P.fibreFunctor.mapGrp.obj ⟨HomotopyCategory.mk t⟩) := by
  obtain ⟨G, τ, p, hp, hplim, m, hτ, hG, hη, hm, -, hν⟩ :=
    hb.exists_grpObj_comultiplication hX h hq hlim
  exact ⟨G, τ, p, hp, hplim, m, hτ, hG, hη, hm, hν,
    hX.nonempty_iso_eilenbergMacLaneToCommGrp v he P hq hlim hτ hG⟩

end InfinityTopos

end

end HigherToposTheory
