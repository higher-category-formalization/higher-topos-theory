module

public import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionPointwiseFormulas
public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter6.SheafPlusUniversalProperty

import HigherToposTheory.Chapter5.PresheafRestrictionAdjunction
import all HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import all HigherToposTheory.Chapter6.SheafPlusUniversalProperty
import all HigherToposTheory.Chapter6.SheafPlusUnit
import all HigherToposTheory.Chapter4.PushoutPasting


/-!
# The presheaf `F₀` of limits over pulled-back sieves

Formalization of part of
[HTT Remark 6.2.2.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=600)
(April 9, 2017, printed p. 582). Let `C` be an ∞-category, `F : Cᵒᵖ ⟶ 𝒮` a presheaf, `c` a vertex
of `C` and `S = C⁽⁰⁾_{/c} ⊆ C_{/c}` a sieve.

- `sievePullbackCovFunctor`, `sievePullbackSection`: for a covering sieve `S`, the map
  `σ : C_{/c} ⟶ Cov(C)`, `(f : d ⟶ c) ↦ (d, f^* S)`, over the projection `C_{/c} ⟶ C`
  (`sievePullbackSection_covForget`). The covering sieve selected by `σ(f)` is
  `ObjectSieve.pullback f S` (`sigma_coverObjectSieve_sievePullbackSection`).
- `sieveLimitFunctor`, `sieveLimitPresheaf` (**the functor `F₀`**): `F₀ = σ^* π_* e^* F`, a presheaf
  on `C_{/c}`, functorial in `F`.
- `isSieveLimit_sieveLimitPresheaf` (**the printed formula**): `F₀(f)` is the apex of a limit
  cone in `spaces` over `E ↦ F(E)` on the pullback sieve `f^* C⁽⁰⁾_{/c} ⊆ C_{/d}`:
  `F₀(f) ≃ lim_{E ∈ f^* C⁽⁰⁾_{/c}} F(E)`. The proof uses the pointwise formula for `π_*`
  (HTT Remark 6.2.2.10, `exists_limitDiagram_projectionRightExtension_sieve`).
- `chaoticInfinityGrothendieckTopology`, `sieveLimitPresheafOfSieve`,
  `isSieveLimit_sieveLimitPresheafOfSieve`: the remark starts with an arbitrary sieve. Every sieve
  covers in the chaotic topology, so the construction gives `F₀` with the printed values for every
  sieve.
- `sieveLimitToPlusHomotopy`, `sieveLimitToPlus` (**the transformation `F₀ ⟶ F†|_{C_{/c}}`**): the
  restriction along `σ` of the unit of `ρ! ⊣ ρ^*` (the unit `CoveringSievePlus.forgetAdjunctionUnit`
  used by HTT Remark 6.2.2.13) at `π_* e^* F`.
- `restrictHomotopy`: a homotopy `a ⟹ b` of maps `X ⟶ Y` gives a homotopy `b^* ⟹ a^*` of
  restriction maps `P(Y) ⟶ P(X)`; `restrictHomotopy_whiskerLeft_of_comp_eq_fst` says it is constant
  on presheaves restricted along `q` when the homotopy becomes constant after `q`.
- `sieveComparisonFunctor`, `sieveComparisonHomotopy`: the natural transformation `σ ⟶ s ∘ p` of
  maps `C_{/c} ⟶ Cov(C)`, `(d, f^* S) ⟶ (d, ⊤)`, where `p : C_{/c} ⟶ C` is the projection and `s`
  is the maximal-cover section `CoveringSievePlus.maximalCoverSection` of HTT Remark 6.2.2.13.
- `restrictToSieveLimit` (**the transformation `F|_{C_{/c}} ⟶ F₀`**), a morphism in the homotopy
  category of `P(C_{/c})`: the restricted inverse of `s^* π_* e^* F ≃ F`, followed by the component
  of `restrictHomotopy` of `σ ⟶ s ∘ p` at `π_* e^* F`.
- `restrictToSieveLimit_comp_sieveLimitToPlus` (**the composite**): `F|_{C_{/c}} ⟶ F₀ ⟶ F†|_{C_{/c}}`
  is the restriction to `C_{/c}` of the unit `F ⟶ F†` of HTT Remark 6.2.2.13
  (`CoveringSievePlus.plusUnitAt`), in the homotopy category of `P(C_{/c})`.

Not formalized here: the commutative diagram comparing `F(C) ⟶ F₀(C) ⟶ F†(C)` with the induced maps
of limits over the sieve, and its middle vertical equivalence.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.CoveringSievePlus
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : SSet.{u}} [C.Quasicategory]

omit [C.Quasicategory] in
theorem overHomotopyFunctor_map_left (c : C _⦋0⦌)
    {x y : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory}
    (f : x ⟶ y) :
    ((overHomotopyFunctor c).map f).left = (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))).map f := by
  induction f using SSet.HomotopyCategory.hom_rec with
  | homMk e => rw [overHomotopyFunctor_map_homMk]; rfl
  | comp f g hf hg => rw [Functor.map_comp, Over.comp_left, hf, hg, Functor.map_comp]

/-- The ordinary sieve on `c` in `hC` corresponding to an object sieve. -/
abbrev homotopySieve {c : C _⦋0⦌} (S : ObjectSieve c) : Sieve (SSet.HomotopyCategory.mk c) :=
  (sieveEquivObjectSieve c).symm S

theorem homotopySieve_mem (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌} {S : ObjectSieve c}
    (hS : S ∈ J.sieves c) :
    homotopySieve S ∈ (infinityGrothendieckTopologyEquivHomotopy C J) (SSet.HomotopyCategory.mk c) := by
  change sieveEquivObjectSieve c ((sieveEquivObjectSieve c).symm S) ∈ J.sieves c
  simpa using hS

/-- The functor `h(C_{/c}) ⥤ Cov(hC)` sending `f : d ⟶ c` to `(d, f^* S)`. -/
@[expose]
def sievePullbackCovFunctor (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌} (S : ObjectSieve c)
    (hS : S ∈ J.sieves c) :
    (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory ⥤
      CovCat (infinityGrothendieckTopologyEquivHomotopy C J) where
  obj x := ⟨(SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))).obj x,
    (homotopySieve S).pullback ((overHomotopyFunctor c).obj x).hom,
    (infinityGrothendieckTopologyEquivHomotopy C J).pullback_stable _ (homotopySieve_mem J hS)⟩
  map {x y} f := ⟨(SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))).map f, by
    intro d g hg
    change homotopySieve S _ at hg
    change homotopySieve S ((g ≫ _) ≫ _)
    rw [← overHomotopyFunctor_map_left, Category.assoc, Over.w]
    exact hg⟩
  map_id x := CovCat.Hom.ext ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))).map_id x)
  map_comp f g := CovCat.Hom.ext ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))).map_comp f g)

theorem sievePullbackCovFunctor_comp_forget (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : ObjectSieve c) (hS : S ∈ J.sieves c) :
    sievePullbackCovFunctor J S hS ⋙ CovCat.forget _ =
      SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) := rfl

theorem nerveMap_sievePullbackCovFunctor_forget (J : InfinityGrothendieckTopology C)
    {c : C _⦋0⦌} (S : ObjectSieve c) (hS : S ∈ J.sieves c) :
    nerveMap (sievePullbackCovFunctor J S hS) ≫ nerveMap (CovCat.forget _) =
      nerveMap (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))) := rfl

/-- **HTT Remark 6.2.2.15 (the functor `C_{/C} ⟶ Cov(C)`).** For a covering sieve `S` on `c`, the
map `σ : C_{/c} ⟶ Cov(C)` sending `f : d ⟶ c` to `(d, f^* S)`. -/
@[expose]
def sievePullbackSection (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌} (S : ObjectSieve c)
    (hS : S ∈ J.sieves c) :
    simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) ⟶ covInfinityCat J :=
  pullback.lift (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))
    (nerveAdjunction.unit.app (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) ≫
      nerveMap (sievePullbackCovFunctor J S hS)) (by
      rw [Category.assoc, nerveMap_sievePullbackCovFunctor_forget]
      exact nerveAdjunction.unit.naturality (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)))

@[reassoc (attr := simp)]
theorem sievePullbackSection_covForget (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : ObjectSieve c) (hS : S ∈ J.sieves c) :
    sievePullbackSection J S hS ≫ covForget J = simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) :=
  pullback.lift_fst _ _ _

theorem chosenCover_sievePullbackSection (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : ObjectSieve c) (hS : S ∈ J.sieves c)
    (v : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    chosenCover J ((sievePullbackSection J S hS).app (op ⦋0⦌) v) =
      (sievePullbackCovFunctor J S hS).obj (SSet.HomotopyCategory.mk v) := by
  unfold chosenCover
  have h1 : (pullback.snd (nerveAdjunction.unit.app C)
      (nerveMap (CovCat.forget (infinityGrothendieckTopologyEquivHomotopy C J)))).app (op ⦋0⦌)
      ((sievePullbackSection J S hS).app (op ⦋0⦌) v) =
    (nerveMap (sievePullbackCovFunctor J S hS)).app (op ⦋0⦌)
      ((nerveAdjunction.unit.app _).app (op ⦋0⦌) v) := by
    have hcomp : sievePullbackSection J S hS ≫ pullback.snd (nerveAdjunction.unit.app C)
        (nerveMap (CovCat.forget (infinityGrothendieckTopologyEquivHomotopy C J))) =
      nerveAdjunction.unit.app (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) ≫
        nerveMap (sievePullbackCovFunctor J S hS) :=
      pullback.lift_snd _ _ _
    exact ConcreteCategory.congr_hom (congr_app hcomp (op ⦋0⦌)) v
  rw [h1]
  exact congrArg (sievePullbackCovFunctor J S hS).obj (nerveAdjunction_unit_vertex v)

theorem covForget_sievePullbackSection (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : ObjectSieve c) (hS : S ∈ J.sieves c)
    (v : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    (covForget J).app (op ⦋0⦌) ((sievePullbackSection J S hS).app (op ⦋0⦌) v) =
      (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌) v :=
  ConcreteCategory.congr_hom (congr_app (sievePullbackSection_covForget J S hS) (op ⦋0⦌)) v

private theorem sigma_eq_of_eqToHom {J : InfinityGrothendieckTopology C} {X : CovCat (infinityGrothendieckTopologyEquivHomotopy C J)}
    {a d : C _⦋0⦌} (ha : X.obj = SSet.HomotopyCategory.mk a)
    (hd : X.obj = SSet.HomotopyCategory.mk d) :
    (⟨d, sieveEquivObjectSieve d (X.sieve.pullback (eqToHom hd.symm))⟩ :
        Σ e : C _⦋0⦌, ObjectSieve e) =
      ⟨a, sieveEquivObjectSieve a (X.sieve.pullback (eqToHom ha.symm))⟩ := by
  obtain rfl : d = a := by
    have := hd.symm.trans ha
    exact congrArg SSet.HomotopyCategory.objEquiv this
  rfl

private theorem sigma_eq_of_edge {a b a' b' : C _⦋0⦌} (e : C.Edge a b) (e' : C.Edge a' b')
    (he : e.edge = e'.edge) (hb : b = b') (S : ObjectSieve b) :
    (⟨a, sieveEquivObjectSieve a ((homotopySieve S).pullback (SSet.HomotopyCategory.homMk e))⟩ :
        Σ d : C _⦋0⦌, ObjectSieve d) =
      ⟨a', sieveEquivObjectSieve a'
        ((homotopySieve (hb ▸ S)).pullback (SSet.HomotopyCategory.homMk e'))⟩ := by
  subst hb
  obtain rfl : a = a' := e.src_eq.symm.trans ((congrArg (C.δ 1) he).trans e'.src_eq)
  rw [SSet.Edge.ext he]
/-- The covering sieve selected by `σ(f) ∈ Cov(C)` is the pullback sieve `f^* S` on the source of
`f : d ⟶ c`, as pairs `(d, f^* S)`. -/
theorem sigma_coverObjectSieve_sievePullbackSection (J : InfinityGrothendieckTopology C)
    {c : C _⦋0⦌} (S : ObjectSieve c) (hS : S ∈ J.sieves c)
    (v : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    (⟨(covForget J).app (op ⦋0⦌) ((sievePullbackSection J S hS).app (op ⦋0⦌) v),
        coverObjectSieve J ((sievePullbackSection J S hS).app (op ⦋0⦌) v)⟩ :
        Σ d : C _⦋0⦌, ObjectSieve d) =
      ⟨edgeVertex (overVertexEdge c v) 0, ObjectSieve.pullback (overVertexEdge c v)
        ((overVertexEdge_target c v).symm ▸ S)⟩ := by
  let y := (sievePullbackSection J S hS).app (op ⦋0⦌) v
  have h1 : (⟨(covForget J).app (op ⦋0⦌) y, coverObjectSieve J y⟩ :
      Σ d : C _⦋0⦌, ObjectSieve d) =
      ⟨(simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌) v, sieveEquivObjectSieve _
        ((homotopySieve S).pullback (SSet.HomotopyCategory.homMk (overVertexEdgeStruct c v)))⟩ := by
    change (⟨(covForget J).app (op ⦋0⦌) y, sieveEquivObjectSieve _
      ((chosenCover J y).sieve.pullback (eqToHom (chosenCover_obj J y).symm))⟩ :
        Σ d : C _⦋0⦌, ObjectSieve d) = _
    have hX := chosenCover_sievePullbackSection J S hS v
    have key : ∀ (X : CovCat (infinityGrothendieckTopologyEquivHomotopy C J))
        (hXv : X = (sievePullbackCovFunctor J S hS).obj (SSet.HomotopyCategory.mk v))
        (hd : X.obj = SSet.HomotopyCategory.mk ((covForget J).app (op ⦋0⦌) y)),
        (⟨(covForget J).app (op ⦋0⦌) y, sieveEquivObjectSieve _
          (X.sieve.pullback (eqToHom hd.symm))⟩ : Σ d : C _⦋0⦌, ObjectSieve d) =
        ⟨(simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌) v, sieveEquivObjectSieve _
          ((homotopySieve S).pullback
            (SSet.HomotopyCategory.homMk (overVertexEdgeStruct c v)))⟩ := by
      rintro X rfl hd
      exact sigma_eq_of_eqToHom (J := J) rfl hd
    exact key _ hX (chosenCover_obj J y)
  rw [h1]
  let f := overVertexEdge c v
  rw [sigma_eq_of_edge (overVertexEdgeStruct c v) (edgeOfMap f) rfl
    (overVertexEdge_target c v).symm S, sieveEquivObjectSieve_pullback]
  simp only [homotopySieve, OrderIso.apply_symm_apply]
  rfl

/-- **HTT Remark 6.2.2.15 (the functor `F ↦ F₀`).** For a covering sieve `S = C⁽⁰⁾_{/c}`, the
functor `P(C) ⟶ P(C_{/c})` sending `F` to `F₀ = σ^* π_* e^* F`, where `σ : C_{/c} ⟶ Cov(C)` sends
`f : d ⟶ c` to `(d, f^* S)`. Its values are the limits of `HTT Remark 6.2.2.15`
(`exists_limitDiagram_sieveLimitPresheaf`). -/
@[expose]
def sieveLimitFunctor (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌} (S : ObjectSieve c)
    (hS : S ∈ J.sieves c) :
    presheaves C ⟶ presheaves (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) :=
  sourceRestriction J ≫ projectionRightExtension J ≫ restrict (sievePullbackSection J S hS)

/-- **HTT Remark 6.2.2.15 (the presheaf `F₀` on `C_{/c}`).** -/
abbrev sieveLimitPresheaf (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌} (S : ObjectSieve c)
    (hS : S ∈ J.sieves c) (F : (presheaves C) _⦋0⦌) :
    (presheaves (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))) _⦋0⦌ :=
  (sieveLimitFunctor J S hS).app (op ⦋0⦌) F

/-- The restriction of a presheaf `F` on `C` to a sieve `T ⊆ C_{/d}`, i.e. `E ↦ F(E)`. -/
abbrev sieveRestrictionDiagram {d : C _⦋0⦌} (T : ObjectSieve d) (F : (presheaves C) _⦋0⦌) :
    (SSet.uliftFunctor.{u + 1, u}).obj ((T.subcomplex : SSet.{u}).op) ⟶ spaces.{u} :=
  presheaves.vertexEquiv _ ((restrict (T.subcomplex.ι ≫ simplicialOvercategoryProjection (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C))).app (op ⦋0⦌) F)

/-- The statement that `a` is the limit of `E ↦ F(E)` over the sieve `T ⊆ C_{/d}`. -/
def IsSieveLimit {d : C _⦋0⦌} (T : ObjectSieve d) (F : (presheaves C) _⦋0⦌)
    (a : spaces.{u} _⦋0⦌) : Prop :=
  ∃ κ : simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj ((T.subcomplex : SSet.{u}).op)) ⟶
      spaces.{u},
    simplicialLeftConeDiagram.app _ ≫ κ = sieveRestrictionDiagram T F ∧
    simplicialLeftConePoint.app _ ≫ κ = SSet.const a ∧ IsLimitDiagram κ

omit [C.Quasicategory] in
private theorem isSieveLimit_of_sigma_eq {x y : Σ d : C _⦋0⦌, ObjectSieve d} (h : x = y)
    (F : (presheaves C) _⦋0⦌) (a : spaces.{u} _⦋0⦌) (hx : IsSieveLimit x.2 F a) :
    IsSieveLimit y.2 F a := by
  subst h; exact hx

/-- **HTT Remark 6.2.2.15 (pointwise formula for `F₀`).** For a covering sieve `S = C⁽⁰⁾_{/c}` and
every vertex `f : d ⟶ c` of `C_{/c}`, the value `F₀(f)` is the limit of `E ↦ F(E)` over the
pullback sieve `f^* S ⊆ C_{/d}`: `F₀(f) ≃ lim_{E ∈ f^* C⁽⁰⁾_{/c}} F(E)`. -/
theorem isSieveLimit_sieveLimitPresheaf (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : ObjectSieve c) (hS : S ∈ J.sieves c) (F : (presheaves C) _⦋0⦌)
    (v : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    IsSieveLimit (ObjectSieve.pullback (overVertexEdge c v)
        ((overVertexEdge_target c v).symm ▸ S)) F
      ((presheaves.vertexEquiv _ (sieveLimitPresheaf J S hS F)).app (op ⦋0⦌) (ULift.up (opObjEquiv.symm v))) := by
  let y := (sievePullbackSection J S hS).app (op ⦋0⦌) v
  obtain ⟨κ, hκ, hpt, hlim⟩ :=
    exists_limitDiagram_projectionRightExtension_sieve J ((sourceRestriction J).app (op ⦋0⦌) F) y
  refine isSieveLimit_of_sigma_eq (sigma_coverObjectSieve_sievePullbackSection J S hS v) F _
    ⟨κ, ?_, ?_, hlim⟩
  · rw [hκ, sieveRestrictionDiagram, restrict_vertex, restrict_vertex, restrict_vertex, ← Category.assoc,
      ← Functor.map_comp, ← SSet.opFunctor.map_comp, Category.assoc, plusFiberComparison_source]
  · rw [hpt]
    congr 1

/-- The chaotic Grothendieck topology on `C`, in which every sieve covers. -/
@[expose]
def chaoticInfinityGrothendieckTopology (C : SSet.{u}) [C.Quasicategory] :
    InfinityGrothendieckTopology C where
  sieves _ := Set.univ
  top_mem' _ := trivial
  pullback_stable' _ _ _ := trivial
  transitive' _ _ _ _ _ := trivial

/-- **HTT Remark 6.2.2.15 (`F₀` for an arbitrary sieve).** For an arbitrary sieve
`S = C⁽⁰⁾_{/c} ⊆ C_{/c}`, the presheaf `F₀` on `C_{/c}`, built in the chaotic topology, where `S`
covers. -/
abbrev sieveLimitPresheafOfSieve {c : C _⦋0⦌} (S : ObjectSieve c) (F : (presheaves C) _⦋0⦌) :
    (presheaves (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))) _⦋0⦌ :=
  sieveLimitPresheaf (chaoticInfinityGrothendieckTopology C) S trivial F

/-- **HTT Remark 6.2.2.15 (first assertion).** For every sieve `S = C⁽⁰⁾_{/c}` (not necessarily
covering) and every vertex `f : d ⟶ c` of `C_{/c}`, the presheaf `F₀ = sieveLimitPresheafOfSieve S F`
has value `F₀(f) ≃ lim_{E ∈ f^* C⁽⁰⁾_{/c}} F(E)`. -/
theorem isSieveLimit_sieveLimitPresheafOfSieve {c : C _⦋0⦌} (S : ObjectSieve c)
    (F : (presheaves C) _⦋0⦌)
    (v : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    IsSieveLimit (ObjectSieve.pullback (overVertexEdge c v)
        ((overVertexEdge_target c v).symm ▸ S)) F
      ((presheaves.vertexEquiv _ (sieveLimitPresheafOfSieve S F)).app (op ⦋0⦌)
        (ULift.up (opObjEquiv.symm v))) :=
  isSieveLimit_sieveLimitPresheaf _ S trivial F v

omit [C.Quasicategory] in
theorem CoveringSievePlus.restrict_comp_restrict {A B D : SSet.{u}} (f : A ⟶ B) (g : B ⟶ D) :
    restrict g ≫ restrict f = restrict (f ≫ g) := by
  unfold restrict
  rw [← NatTrans.comp_app, ← pre_map, ← Functor.map_comp, ← Functor.map_comp]

/-- The natural transformation `σ^* ⟶ ρ! ≫ (restriction to C_{/c})` obtained from the unit of
`ρ! ⊣ ρ^*` by restriction along `σ`. -/
def sieveLimitToPlusHomotopy (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : ObjectSieve c) (hS : S ∈ J.sieves c) :
    SSet.Homotopy (restrict (sievePullbackSection J S hS))
      (forgetLeftExtension J ≫ restrict (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))) :=
  simplicialHomotopyOfCylinder
    ((CoveringSievePlus.forgetAdjunctionUnit J).val.h ≫ restrict (sievePullbackSection J S hS))
    (by rw [← Category.assoc, (CoveringSievePlus.forgetAdjunctionUnit J).val.h₀, Category.id_comp])
    (by
      rw [← Category.assoc, (CoveringSievePlus.forgetAdjunctionUnit J).val.h₁, Category.assoc,
        CoveringSievePlus.restrict_comp_restrict, sievePullbackSection_covForget])

/-- **HTT Remark 6.2.2.15 (the transformation `F₀ ⟶ F†|_{C_{/c}}`).** -/
def sieveLimitToPlus (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : ObjectSieve c) (hS : S ∈ J.sieves c) (F : (presheaves C) _⦋0⦌) :
    (presheaves (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))).Edge
      (sieveLimitPresheaf J S hS F)
      ((restrict (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))).app (op ⦋0⦌) ((CoveringSievePlus.plus J).app (op ⦋0⦌) F)) :=
  Edge.ofSimplicialObjectHomotopy (sieveLimitToPlusHomotopy J S hS).toSimplicialObjectHomotopy
    ((sourceRestriction J ≫ projectionRightExtension J).app (op ⦋0⦌) F)

/-! ### Restriction of presheaves along a natural transformation -/

omit [C.Quasicategory] in
/-- The universe lift of a cylinder `A ⊗ Δ[1] ⟶ B`. -/
@[expose]
def uliftCylinder {A B : SSet.{u}} (K : A ⊗ (Δ[1] : SSet.{u}) ⟶ B) :
    (SSet.uliftFunctor.{u + 1, u}).obj A ⊗ (Δ[1] : SSet.{u + 1}) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj B where
  app d := TypeCat.ofHom fun z :
      ((SSet.uliftFunctor.{u + 1, u}).obj A ⊗ (Δ[1] : SSet.{u + 1})).obj d ↦
    ULift.up (K.app d (z.1.down, ULift.up z.2.down))
  naturality d e f := by
    ext z
    exact congrArg ULift.up (ConcreteCategory.congr_hom (K.naturality f)
      ((z.1.down, ULift.up z.2.down) : (A ⊗ (Δ[1] : SSet.{u})).obj d))

omit [C.Quasicategory] in
theorem ι₀_uliftCylinder {A B : SSet.{u}} (K : A ⊗ (Δ[1] : SSet.{u}) ⟶ B) :
    SSet.ι₀ ≫ uliftCylinder K = (SSet.uliftFunctor.{u + 1, u}).map (SSet.ι₀ ≫ K) := rfl

omit [C.Quasicategory] in
theorem ι₁_uliftCylinder {A B : SSet.{u}} (K : A ⊗ (Δ[1] : SSet.{u}) ⟶ B) :
    SSet.ι₁ ≫ uliftCylinder K = (SSet.uliftFunctor.{u + 1, u}).map (SSet.ι₁ ≫ K) := rfl

omit [C.Quasicategory] in
theorem uliftCylinder_comp {A B B' : SSet.{u}} (K : A ⊗ (Δ[1] : SSet.{u}) ⟶ B) (g : B ⟶ B') :
    uliftCylinder K ≫ (SSet.uliftFunctor.{u + 1, u}).map g = uliftCylinder (K ≫ g) := by
  ext n z
  rfl

omit [C.Quasicategory] in
theorem uliftCylinder_fst {A B : SSet.{u}} (g : A ⟶ B) :
    uliftCylinder (fst _ _ ≫ g) = fst _ _ ≫ (SSet.uliftFunctor.{u + 1, u}).map g := by
  ext n z
  rfl

omit [C.Quasicategory] in
/-- The uncurried cylinder of `restrictHomotopy`: `(x, G, t) ↦ G(H(x, t))`, with the interval
reversed by passing to opposites. -/
def restrictCylinderUncurried {X Y : SSet.{u}} {a b : X ⟶ Y} (H : SSet.Homotopy a b) :
    (SSet.uliftFunctor.{u + 1, u}).obj X.op ⊗ (presheaves Y ⊗ (Δ[1] : SSet.{u + 1})) ⟶
      spaces.{u} :=
  lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ uliftCylinder (homotopyUnderOpposite H).h)
      (snd _ _ ≫ fst _ _) ≫
    uncurry (𝟙 ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj Y.op)).obj spaces.{u}))

omit [C.Quasicategory] in
private theorem restrictCylinder_endpoint {X Y : SSet.{u}} {a b : X ⟶ Y} (H : SSet.Homotopy a b) :
    ((SSet.uliftFunctor.{u + 1, u}).obj X.op ◁ SSet.ι₀) ≫
        lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ uliftCylinder (homotopyUnderOpposite H).h)
          (snd _ _ ≫ fst _ _) =
      presheaves.oppositeLift b ▷ presheaves Y ∧
    ((SSet.uliftFunctor.{u + 1, u}).obj X.op ◁ SSet.ι₁) ≫
        lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ uliftCylinder (homotopyUnderOpposite H).h)
          (snd _ _ ≫ fst _ _) =
      presheaves.oppositeLift a ▷ presheaves Y := by
  constructor
  · ext n z
    · have h := ConcreteCategory.congr_hom
        (congr_app (ι₀_uliftCylinder (homotopyUnderOpposite H).h) n) z.1
      rw [(homotopyUnderOpposite H).h₀] at h
      exact h
    · rfl
  · ext n z
    · have h := ConcreteCategory.congr_hom
        (congr_app (ι₁_uliftCylinder (homotopyUnderOpposite H).h) n) z.1
      rw [(homotopyUnderOpposite H).h₁] at h
      exact h
    · rfl

omit [C.Quasicategory] in
/-- **Restriction along a natural transformation.** A natural transformation `H : a ⟶ b` between
maps `X ⟶ Y` induces a natural transformation `b^* ⟶ a^*` between the restriction functors
`P(Y) ⟶ P(X)`; its component at `G` restricts `G` along `H`. -/
def restrictHomotopy {X Y : SSet.{u}} {a b : X ⟶ Y} (H : SSet.Homotopy a b) :
    SSet.Homotopy (restrict b) (restrict a) :=
  simplicialHomotopyOfCylinder (curry (restrictCylinderUncurried H))
    (by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry]
      change _ = uncurry (𝟙 _ ≫ presheaves.restrict b)
      rw [presheaves.restrict_uncurry, restrictCylinderUncurried, ← Category.assoc,
        (restrictCylinder_endpoint H).1]
      rfl)
    (by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry]
      change _ = uncurry (𝟙 _ ≫ presheaves.restrict a)
      rw [presheaves.restrict_uncurry, restrictCylinderUncurried, ← Category.assoc,
        (restrictCylinder_endpoint H).2]
      rfl)

omit [C.Quasicategory] in
private theorem homotopyUnderOpposite_comp_of_comp_eq_fst {X Y Z : SSet.{u}} {a b : X ⟶ Y}
    (H : SSet.Homotopy a b) (q : Y ⟶ Z) (f : X ⟶ Z) (hq : H.h ≫ q = fst _ _ ≫ f) :
    (homotopyUnderOpposite H).h ≫ opFunctor.map q = fst _ _ ≫ opFunctor.map f := by
  change ((β_ X.op (Δ[1] : SSet.{u})).hom ≫ (cylinderReverse X).hom ≫
    opFunctor.map ((β_ X (Δ[1] : SSet.{u})).inv ≫ H.h)) ≫ opFunctor.map q = _
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, Category.assoc, hq]
  ext n z
  rfl

omit [C.Quasicategory] in
private theorem uncurry_restrict {Y Z : SSet.{u}} (q : Y ⟶ Z) :
    ((SSet.uliftFunctor.{u + 1, u}).obj Y.op ◁ restrict q) ≫
        uncurry (𝟙 ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj Y.op)).obj spaces.{u})) =
      presheaves.oppositeLift q ▷ presheaves Z ≫
        uncurry (𝟙 ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj Z.op)).obj spaces.{u})) := by
  have h := presheaves.restrict_uncurry q (𝟙 _)
  rw [Category.id_comp] at h
  refine (uncurry_natural_left (restrict q) (𝟙 _)).symm.trans ?_
  rw [Category.comp_id]
  exact h

omit [C.Quasicategory] in
/-- If `H ≫ q` is the constant natural transformation at `f`, then restricting along `H` after
restricting along `q` is the constant transformation at `f^*`. -/
theorem restrictHomotopy_whiskerLeft_of_comp_eq_fst {X Y Z : SSet.{u}} {a b : X ⟶ Y}
    (H : SSet.Homotopy a b) (q : Y ⟶ Z) (f : X ⟶ Z) (hq : H.h ≫ q = fst _ _ ≫ f) :
    restrict q ▷ (Δ[1] : SSet.{u + 1}) ≫ (restrictHomotopy H).h = fst _ _ ≫ restrict f := by
  apply uncurry_injective
  change uncurry (_ ≫ curry (restrictCylinderUncurried H)) = _
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry]
  change _ = _ ≫ uncurry (𝟙 _ ≫ presheaves.restrict f)
  rw [presheaves.restrict_uncurry, restrictCylinderUncurried]
  have hM : ((SSet.uliftFunctor.{u + 1, u}).obj X.op ◁ (restrict q ▷ (Δ[1] : SSet.{u + 1}))) ≫
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ uliftCylinder (homotopyUnderOpposite H).h)
        (snd _ _ ≫ fst _ _) =
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ uliftCylinder (homotopyUnderOpposite H).h)
        (snd _ _ ≫ fst _ _) ≫ ((SSet.uliftFunctor.{u + 1, u}).obj Y.op ◁ restrict q) := by
    ext n z <;> rfl
  rw [← Category.assoc, hM, Category.assoc, uncurry_restrict, ← Category.assoc,
    ← Category.assoc]
  congr 1
  have hc := homotopyUnderOpposite_comp_of_comp_eq_fst H q f hq
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, Category.assoc, Category.assoc,
      whiskerRight_fst, presheaves.oppositeLift, uliftCylinder_comp, hc, uliftCylinder_fst,
      lift_fst_assoc]
    rfl
  · rw [Category.assoc, whiskerRight_snd, lift_snd, Category.assoc, whiskerRight_snd,
      whiskerLeft_snd]

/-! ### The natural transformation `σ ⟶ s ∘ p` -/

/-- The sieve on `f : d ⟶ c` at the two ends of the comparison `σ ⟶ s ∘ p`: `f^* S` at `0`
and the maximal sieve at `1`. -/
@[expose]
def sieveComparisonSieve {c : C _⦋0⦌} (S : ObjectSieve c)
    (x : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory)
    (i : Fin 2) :
    Sieve ((SSet.mapHomotopyCategory
      (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))).obj x) :=
  if i = 0 then (homotopySieve S).pullback ((overHomotopyFunctor c).obj x).hom else ⊤

/-- The functor `h(C_{/c}) × [1] ⥤ Cov(hC)` underlying the natural transformation
`σ ⟶ s ∘ p`, `(f, 0) ↦ (d, f^* S)` and `(f, 1) ↦ (d, ⊤)`. -/
@[expose]
def sieveComparisonFunctor (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌} (S : ObjectSieve c)
    (hS : S ∈ J.sieves c) :
    (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory ×
        ULift.{u} (Fin 2) ⥤ CovCat (infinityGrothendieckTopologyEquivHomotopy C J) where
  obj X := ⟨(SSet.mapHomotopyCategory
      (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))).obj X.1,
    sieveComparisonSieve S X.1 X.2.down, by
      unfold sieveComparisonSieve
      split
      · exact ((sievePullbackCovFunctor J S hS).obj X.1).mem
      · exact (infinityGrothendieckTopologyEquivHomotopy C J).top_mem _⟩
  map {X Y} φ := ⟨(SSet.mapHomotopyCategory
      (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))).map φ.1, by
    have hle : X.2.down ≤ Y.2.down := (leOfHom φ.2 : X.2 ≤ Y.2)
    change sieveComparisonSieve S X.1 X.2.down ≤ (sieveComparisonSieve S Y.1 Y.2.down).pullback _
    unfold sieveComparisonSieve
    by_cases hY : Y.2.down = 0
    · have hX : X.2.down = 0 := Fin.le_zero_iff.1 (hY ▸ hle)
      simp only [hX, hY, ↓reduceIte]
      exact ((sievePullbackCovFunctor J S hS).map φ.1).le_pullback
    · simp only [hY, ↓reduceIte, Sieve.pullback_top]
      exact le_top⟩
  map_id X := CovCat.Hom.ext ((SSet.mapHomotopyCategory
      (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))).map_id X.1)
  map_comp f g := CovCat.Hom.ext ((SSet.mapHomotopyCategory
      (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))).map_comp f.1 g.1)

omit [C.Quasicategory] in
private theorem nerveProdIso_inv_fst (A B : Type u) [Category.{u} A] [Category.{u} B] :
    (nerveProdIso A B).inv ≫ nerveMap (CategoryTheory.Prod.fst A B) = fst _ _ := by
  have h : (nerveProdIso A B).hom ≫ fst _ _ = nerveMap (CategoryTheory.Prod.fst A B) := rfl
  rw [← h, Iso.inv_hom_id_assoc]

omit [C.Quasicategory] in
/-- The unit `X ⟶ N(hX)` of the nerve adjunction, with its codomain written as a nerve. -/
private abbrev unitToNerve (X : SSet.{u}) : X ⟶ nerve X.HomotopyCategory :=
  nerveAdjunction.unit.app X

omit [C.Quasicategory] in
private theorem unitToNerve_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    f ≫ unitToNerve Y = unitToNerve X ≫ nerveMap (SSet.mapHomotopyCategory f) :=
  nerveAdjunction.unit.naturality f

/-- `Δ[1] ≅ N([1])`, with the index written as `Fin 2`. -/
private abbrev intervalNerveIso : (Δ[1] : SSet.{u}) ≅ nerve (ULift.{u} (Fin 2)) :=
  stdSimplex.isoNerve.{u} 1

omit [C.Quasicategory] in
private theorem endpoint_nerveCylinder {X : SSet.{u}} (i : Fin 2) :
    lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm i)) ≫
        (unitToNerve X ⊗ₘ intervalNerveIso.hom) ≫
        (nerveProdIso X.HomotopyCategory (ULift.{u} (Fin 2))).inv =
      unitToNerve X ≫
        nerveMap (Functor.prod' (𝟭 _) ((Functor.const _).obj (ULift.up i))) := by
  rw [← Category.assoc, Iso.comp_inv_eq]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, Category.id_comp, Category.assoc]
    rfl
  · rw [Category.assoc, tensorHom_snd, lift_snd_assoc]
    apply SSet.hom_ext; intro d; obtain ⟨⟨n⟩⟩ := d
    apply ConcreteCategory.hom_ext; intro x
    exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)

/-- The nerve component of the natural transformation `σ ⟶ s ∘ p`. -/
def sieveComparisonNerve (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌} (S : ObjectSieve c)
    (hS : S ∈ J.sieves c) :
    simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) ⊗ (Δ[1] : SSet.{u}) ⟶
      nerve (CovCat (infinityGrothendieckTopologyEquivHomotopy C J)) :=
  (unitToNerve _ ⊗ₘ intervalNerveIso.hom) ≫
    (nerveProdIso _ _).inv ≫ nerveMap (sieveComparisonFunctor J S hS)

private theorem sieveComparisonNerve_forget (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : ObjectSieve c) (hS : S ∈ J.sieves c) :
    (fst _ _ ≫ simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) ≫
        unitToNerve C =
      sieveComparisonNerve J S hS ≫
        nerveMap (CovCat.forget (infinityGrothendieckTopologyEquivHomotopy C J)) := by
  have e1 : nerveMap (sieveComparisonFunctor J S hS) ≫
      nerveMap (CovCat.forget (infinityGrothendieckTopologyEquivHomotopy C J)) =
      nerveMap (CategoryTheory.Prod.fst _ _) ≫ nerveMap (SSet.mapHomotopyCategory
        (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))) := rfl
  simp only [sieveComparisonNerve, Category.assoc]
  rw [e1, ← Category.assoc (nerveProdIso _ _).inv, nerveProdIso_inv_fst, tensorHom_fst_assoc]
  exact congrArg (fst _ _ ≫ ·) (unitToNerve_naturality _)

private theorem sieveComparisonFunctor_zero (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : ObjectSieve c) (hS : S ∈ J.sieves c) :
    Functor.prod' (𝟭 _) ((Functor.const _).obj (ULift.up 0)) ⋙ sieveComparisonFunctor J S hS =
      sievePullbackCovFunctor J S hS := rfl

/-- **The natural transformation `σ ⟶ s ∘ p`** of maps `C_{/c} ⟶ Cov(C)`: at `f : d ⟶ c` it is
the identity of `d` with the inclusion `f^* S ⊆ ⊤`. Here `s` is the maximal-cover section of
HTT Remark 6.2.2.13. -/
def sieveComparisonHomotopy (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : ObjectSieve c) (hS : S ∈ J.sieves c) :
    SSet.Homotopy (sievePullbackSection J S hS)
      (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) ≫
        CoveringSievePlus.maximalCoverSection J) :=
  simplicialHomotopyOfCylinder
    (pullback.lift (fst _ _ ≫ simplicialOvercategoryProjection
      (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) (sieveComparisonNerve J S hS)
      (sieveComparisonNerve_forget J S hS))
    (by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst]
        exact (sievePullbackSection_covForget J S hS).symm
      · rw [Category.assoc, pullback.lift_snd]
        refine (?_ : _ = unitToNerve _ ≫ nerveMap (sievePullbackCovFunctor J S hS)).trans
          (pullback.lift_snd _ _ _).symm
        change lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 0)) ≫
          ((unitToNerve _ ⊗ₘ intervalNerveIso.hom) ≫ (nerveProdIso _ _).inv) ≫
            nerveMap (sieveComparisonFunctor J S hS) = _
        rw [← Category.assoc, endpoint_nerveCylinder, Category.assoc, ← sieveComparisonFunctor_zero]
        rfl)
    (by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.assoc]
        exact ((congrArg (simplicialOvercategoryProjection
          (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) ≫ ·)
          (CoveringSievePlus.maximalCoverSection_covForget J)).trans (Category.comp_id _)).symm
      · rw [Category.assoc, pullback.lift_snd, Category.assoc]
        refine (?_ : _ = simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) ≫
          unitToNerve C ≫ nerveMap (CoveringSievePlus.maximalCoverFunctor J)).trans
          (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _).symm)
        change lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 1)) ≫
          ((unitToNerve _ ⊗ₘ intervalNerveIso.hom) ≫ (nerveProdIso _ _).inv) ≫
            nerveMap (sieveComparisonFunctor J S hS) = _
        rw [← Category.assoc, endpoint_nerveCylinder, Category.assoc, ← Category.assoc _ (unitToNerve C),
          unitToNerve_naturality, Category.assoc]
        rfl)

theorem sieveComparisonHomotopy_covForget (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : ObjectSieve c) (hS : S ∈ J.sieves c) :
    (sieveComparisonHomotopy J S hS).h ≫ covForget J =
      fst _ _ ≫ simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) :=
  pullback.lift_fst _ _ _

/-! ### The composite `F|_{C/c} ⟶ F₀ ⟶ F†|_{C/c}` -/

/-- **HTT Remark 6.2.2.15 (the transformation `F|_{C/c} ⟶ F₀`)**, as a morphism in the homotopy
category of presheaves on `C_{/c}`. It is the restriction to `C_{/c}` of the inverse of the
equivalence `s^* π_* e^* F ≃ F` of HTT Remark 6.2.2.13, followed by the component at `π_* e^* F`
of the restriction along `σ ⟶ s ∘ p` (`sieveComparisonHomotopy`). -/
def restrictToSieveLimit (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌} (S : ObjectSieve c)
    (hS : S ∈ J.sieves c) (F : (presheaves C) _⦋0⦌) :
    SSet.HomotopyCategory.mk ((restrict (simplicialOvercategoryProjection
        (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))).app (op ⦋0⦌) F) ⟶
      SSet.HomotopyCategory.mk (sieveLimitPresheaf J S hS F) :=
  SSet.HomotopyCategory.homMk ((CoveringSievePlus.evalFunctionEdge F
      (CoveringSievePlus.plusCounitInverse J (CoveringSievePlus.plusComparison_isIso J)).inv).map
      (restrict (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)))) ≫
    SSet.HomotopyCategory.homMk (Edge.ofSimplicialObjectHomotopy
      (restrictHomotopy (sieveComparisonHomotopy J S hS)).toSimplicialObjectHomotopy
      ((CoveringSievePlus.plusInput J).app (op ⦋0⦌) F))

/-- **HTT Remark 6.2.2.15 (the composite).** The composite `F|_{C/c} ⟶ F₀ ⟶ F†|_{C/c}` is the
restriction to `C_{/c}` of the unit `F ⟶ F†` of HTT Remark 6.2.2.13
(`CoveringSievePlus.plusUnitAt`), in the homotopy category of presheaves on `C_{/c}`. -/
theorem restrictToSieveLimit_comp_sieveLimitToPlus (J : InfinityGrothendieckTopology C)
    {c : C _⦋0⦌} (S : ObjectSieve c) (hS : S ∈ J.sieves c) (F : (presheaves C) _⦋0⦌) :
    restrictToSieveLimit J S hS F ≫ SSet.HomotopyCategory.homMk (sieveLimitToPlus J S hS F) =
      (SSet.mapHomotopyCategory (restrict (simplicialOvercategoryProjection
        (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)))).map
        (SSet.HomotopyCategory.homMk (CoveringSievePlus.plusUnitAt J F)) := by
  let p := simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)
  let H := restrictHomotopy (sieveComparisonHomotopy J S hS)
  let G := (CoveringSievePlus.plusInput J).app (op ⦋0⦌) F
  let η := (CoveringSievePlus.forgetAdjunctionUnit J).val
  let L := forgetLeftExtension J
  let R := restrict (covForget J)
  have hV : (restrict (sievePullbackSection J S hS)).app (op ⦋0⦌) ((L ≫ R).app (op ⦋0⦌) G) =
      (L ≫ restrict p).app (op ⦋0⦌) G := by
    have h : (L ≫ R) ≫ restrict (sievePullbackSection J S hS) = L ≫ restrict p := by
      rw [Category.assoc, CoveringSievePlus.restrict_comp_restrict, sievePullbackSection_covForget]
    have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) G
    rw [NatTrans.comp_app (L ≫ R), ConcreteCategory.comp_apply] at h'
    exact h'
  let D := (Edge.diagOfSimplicialObjectHomotopy H.toSimplicialObjectHomotopy
    (η.component G)).ofEq rfl hV
  have hγ : ((η.component G).map (restrict (sievePullbackSection J S hS))).edge =
      (sieveLimitToPlus J S hS F).edge :=
    (CoveringSievePlus.component_whiskeredUnit (𝟙 _) (restrict (sievePullbackSection J S hS)) η
      (sieveLimitToPlusHomotopy J S hS)
      (by rw [MonoidalCategory.id_whiskerRight, Category.id_comp]; rfl) G).symm
  have h01 : ((η.component G).map (restrict (p ≫ CoveringSievePlus.maximalCoverSection J))).edge =
      ((CoveringSievePlus.plusComparisonComponent J F).map (restrict p)).edge := by
    rw [Edge.map_edge, Edge.map_edge, CoveringSievePlus.plusComparisonComponent_edge,
      Edge.map_edge]
    rfl
  have h12 : (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy
      ((L ≫ R).app (op ⦋0⦌) G)).edge = (Edge.id ((L ≫ restrict p).app (op ⦋0⦌) G)).edge := by
    apply SSet.yonedaEquiv.symm.injective
    have hc : (SSet.const ((L ≫ R).app (op ⦋0⦌) G) : (Δ[1] : SSet.{u + 1}) ⟶ _) =
        SSet.const (L.app (op ⦋0⦌) G) ≫ R := by
      rw [SSet.const_comp, NatTrans.comp_app L R, ConcreteCategory.comp_apply]
    rw [simplicialHomotopy_component_yoneda, Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero, SSet.comp_const, hc, ← lift_whiskerRight,
      Category.assoc, restrictHomotopy_whiskerLeft_of_comp_eq_fst _ (covForget J) p
        (sieveComparisonHomotopy_covForget J S hS), lift_fst_assoc, SSet.const_comp]
    rfl
  have c₂ : Edge.CompStruct (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy G)
      (sieveLimitToPlus J S hS F) D :=
    (Edge.CompStruct.ofSimplicialObjectHomotopy' H.toSimplicialObjectHomotopy
      (η.component G)).ofEq rfl hγ rfl
  have c₁ : Edge.CompStruct ((CoveringSievePlus.plusComparisonComponent J F).map (restrict p))
      (Edge.id _) D :=
    (Edge.CompStruct.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy
      (η.component G)).ofEq h01 h12 rfl
  have hunit : SSet.HomotopyCategory.homMk (CoveringSievePlus.plusUnitAt J F) =
      SSet.HomotopyCategory.homMk (CoveringSievePlus.evalFunctionEdge F
        (CoveringSievePlus.plusCounitInverse J (CoveringSievePlus.plusComparison_isIso J)).inv) ≫
      SSet.HomotopyCategory.homMk (CoveringSievePlus.plusComparisonComponent J F) :=
    (SSet.HomotopyCategory.homMk_comp_homMk (CoveringSievePlus.evalFunctionEdge_compStruct F
      (Edge.compStruct _ _))).symm
  rw [hunit, Functor.map_comp, restrictToSieveLimit, Category.assoc,
    SSet.HomotopyCategory.homMk_comp_homMk c₂, ← SSet.HomotopyCategory.homMk_comp_homMk c₁,
    SSet.HomotopyCategory.homMk_id, Category.comp_id]
  rfl

end

end HigherToposTheory