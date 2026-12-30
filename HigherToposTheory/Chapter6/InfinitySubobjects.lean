module

public import HigherToposTheory.Chapter6.CechShiftedSquares
import LeanFormalizations.Quasicategories.ArrowHomotopyComparison
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.CylinderMappingComponents
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import all HigherToposTheory.Chapter6.MonomorphismCriteria
import all HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter5.FactorizationSystems
import all HigherToposTheory.Chapter6.CechMonomorphism
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter6.CechNerveExistence

/-!
# Subobject posets and effective epimorphisms

[HTT §6.2.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=606) (April 9, 2017,
PDF pp. 606–608, printed pp. 588–590): the poset `Sub(x)` defined before Remark 6.2.3.9, the
map `f^*` on subobjects, Proposition 6.2.3.10 and Corollary 6.2.3.12.

- `InfinityMonoOver x`: a monomorphism `m : a → x` of a quasicategory `C` (HTT Example 5.5.6.13;
  `isMonomorphism_of_isIso` for equivalences). It is preordered by factorization, `m ≤ m'` when
  `m` factors through `m'` in the homotopy category of `C`. This is exactly the existence of a map
  from `m` to `m'` in `C_{/x}` (`InfinityMonoOver.le_iff_nonempty_edge`, from
  `exists_comp_eq_of_edge_overcategoryVertex` and `nonempty_edge_overcategoryVertex_of_comp_eq`).
- `InfinitySubobject x`: the antisymmetrization of this preorder, the poset `Sub(x)`. Two
  monomorphisms give the same subobject when each maps to the other in `C_{/x}`. HTT obtains
  `Sub(x)` from the ∞-category of `(-1)`-truncated objects of `C_{/x}`, whose mapping spaces are
  empty or contractible, so two such objects mapping to each other are equivalent; that last step
  is not formalized here. HTT uses presentability so that `Sub(x)` is a small set and so that
  pullbacks exist; here `InfinitySubobject x` is a type in the universe of `C`, with no hypothesis,
  and pullbacks are a hypothesis of `f^*`.
- `InfinitySubobject.pullback hp f : Sub(d) →o Sub(c)` for `f : c → d`, when `C` admits pullbacks
  (`hp : IsCartesianFibration (arrowEndpoint C 1)`). It sends `m` to a chosen base change
  `InfinityMonoOver.pullback hp f m`, a monomorphism by HTT Remark 5.5.6.12
  (`IsLimitDiagram.isTruncatedMorphism_of_pullback`). Its universal property in the homotopy
  category is `InfinityMonoOver.exists_comp_pullback_iff`, and every pullback square represents
  `f^* [m]` (`InfinitySubobject.pullback_mk_eq_mk_of_isCartesianEdge`). Functoriality for a triangle
  `h ≃ g ∘ f` is `InfinitySubobject.pullback_comp`, and `f^* ⊤ = ⊤` is
  `InfinitySubobject.pullback_top`.
- `InfinityMonoOver.isIso_of_id_le`: a monomorphism with a section is an equivalence.
- **HTT Proposition 6.2.3.10**: `isEffectiveEpimorphism_iff_injective_pullback`, with the two
  directions `isEffectiveEpimorphism_of_injective_pullback` and
  `InfinitySubobject.injective_pullback`. The forward direction holds in the stronger form that
  `f^*` reflects the order (`InfinitySubobject.pullback_le_pullback_iff`).
- **HTT Corollary 6.2.3.12**: `isEffectiveEpimorphism_comp` (1) and
  `isEffectiveEpimorphism_of_comp` (2).

**Hypotheses in place of "semitopos".** The statements assume that `C` is a quasicategory with
universal `N(Δ)ᵒᵖ`-indexed colimits (`HasUniversalColimitsOfShape`, which includes pullbacks) and
all `N(Δ)ᵒᵖ`-indexed colimits; every semitopos satisfies both. No Čech nerve is assumed: the
backward direction of 6.2.3.10 builds one for `f` from the pullbacks that `hU.1` supplies
(`exists_isCechNerveOf_of_hasPullbacks`, hub #3148). Effectiveness of groupoids is not used.

**Route.** The backward direction of 6.2.3.10 follows the printed proof: the realized Čech
groupoid `p₀ : V → d` is a monomorphism through which `f` factors (HTT Proposition 6.2.3.4,
`CechTruncation.isTruncation_of_isCechNerveOf`), so `f^* [V] = ⊤ = f^* [d]`. Injectivity gives a
section of `p₀`, hence an equivalence, and the outer cone of the induced diagram is then a colimit
diagram. For the forward direction the printed proof first reduces to `[V] ⊆ [V']`; here the
order is reflected directly. With `w` the base change of `m'` along `m`, the Čech nerve of `f` is
pulled back along `m` and then along `w`. By universality the first pullback is a colimit diagram,
and its component at `[0]` is a base change of `f^* m`. The second is a Cartesian transformation
whose component at `[0]` is a monomorphism with a section, because `f^* m ≤ f^* m'`. Equivalences
descend along universal `N(Δ)ᵒᵖ`-indexed colimits
(`isEquivalenceEdge_apex_of_isCartesianTransformation_degreeVertex_zero`), so `w` is an
equivalence and `m ≤ m'`. Base change of effective epimorphisms (HTT Remark 6.2.3.8) is not
needed.

The lifting property of a pullback square in the homotopy category
(`exists_lift_of_isCartesianEdge`, for any edge of `Fun(Δ¹, C)` that is Cartesian for target
evaluation) uses the shared comparison
`ArrowHomotopyComparison.comparison` and its fullness (`exists_edge_of_comparison_hom`). The
proof that the outer cone is a colimit diagram builds the edge of the undercategory between the
two cones as in
`CechTruncation.isEquivalenceEdge_apexEdge_of_isColimitDiagram`. Private Book declarations reached
through `import all`: `stdSimplex_δ_zero_δ_two`, `stdSimplex_δ_one_δ_two` and
`isEquivalenceEdge_comp_const` (`Chapter6/MonomorphismCriteria`), `arrowEndpoint_of_point`
(`Chapter6/UniversalColimits`), `isIso_homMk_of_edge_eq` (`Chapter5/FactorizationSystems`), and
`CechTruncation.δ_zero_comp_simplicialJoinStdIso_inv` and
`CechTruncation.δ_one_comp_simplicialJoinStdIso_inv` (`Chapter6/CechMonomorphism`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint arrowVertexOfEdge
  arrowVertexOfEdge_endpoint_zero arrowVertexOfEdge_endpoint_one
  homMk_evaluatedEdge_arrowVertexOfEdge exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (comparison evaluatedEdge
  evaluatedEdge_naturality exists_edge_of_comparison_hom compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Monomorphisms into an object and the subobject poset -/

/-- An equivalence is a monomorphism: it is `(-2)`-truncated (HTT Example 5.5.6.13). -/
theorem isMonomorphism_of_isIso {C : SSet.{u}} [C.Quasicategory] {c d : C _⦋0⦌}
    (f : SSet.Edge c d) (hf : IsIso (homMk f)) : IsMonomorphism f :=
  ((isTruncatedMorphism_neg_two_iff_isIso f).2 hf).mono (by norm_num)

/-- A monomorphism `hom : source → x` of an ∞-category `C`, the representative of a subobject of
`x`. -/
structure InfinityMonoOver {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌) where
  /-- The source of the monomorphism. -/
  source : C _⦋0⦌
  /-- The monomorphism. -/
  hom : SSet.Edge source x
  /-- The morphism `hom` is a monomorphism, that is, `(-1)`-truncated. -/
  isMonomorphism : IsMonomorphism hom

namespace InfinityMonoOver

variable {C : SSet.{u}} [C.Quasicategory] {x : C _⦋0⦌}

/-- `m ≤ m'` when `m` factors through `m'` in the homotopy category of `C`, that is, when there
is a map from `m` to `m'` in the ∞-category `C_{/x}` (`InfinityMonoOver.le_iff_nonempty_edge`). -/
instance : Preorder (InfinityMonoOver x) where
  le m m' := ∃ h : HomotopyCategory.mk m.source ⟶ HomotopyCategory.mk m'.source,
    h ≫ homMk m'.hom = homMk m.hom
  le_refl m := ⟨𝟙 _, Category.id_comp _⟩
  le_trans _ _ _ := fun ⟨h, hh⟩ ⟨k, hk⟩ ↦ ⟨h ≫ k, by rw [Category.assoc, hk, hh]⟩

theorem le_def {m m' : InfinityMonoOver x} :
    m ≤ m' ↔ ∃ h : HomotopyCategory.mk m.source ⟶ HomotopyCategory.mk m'.source,
      h ≫ homMk m'.hom = homMk m.hom :=
  Iff.rfl

/-- The identity of `x`, the largest monomorphism into `x`. -/
protected def id (x : C _⦋0⦌) : InfinityMonoOver x where
  source := x
  hom := SSet.Edge.id x
  isMonomorphism :=
    isMonomorphism_of_isIso _ (by rw [SSet.HomotopyCategory.homMk_id]; infer_instance)

theorem le_id (m : InfinityMonoOver x) : m ≤ InfinityMonoOver.id x :=
  ⟨homMk m.hom, by simp [InfinityMonoOver.id]⟩

end InfinityMonoOver

/-- **The poset `Sub(x)` of subobjects of `x` (HTT §6.2.3, before Remark 6.2.3.9).** Monomorphisms
into `x`, identified when each factors through the other, ordered by factorization. -/
def InfinitySubobject {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌) : Type u :=
  Antisymmetrization (InfinityMonoOver x) (· ≤ ·)

namespace InfinitySubobject

variable {C : SSet.{u}} [C.Quasicategory] {x : C _⦋0⦌}

instance : PartialOrder (InfinitySubobject x) :=
  inferInstanceAs (PartialOrder (Antisymmetrization (InfinityMonoOver x) (· ≤ ·)))

/-- The subobject represented by a monomorphism. -/
def mk (m : InfinityMonoOver x) : InfinitySubobject x :=
  toAntisymmetrization (· ≤ ·) m

theorem mk_le_mk {m m' : InfinityMonoOver x} : mk m ≤ mk m' ↔ m ≤ m' :=
  toAntisymmetrization_le_toAntisymmetrization_iff

theorem mk_eq_mk {m m' : InfinityMonoOver x} : mk m = mk m' ↔ m ≤ m' ∧ m' ≤ m :=
  toAntisymmetrization_eq _ _ _

theorem mk_surjective : Function.Surjective (mk : InfinityMonoOver x → InfinitySubobject x) :=
  fun S ↦ ⟨ofAntisymmetrization _ S, toAntisymmetrization_ofAntisymmetrization _ S⟩

instance : OrderTop (InfinitySubobject x) where
  top := mk (InfinityMonoOver.id x)
  le_top S := by
    obtain ⟨m, rfl⟩ := mk_surjective S
    exact mk_le_mk.2 m.le_id

theorem top_eq : (⊤ : InfinitySubobject x) = mk (InfinityMonoOver.id x) := rfl

end InfinitySubobject

/-! ### Homotopy classes of edges -/

private theorem homMk_reindex {C : SSet.{u}} {x y x' y' : C _⦋0⦌} {e : SSet.Edge x y}
    {e' : SSet.Edge x' y'} (hx : x = x') (hy : y = y') (h : e.edge = e'.edge) :
    homMk e = eqToHom (congrArg HomotopyCategory.mk hx) ≫ homMk e' ≫
      eqToHom (congrArg HomotopyCategory.mk hy.symm) := by
  subst x' y'
  rw [SSet.Edge.ext h]
  simp

private theorem homMk_eq_eqToHom {C : SSet.{u}} {x y : C _⦋0⦌} {e : SSet.Edge x y}
    (h : e.edge = (SSet.Edge.id y).edge) (hxy : x = y) :
    homMk e = eqToHom (congrArg HomotopyCategory.mk hxy) := by
  rw [homMk_reindex hxy rfl h]
  simp

/-! ### Lifting factorizations along pullback squares -/

/-- The class in the homotopy category of `C` of the arrow given by a vertex of `Fun(Δ¹, C)`. -/
private abbrev arr {C : SSet.{u}} (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    HomotopyCategory.mk ((arrowEndpoint C 0).app _ v) ⟶
      HomotopyCategory.mk ((arrowEndpoint C 1).app _ v) :=
  homMk (evaluatedEdge v)

/-- The square of an edge `F` of `Fun(Δ¹, C)` commutes in the homotopy category of `C`. -/
private theorem arr_square {C : SSet.{u}} {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    (F : SSet.Edge v w) :
    homMk (F.map (arrowEndpoint C 0)) ≫ arr w = arr v ≫ homMk (F.map (arrowEndpoint C 1)) := by
  have h := evaluatedEdge_naturality (homMk F)
  simp only [SSet.mapHomotopyCategory_map_homMk] at h
  exact h

/-- `exists_lift_of_isCartesianEdge`, stated with `evaluatedEdge`. -/
private theorem exists_lift_of_isCartesianEdge_aux {C : SSet.{u}} [C.Quasicategory]
    {s t : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (F : SSet.Edge s t)
    (hF : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F.edge))
    {z : C _⦋0⦌} (φ : HomotopyCategory.mk z ⟶ HomotopyCategory.mk ((arrowEndpoint C 1).app _ s))
    (ψ : HomotopyCategory.mk z ⟶ HomotopyCategory.mk ((arrowEndpoint C 0).app _ t))
    (h : ψ ≫ arr t = φ ≫ homMk (F.map (arrowEndpoint C 1))) :
    ∃ χ : HomotopyCategory.mk z ⟶ HomotopyCategory.mk ((arrowEndpoint C 0).app _ s),
      χ ≫ arr s = φ := by
  obtain ⟨φe, hφe⟩ : ∃ e : SSet.Edge z ((arrowEndpoint C 1).app _ s), homMk e = φ :=
    exists_edge_of_homotopyCategory_hom φ
  let b := arrowVertexOfEdge φe
  have hb₀ : (arrowEndpoint C 0).app _ b = z := arrowVertexOfEdge_endpoint_zero φe
  have hb₁ : (arrowEndpoint C 1).app _ b = (arrowEndpoint C 1).app _ s :=
    arrowVertexOfEdge_endpoint_one φe
  have harrb : arr b = eqToHom (congrArg HomotopyCategory.mk hb₀) ≫ φ ≫
      eqToHom (congrArg HomotopyCategory.mk hb₁.symm) := by
    rw [arr, homMk_evaluatedEdge_arrowVertexOfEdge, hφe]
  have hw : (eqToHom (congrArg HomotopyCategory.mk hb₀) ≫ ψ) ≫ arr t =
      arr b ≫ eqToHom (congrArg HomotopyCategory.mk hb₁) ≫ homMk (F.map (arrowEndpoint C 1)) := by
    rw [harrb, Category.assoc, h]
    simp
  let τ : (comparison C).obj (HomotopyCategory.mk b) ⟶ (comparison C).obj (HomotopyCategory.mk t) :=
    Arrow.homMk (eqToHom (congrArg HomotopyCategory.mk hb₀) ≫ ψ)
      (eqToHom (congrArg HomotopyCategory.mk hb₁) ≫ homMk (F.map (arrowEndpoint C 1))) hw
  obtain ⟨Fe, hFe⟩ := exists_edge_of_comparison_hom τ
  have hFe₁ : homMk (Fe.map (arrowEndpoint C 1)) =
      eqToHom (congrArg HomotopyCategory.mk hb₁) ≫ homMk (F.map (arrowEndpoint C 1)) := by
    have := congrArg Arrow.Hom.right hFe
    simp only [LeanFormalizations.Quasicategories.ArrowHomotopyComparison.comparison_map_right,
      SSet.mapHomotopyCategory_map_homMk, τ] at this
    exact this
  obtain ⟨cs⟩ := compStruct_of_homMk_comp_eq (e := SSet.Edge.id ((arrowEndpoint C 1).app _ s))
    (f := F.map (arrowEndpoint C 1))
    (g := (Fe.map (arrowEndpoint C 1)).ofEq hb₁ rfl) (by
      rw [homMk_reindex (e := (Fe.map (arrowEndpoint C 1)).ofEq hb₁ rfl)
        (e' := Fe.map (arrowEndpoint C 1)) hb₁.symm rfl rfl, hFe₁]
      simp)
  obtain ⟨σ, hσ₀, hσ₁, hσp⟩ := hF.exists_triangle (SSet.yonedaEquiv.symm Fe.edge)
    (by rw [SSet.Edge.δ_zero_yonedaEquiv_symm, SSet.Edge.δ_zero_yonedaEquiv_symm])
    (SSet.yonedaEquiv.symm cs.simplex)
    (by rw [SSet.Edge.CompStruct.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]; rfl)
    (by rw [SSet.Edge.CompStruct.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]; rfl)
  have hsrc : ((ihom (Δ[1] : SSet.{u})).obj C).δ 1 (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ σ)) = b := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_one_δ_two,
      Category.assoc, hσ₁, SSet.Edge.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]
  have htgt : ((ihom (Δ[1] : SSet.{u})).obj C).δ 0 (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ σ)) = s := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_zero_δ_two,
      Category.assoc, hσ₀, SSet.Edge.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]
  let Ge : SSet.Edge b s := SSet.Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ σ)) hsrc htgt
  have hGe₁ : homMk (Ge.map (arrowEndpoint C 1)) = eqToHom (congrArg HomotopyCategory.mk hb₁) := by
    refine homMk_eq_eqToHom ?_ hb₁
    change (arrowEndpoint C 1).app _ (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ σ)) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hσp,
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, cs.d₂]
  refine ⟨eqToHom (congrArg HomotopyCategory.mk hb₀.symm) ≫ homMk (Ge.map (arrowEndpoint C 0)), ?_⟩
  rw [Category.assoc, arr_square Ge, hGe₁, harrb]
  simp

/-! ### Pullbacks of monomorphisms -/

private theorem src_eq_of_edge_eq {C : SSet.{u}} {x y x' y' : C _⦋0⦌} {e : SSet.Edge x y}
    {e' : SSet.Edge x' y'} (h : e.edge = e'.edge) : x = x' := by
  rw [← e.src_eq, h, e'.src_eq]

private theorem tgt_eq_of_edge_eq {C : SSet.{u}} {x y x' y' : C _⦋0⦌} {e : SSet.Edge x y}
    {e' : SSet.Edge x' y'} (h : e.edge = e'.edge) : y = y' := by
  rw [← e.tgt_eq, h, e'.tgt_eq]

private theorem homMk_eq_of_edge_eq {C : SSet.{u}} {x y x' y' : C _⦋0⦌} {e : SSet.Edge x y}
    {e' : SSet.Edge x' y'} (h : e.edge = e'.edge) :
    homMk e = eqToHom (congrArg HomotopyCategory.mk (src_eq_of_edge_eq h)) ≫ homMk e' ≫
      eqToHom (congrArg HomotopyCategory.mk (tgt_eq_of_edge_eq h).symm) :=
  homMk_reindex (src_eq_of_edge_eq h) (tgt_eq_of_edge_eq h) h

private theorem isMonomorphism_congr {C : SSet.{u}} [C.Quasicategory] {x y x' y' : C _⦋0⦌}
    {e : SSet.Edge x y} {e' : SSet.Edge x' y'} (h : e.edge = e'.edge) :
    IsMonomorphism e ↔ IsMonomorphism e' := by
  have hx := src_eq_of_edge_eq h
  have hy := tgt_eq_of_edge_eq h
  subst hx hy
  rw [SSet.Edge.ext h]

private theorem evaluatedEdge_edge {C : SSet.{u}} (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    (evaluatedEdge v).edge = SSet.yonedaEquiv (arrowVertexEquiv C v) :=
  LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge_edge_uncurry v

/-- `F` is a pullback square of `m : a → d` along `f : c → d`: an edge of `Fun(Δ¹, C)` over `f`
with target `m`, Cartesian for target evaluation. -/
private def IsMonoPullbackSquare {C : SSet.{u}}
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    {a c d : C _⦋0⦌} (f : SSet.Edge c d) (m : SSet.Edge a d) : Prop :=
  IsCartesianEdge (arrowEndpoint C 1) F ∧ F ≫ arrowEndpoint C 1 = SSet.yonedaEquiv.symm f.edge ∧
    arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ F)) = SSet.yonedaEquiv.symm m.edge

private theorem exists_isMonoPullbackSquare {C : SSet.{u}} [C.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint C 1)) {a c d : C _⦋0⦌} (f : SSet.Edge c d)
    (m : SSet.Edge a d) : ∃ F, IsMonoPullbackSquare F f m := by
  let v := (arrowVertexEquiv C).symm (SSet.yonedaEquiv.symm m.edge)
  obtain ⟨F, hF₀, hF₁, hF⟩ := hp.2 (SSet.yonedaEquiv.symm f.edge) (SSet.const v) (by
    rw [arrowEndpoint_of_point, SSet.yonedaEquiv_const, Equiv.apply_symm_apply,
      edgeEndpointPoint_one,
      SSet.Edge.δ_zero_yonedaEquiv_symm, SSet.Edge.δ_zero_yonedaEquiv_symm])
  refine ⟨F, hF, hF₁, ?_⟩
  rw [hF₀, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]

/-- The source vertex of a pullback square. -/
private abbrev pullbackVertex {C : SSet.{u}}
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌ :=
  ((ihom (Δ[1] : SSet.{u})).obj C).δ 1 (SSet.yonedaEquiv F)

private theorem pullbackVertex_target {C : SSet.{u}}
    {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C} {a c d : C _⦋0⦌}
    {f : SSet.Edge c d} {m : SSet.Edge a d} (hF : IsMonoPullbackSquare F f m) :
    (arrowEndpoint C 1).app _ (pullbackVertex F) = c := by
  rw [pullbackVertex, ← stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_comp, Category.assoc,
    hF.2.1, SSet.Edge.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]

/-- The pulled back arrow `f^* m : a ×_d c → c` of a pullback square. -/
private def pullbackEdge {C : SSet.{u}}
    {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C} {a c d : C _⦋0⦌}
    {f : SSet.Edge c d} {m : SSet.Edge a d} (hF : IsMonoPullbackSquare F f m) :
    SSet.Edge ((arrowEndpoint C 0).app _ (pullbackVertex F)) c :=
  (evaluatedEdge (pullbackVertex F)).ofEq rfl (pullbackVertex_target hF)

private theorem pullbackEdge_edge {C : SSet.{u}}
    {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C} {a c d : C _⦋0⦌}
    {f : SSet.Edge c d} {m : SSet.Edge a d} (hF : IsMonoPullbackSquare F f m) :
    (pullbackEdge hF).edge =
      SSet.yonedaEquiv (arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ F))) := by
  rw [stdSimplex.yonedaEquiv_δ_comp]
  exact evaluatedEdge_edge _

private theorem homMk_ofEq {C : SSet.{u}} {x y y' : C _⦋0⦌} (e : SSet.Edge x y) (h : y = y') :
    homMk (e.ofEq rfl h) = homMk e ≫ eqToHom (congrArg HomotopyCategory.mk h) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  rfl

private theorem homMk_pullbackEdge {C : SSet.{u}}
    {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C} {a c d : C _⦋0⦌}
    {f : SSet.Edge c d} {m : SSet.Edge a d} (hF : IsMonoPullbackSquare F f m) :
    homMk (pullbackEdge hF) = arr (pullbackVertex F) ≫
      eqToHom (congrArg HomotopyCategory.mk (pullbackVertex_target hF)) :=
  homMk_ofEq _ _

private theorem arrowVertexEdge_eq_evaluatedEdge {C : SSet.{u}}
    (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) : arrowVertexEdge v = evaluatedEdge v :=
  SSet.Edge.ext ((arrowVertexEdge_edge_eq v).trans (evaluatedEdge_edge v).symm)

private theorem app_obj₀Equiv_symm {C : SSet.{u}}
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (i : Fin 2) :
    F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
      SSet.yonedaEquiv (stdSimplex.δ (if i = 0 then 1 else 0 : Fin 2) ≫ F) := by
  rw [SSet.yonedaEquiv_comp]
  congr 1
  apply stdSimplex.ext
  intro j
  fin_cases i <;> fin_cases j <;> rfl

/-- **HTT Remark 5.5.6.12 for monomorphisms**, in the form used here: the pulled back arrow of a
pullback square of a monomorphism is a monomorphism. -/
private theorem isMonomorphism_pullbackEdge {C : SSet.{u}} [C.Quasicategory]
    {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C} {a c d : C _⦋0⦌}
    {f : SSet.Edge c d} {m : SSet.Edge a d} (hF : IsMonoPullbackSquare F f m)
    (hm : IsMonomorphism m) :
    IsMonomorphism (pullbackEdge hF) := by
  have hlim := (isCartesianEdge_arrowTarget_iff_isLimitDiagram F).1 hF.1
  have h := hlim.isTruncatedMorphism_of_pullback (k := -1) (by
    rw [app_obj₀Equiv_symm]
    refine (isMonomorphism_congr ?_).1 hm
    rw [arrowVertexEdge_edge_eq]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte, hF.2.2, Equiv.apply_symm_apply])
  rw [app_obj₀Equiv_symm] at h
  refine (isMonomorphism_congr ?_).1 h
  rw [arrowVertexEdge_edge_eq, pullbackEdge_edge]
  rfl

private theorem evaluatedEdge_target_edge {C : SSet.{u}}
    {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C} {a c d : C _⦋0⦌}
    {f : SSet.Edge c d} {m : SSet.Edge a d} (hF : IsMonoPullbackSquare F f m) :
    (evaluatedEdge ((((ihom (Δ[1] : SSet.{u})).obj C)).δ 0 (SSet.yonedaEquiv F))).edge =
      m.edge := by
  rw [evaluatedEdge_edge, ← stdSimplex.yonedaEquiv_δ_comp, hF.2.2, Equiv.apply_symm_apply]

/-- The map `a ×_d c → a` of a pullback square: its component on sources. -/
private def pullbackSourceEdge {C : SSet.{u}}
    {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C} {a c d : C _⦋0⦌}
    {f : SSet.Edge c d} {m : SSet.Edge a d} (hF : IsMonoPullbackSquare F f m) :
    SSet.Edge ((arrowEndpoint C 0).app _ (pullbackVertex F)) a :=
  ((SSet.Edge.mk' (SSet.yonedaEquiv F)).map (arrowEndpoint C 0)).ofEq rfl
    (src_eq_of_edge_eq (evaluatedEdge_target_edge hF))

private theorem pullbackSourceEdge_edge {C : SSet.{u}}
    {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C} {a c d : C _⦋0⦌}
    {f : SSet.Edge c d} {m : SSet.Edge a d} (hF : IsMonoPullbackSquare F f m) :
    (pullbackSourceEdge hF).edge = SSet.yonedaEquiv (F ≫ arrowEndpoint C 0) :=
  rfl

/-- **Factorizations lift along pullback squares, in the homotopy category.** Let `F : s → t` be
an edge of `Fun(Δ¹, C)` that is Cartesian for target evaluation, that is, a pullback square, and
let `g` be its image under target evaluation. A map `ψ` from `z` to the source of the arrow `t`
and a map `φ` from `z` to the target of `s` with `ψ ≫ t = φ ≫ g` in the homotopy category give a
map `χ` from `z` to the source of `s` with `χ ≫ s = φ`. -/
theorem exists_lift_of_isCartesianEdge {C : SSet.{u}} [C.Quasicategory]
    {s t : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (F : SSet.Edge s t)
    (hF : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F.edge))
    {z : C _⦋0⦌} (φ : HomotopyCategory.mk z ⟶ HomotopyCategory.mk ((arrowEndpoint C 1).app _ s))
    (ψ : HomotopyCategory.mk z ⟶ HomotopyCategory.mk ((arrowEndpoint C 0).app _ t))
    (h : ψ ≫ homMk (arrowVertexEdge t) = φ ≫ homMk (F.map (arrowEndpoint C 1))) :
    ∃ χ : HomotopyCategory.mk z ⟶ HomotopyCategory.mk ((arrowEndpoint C 0).app _ s),
      χ ≫ homMk (arrowVertexEdge s) = φ := by
  rw [arrowVertexEdge_eq_evaluatedEdge] at h ⊢
  exact exists_lift_of_isCartesianEdge_aux F hF φ ψ h

/-- The square of a pullback square commutes in the homotopy category. -/
private theorem pullback_square {C : SSet.{u}} [C.Quasicategory]
    {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C} {a c d : C _⦋0⦌}
    {f : SSet.Edge c d} {m : SSet.Edge a d} (hF : IsMonoPullbackSquare F f m) :
    homMk (pullbackSourceEdge hF) ≫ homMk m = homMk (pullbackEdge hF) ≫ homMk f := by
  let EF := SSet.Edge.mk' (SSet.yonedaEquiv F)
  have hsq := arr_square EF
  have ht := evaluatedEdge_target_edge hF
  have hb : (EF.map (arrowEndpoint C 1)).edge = f.edge := by
    rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, ← SSet.yonedaEquiv_comp, hF.2.1,
      Equiv.apply_symm_apply]
  rw [arr, arr, homMk_eq_of_edge_eq ht, homMk_eq_of_edge_eq hb] at hsq
  rw [pullbackSourceEdge, homMk_ofEq, homMk_pullbackEdge]
  have h2 := hsq =≫ eqToHom (congrArg HomotopyCategory.mk (tgt_eq_of_edge_eq hb))
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h2
  simpa [arr] using h2

private theorem exists_pullback_square {C : SSet.{u}} [C.Quasicategory]
    {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C} {a c d : C _⦋0⦌}
    {f : SSet.Edge c d} {m : SSet.Edge a d} (hF : IsMonoPullbackSquare F f m) :
    ∃ k : HomotopyCategory.mk ((arrowEndpoint C 0).app _ (pullbackVertex F)) ⟶
        HomotopyCategory.mk a, k ≫ homMk m = homMk (pullbackEdge hF) ≫ homMk f :=
  ⟨_, pullback_square hF⟩

/-- **The universal property of a pullback square, in the homotopy category.** If `F` is a
pullback square of `m : a → d` along `f : c → d`, then a map `φ : z → c` factors through the
pulled back arrow as soon as `φ ≫ f` factors through `m`. -/
private theorem exists_lift_of_isPullbackSquare {C : SSet.{u}} [C.Quasicategory]
    {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C} {a c d : C _⦋0⦌}
    {f : SSet.Edge c d} {m : SSet.Edge a d} (hF : IsMonoPullbackSquare F f m) {z : C _⦋0⦌}
    (φ : HomotopyCategory.mk z ⟶ HomotopyCategory.mk c)
    (ψ : HomotopyCategory.mk z ⟶ HomotopyCategory.mk a) (h : ψ ≫ homMk m = φ ≫ homMk f) :
    ∃ χ : HomotopyCategory.mk z ⟶
        HomotopyCategory.mk ((arrowEndpoint C 0).app _ (pullbackVertex F)),
      χ ≫ homMk (pullbackEdge hF) = φ := by
  let EF := SSet.Edge.mk' (SSet.yonedaEquiv F)
  have ht := evaluatedEdge_target_edge hF
  have hb : (EF.map (arrowEndpoint C 1)).edge = f.edge := by
    rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, ← SSet.yonedaEquiv_comp, hF.2.1,
      Equiv.apply_symm_apply]
  obtain ⟨χ, hχ⟩ := exists_lift_of_isCartesianEdge_aux EF
    (by rw [SSet.Edge.mk'_edge, Equiv.symm_apply_apply]; exact hF.1)
    (φ ≫ eqToHom (congrArg HomotopyCategory.mk (src_eq_of_edge_eq hb).symm))
    (ψ ≫ eqToHom (congrArg HomotopyCategory.mk (src_eq_of_edge_eq ht).symm)) (by
      rw [arr, homMk_eq_of_edge_eq ht, homMk_eq_of_edge_eq hb]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [reassoc_of% h])
  refine ⟨χ, ?_⟩
  rw [homMk_pullbackEdge, reassoc_of% hχ]
  simp

/-! ### The pullback map `f^* : Sub(d) → Sub(c)` -/

namespace InfinityMonoOver

variable {C : SSet.{u}} [C.Quasicategory]

private theorem exists_pullbackSquare (hp : IsCartesianFibration (arrowEndpoint C 1))
    {c d : C _⦋0⦌} (f : SSet.Edge c d) (m : InfinityMonoOver d) :
    ∃ F, IsMonoPullbackSquare F f m.hom :=
  exists_isMonoPullbackSquare hp f m.hom

/-- **Pullback of a monomorphism.** If `C` admits pullbacks, the base change `c ×_d a → c` of a
monomorphism `m : a → d` along `f : c → d`, a monomorphism by HTT Remark 5.5.6.12. The pullback
square is chosen; `le_pullback_iff` characterizes the result up to equivalence. -/
protected def pullback (hp : IsCartesianFibration (arrowEndpoint C 1)) {c d : C _⦋0⦌}
    (f : SSet.Edge c d) (m : InfinityMonoOver d) : InfinityMonoOver c where
  source := _
  hom := pullbackEdge (exists_pullbackSquare hp f m).choose_spec
  isMonomorphism := isMonomorphism_pullbackEdge (exists_pullbackSquare hp f m).choose_spec
    m.isMonomorphism

/-- The pulled back monomorphism maps to `m` over `f`, in the homotopy category. -/
theorem exists_pullback_comp (hp : IsCartesianFibration (arrowEndpoint C 1)) {c d : C _⦋0⦌}
    (f : SSet.Edge c d) (m : InfinityMonoOver d) :
    ∃ k : HomotopyCategory.mk (InfinityMonoOver.pullback hp f m).source ⟶
        HomotopyCategory.mk m.source,
      k ≫ homMk m.hom = homMk (InfinityMonoOver.pullback hp f m).hom ≫ homMk f :=
  exists_pullback_square (exists_pullbackSquare hp f m).choose_spec

/-- **The universal property of `f^* m`**, in the homotopy category: a map `φ : z → c` factors
through `f^* m` exactly when `φ ≫ f` factors through `m`. -/
theorem exists_comp_pullback_iff (hp : IsCartesianFibration (arrowEndpoint C 1)) {c d : C _⦋0⦌}
    (f : SSet.Edge c d) (m : InfinityMonoOver d) {z : C _⦋0⦌}
    (φ : HomotopyCategory.mk z ⟶ HomotopyCategory.mk c) :
    (∃ χ : HomotopyCategory.mk z ⟶ HomotopyCategory.mk (InfinityMonoOver.pullback hp f m).source,
      χ ≫ homMk (InfinityMonoOver.pullback hp f m).hom = φ) ↔
    ∃ ψ : HomotopyCategory.mk z ⟶ HomotopyCategory.mk m.source,
      ψ ≫ homMk m.hom = φ ≫ homMk f := by
  constructor
  · rintro ⟨χ, rfl⟩
    obtain ⟨k, hk⟩ := exists_pullback_comp hp f m
    exact ⟨χ ≫ k, by rw [Category.assoc, hk, Category.assoc]⟩
  · rintro ⟨ψ, hψ⟩
    exact exists_lift_of_isPullbackSquare (exists_pullbackSquare hp f m).choose_spec φ ψ hψ

/-- `n ≤ f^* m` exactly when `n ≫ f` factors through `m`. -/
theorem le_pullback_iff (hp : IsCartesianFibration (arrowEndpoint C 1)) {c d : C _⦋0⦌}
    (f : SSet.Edge c d) (m : InfinityMonoOver d) (n : InfinityMonoOver c) :
    n ≤ InfinityMonoOver.pullback hp f m ↔
      ∃ ψ : HomotopyCategory.mk n.source ⟶ HomotopyCategory.mk m.source,
      ψ ≫ homMk m.hom = homMk n.hom ≫ homMk f :=
  exists_comp_pullback_iff hp f m (homMk n.hom)

theorem pullback_mono (hp : IsCartesianFibration (arrowEndpoint C 1)) {c d : C _⦋0⦌}
    (f : SSet.Edge c d) : Monotone (InfinityMonoOver.pullback hp f) := by
  intro m m' ⟨h, hh⟩
  obtain ⟨k, hk⟩ := exists_pullback_comp hp f m
  exact (le_pullback_iff hp f m' _).2 ⟨k ≫ h, by rw [Category.assoc, hh, hk]⟩

/-- **Functoriality of pullback** up to equivalence: for a triangle `h ≃ g ∘ f`, the monomorphisms
`h^* m` and `f^* (g^* m)` factor through each other. -/
theorem pullback_comp_le (hp : IsCartesianFibration (arrowEndpoint C 1)) {c d e : C _⦋0⦌}
    {f : SSet.Edge c d} {g : SSet.Edge d e} {h : SSet.Edge c e}
    (hfg : homMk f ≫ homMk g = homMk h) (m : InfinityMonoOver e) :
    InfinityMonoOver.pullback hp h m ≤
        InfinityMonoOver.pullback hp f (InfinityMonoOver.pullback hp g m) ∧
      InfinityMonoOver.pullback hp f (InfinityMonoOver.pullback hp g m) ≤
        InfinityMonoOver.pullback hp h m := by
  constructor
  · obtain ⟨k, hk⟩ := exists_pullback_comp hp h m
    obtain ⟨ψ, hψ⟩ := (exists_comp_pullback_iff hp g m
      (homMk (InfinityMonoOver.pullback hp h m).hom ≫ homMk f)).2
        ⟨k, by rw [hk, Category.assoc, hfg]⟩
    exact (le_pullback_iff hp f _ _).2 ⟨ψ, hψ⟩
  · obtain ⟨k₁, hk₁⟩ := exists_pullback_comp hp f (InfinityMonoOver.pullback hp g m)
    obtain ⟨k₂, hk₂⟩ := exists_pullback_comp hp g m
    exact (le_pullback_iff hp h m _).2
      ⟨k₁ ≫ k₂, by rw [Category.assoc, hk₂, reassoc_of% hk₁, hfg]⟩

/-- The pullback of the identity is the largest subobject. -/
theorem id_le_pullback (hp : IsCartesianFibration (arrowEndpoint C 1)) {c d : C _⦋0⦌}
    (f : SSet.Edge c d) {m : InfinityMonoOver d}
    (hm : ∃ ψ : HomotopyCategory.mk c ⟶ HomotopyCategory.mk m.source, ψ ≫ homMk m.hom = homMk f) :
    InfinityMonoOver.id c ≤ InfinityMonoOver.pullback hp f m := by
  obtain ⟨ψ, hψ⟩ := hm
  exact (le_pullback_iff hp f m _).2 ⟨ψ, by simp [InfinityMonoOver.id, hψ]⟩

end InfinityMonoOver

namespace InfinitySubobject

variable {C : SSet.{u}} [C.Quasicategory]

/-- **The pullback map `f^* : Sub(d) → Sub(c)`** along `f : c → d` (HTT §6.2.3, before Remark
6.2.3.9), induced by base change of monomorphisms. -/
protected def pullback (hp : IsCartesianFibration (arrowEndpoint C 1)) {c d : C _⦋0⦌}
    (f : SSet.Edge c d) :
    InfinitySubobject d →o InfinitySubobject c :=
  OrderHom.antisymmetrization ⟨InfinityMonoOver.pullback hp f, InfinityMonoOver.pullback_mono hp f⟩

theorem pullback_mk (hp : IsCartesianFibration (arrowEndpoint C 1)) {c d : C _⦋0⦌}
    (f : SSet.Edge c d) (m : InfinityMonoOver d) :
    InfinitySubobject.pullback hp f (mk m) = mk (InfinityMonoOver.pullback hp f m) :=
  OrderHom.antisymmetrization_apply_mk _ _

/-- **`(g ∘ f)^* = f^* ∘ g^*`** for every triangle `h ≃ g ∘ f` in the homotopy category. -/
theorem pullback_comp (hp : IsCartesianFibration (arrowEndpoint C 1)) {c d e : C _⦋0⦌}
    {f : SSet.Edge c d} {g : SSet.Edge d e} {h : SSet.Edge c e}
    (hfg : homMk f ≫ homMk g = homMk h) :
    InfinitySubobject.pullback hp h =
      (InfinitySubobject.pullback hp f).comp (InfinitySubobject.pullback hp g) := by
  ext S
  obtain ⟨m, rfl⟩ := mk_surjective S
  simp only [OrderHom.comp_coe, Function.comp_apply, pullback_mk]
  exact mk_eq_mk.2 (InfinityMonoOver.pullback_comp_le hp hfg m)

/-- `f^* ⊤ = ⊤`. -/
theorem pullback_top (hp : IsCartesianFibration (arrowEndpoint C 1)) {c d : C _⦋0⦌}
    (f : SSet.Edge c d) : InfinitySubobject.pullback hp f ⊤ = ⊤ := by
  rw [top_eq, pullback_mk]
  refine le_antisymm le_top (mk_le_mk.2 (InfinityMonoOver.id_le_pullback hp f ⟨homMk f, ?_⟩))
  simp [InfinityMonoOver.id]

/-- **Every pullback square represents `f^* [m]`.** Let `F` be an edge of `Fun(Δ¹, C)` over
`f : c → d`, Cartesian for target evaluation, whose target arrow is `m`. If the source arrow of
`F` is the monomorphism `n`, then `f^* [m] = [n]`: the subobject does not depend on the chosen
pullback square. -/
theorem pullback_mk_eq_mk_of_isCartesianEdge (hp : IsCartesianFibration (arrowEndpoint C 1))
    {c d : C _⦋0⦌} (f : SSet.Edge c d) (m : InfinityMonoOver d) (n : InfinityMonoOver c)
    {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hF : IsCartesianEdge (arrowEndpoint C 1) F)
    (hFf : F ≫ arrowEndpoint C 1 = SSet.yonedaEquiv.symm f.edge)
    (hFm : arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ F)) =
      SSet.yonedaEquiv.symm m.hom.edge)
    (hFn : arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ F)) =
      SSet.yonedaEquiv.symm n.hom.edge) :
    InfinitySubobject.pullback hp f (mk m) = mk n := by
  have hsq : IsMonoPullbackSquare F f m.hom := ⟨hF, hFf, hFm⟩
  have hedge : (pullbackEdge hsq).edge = n.hom.edge := by
    rw [pullbackEdge_edge, hFn, Equiv.apply_symm_apply]
  have hpe := homMk_eq_of_edge_eq hedge
  rw [pullback_mk]
  refine mk_eq_mk.2 ⟨?_, (InfinityMonoOver.le_pullback_iff hp f m n).2
    ⟨eqToHom (congrArg HomotopyCategory.mk (src_eq_of_edge_eq hedge)).symm ≫
      homMk (pullbackSourceEdge hsq), ?_⟩⟩
  · obtain ⟨k, hk⟩ := InfinityMonoOver.exists_pullback_comp hp f m
    obtain ⟨χ, hχ⟩ := exists_lift_of_isPullbackSquare hsq _ k hk
    refine ⟨χ ≫ eqToHom (congrArg HomotopyCategory.mk (src_eq_of_edge_eq hedge)), ?_⟩
    rw [← hχ, hpe]
    simp
  · rw [Category.assoc, pullback_square hsq, hpe]
    simp

end InfinitySubobject

/-! ### Monomorphisms with a section, and maps in `C_{/x}` -/

/-- **A monomorphism with a section is an equivalence.** Let `C` admit pullbacks and let
`m : a → x` be a monomorphism with `s ≫ m = id` in the homotopy category. Since `m` is a
monomorphism, the square with two identities over `m` is a pullback. Lifting the degenerate
2-simplex at `m` of `Fun(Δ¹, C)` along the 2-simplex `s ≫ m = id` exhibits `m` as a base change
of `id_a` along `s` (HTT Proposition 2.4.1.7), so `m` is an equivalence. -/
theorem InfinityMonoOver.isIso_of_id_le {C : SSet.{u}} [C.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint C 1)) {x : C _⦋0⦌} (m : InfinityMonoOver x)
    (h : InfinityMonoOver.id x ≤ m) : IsIso (homMk m.hom) := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  obtain ⟨s, hs⟩ := h
  obtain ⟨se, rfl⟩ : ∃ e : SSet.Edge x m.source, homMk e = s :=
    exists_edge_of_homotopyCategory_hom s
  obtain ⟨cs⟩ := compStruct_of_homMk_comp_eq (e := se) (f := m.hom) (g := SSet.Edge.id x) hs
  let m' : (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm m.hom.edge
  let E₁ := minSquare m'
  have hE₁ : IsCartesianEdge (arrowEndpoint C 1) E₁ :=
    (isMonomorphism_iff_isCartesianEdge_minSquare hp m.hom).1 m.isMonomorphism
  let t := SSet.yonedaEquiv (stdSimplex.δ 0 ≫ E₁)
  have ht : arrowVertexEquiv C t = m' := arrowVertexEquiv_δ_zero_minSquare m'
  have ht₁ : (arrowEndpoint C 1).app _ t = x := by
    have h1 := arrowEndpoint_of_point (SSet.const t) 1
    rw [SSet.yonedaEquiv_const, ht, edgeEndpointPoint_one, SSet.Edge.δ_zero_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero] at h1
    have h2 := congrArg SSet.yonedaEquiv h1
    rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h2
  let fdeg : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    SSet.yonedaEquiv.symm (SSet.Edge.id t).edge
  obtain ⟨σ, hσ₀, hσ₁, hσp⟩ := hE₁.exists_triangle fdeg
    (by rw [SSet.Edge.δ_zero_yonedaEquiv_symm, Equiv.symm_apply_apply])
    (SSet.yonedaEquiv.symm cs.simplex)
    (by rw [SSet.Edge.CompStruct.δ_zero_yonedaEquiv_symm, minSquare_comp_arrowEndpoint_one])
    (by
      rw [SSet.Edge.CompStruct.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp,
        ← SSet.Edge.map_edge, SSet.Edge.map_id, SSet.Edge.id_edge, SSet.Edge.id_edge, ht₁])
  have hfdeg : IsCartesianEdge (arrowEndpoint C 1) fdeg :=
    ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint C 1)
      (SSet.Edge.id t)).1 (by rw [SSet.HomotopyCategory.homMk_id]; infer_instance)).1
  have hD : IsCartesianEdge (arrowEndpoint C 1) (stdSimplex.δ 2 ≫ σ) :=
    (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint C 1) σ
      (by rw [hσ₀]; exact hE₁)).2 (by rw [hσ₁]; exact hfdeg)
  have h := isEquivalenceEdge_source_of_isCartesianEdge hD (by
    rw [← Category.assoc, stdSimplex_δ_zero_δ_two, Category.assoc, hσ₀,
      arrowVertexEquiv_δ_one_minSquare]
    exact isEquivalenceEdge_comp_const _ _)
  rw [← Category.assoc, stdSimplex_δ_one_δ_two, Category.assoc, hσ₁,
    SSet.Edge.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply, ht] at h
  exact isIso_homMk_of_edge_eq _ _ (by rw [SSet.Edge.mk'_edge, Equiv.apply_symm_apply]) h

private theorem stdSimplex_map_tensorHomOf_δ_id (i : Fin 2) :
    stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌)) =
      (stdSimplex.δ i.castSucc : (Δ[1] : SSet.{u}) ⟶ Δ[2]) := by
  rw [CosimplicialObject.δ]
  congr 1
  ext j : 3
  fin_cases i <;> fin_cases j <;> rfl

private theorem δ_comp_simplicialJoinStdIso_one_zero_inv (i : Fin 2) :
    stdSimplex.δ i.castSucc ≫ (simplicialJoinStdIso.{u} 1 0).inv =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
  have h := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ i) (𝟙 ⦋0⦌)
  rw [CategoryTheory.Functor.map_id, stdSimplex_map_tensorHomOf_δ_id] at h
  rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rfl

/-- **Maps in `C_{/x}` are factorizations.** An edge from `m : a → x` to `n : b → x` in the
overcategory `C_{/x}` is a 2-simplex of `C` with faces `m` and `n`, so `m` factors through `n` in
the homotopy category. -/
theorem exists_comp_eq_of_edge_overcategoryVertex {C : SSet.{u}} {x a b : C _⦋0⦌}
    {m : SSet.Edge a x} {n : SSet.Edge b x}
    (e : SSet.Edge (overcategoryVertex m) (overcategoryVertex n)) :
    ∃ h : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b, h ≫ homMk n = homMk m := by
  let J := (simplicialOvercategoryHomEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) Δ[1]
    (SSet.yonedaEquiv.symm e.edge)).val
  have hJ (i : Fin 2) {v} (hv : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).δ i
      e.edge = v) :
      simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ J =
        (simplicialOvercategoryVertexEquiv _ v).val := by
    rw [← simplicialOvercategoryHomEquiv_naturality, stdSimplex.δ_comp_yonedaEquiv_symm, hv,
      simplicialOvercategoryVertexEquiv_apply_val]
  let σ : (Δ[2] : SSet.{u}) ⟶ C := (simplicialJoinStdIso 1 0).inv ≫ J
  have hσ (i : Fin 2) {c : C _⦋0⦌} (k : SSet.Edge c x)
      (hv : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).δ i e.edge =
        overcategoryVertex k) :
      C.δ i.castSucc (SSet.yonedaEquiv σ) = k.edge := by
    have : stdSimplex.δ i.castSucc ≫ σ = SSet.yonedaEquiv.symm k.edge := by
      dsimp only [σ]
      rw [← Category.assoc, δ_comp_simplicialJoinStdIso_one_zero_inv, Category.assoc, hJ i hv,
        simplicialOvercategoryVertexEquiv_overcategoryVertex, Iso.inv_hom_id_assoc]
    rw [← stdSimplex.yonedaEquiv_δ_comp, this, Equiv.apply_symm_apply]
  have h₀ := hσ 0 n (by rw [e.tgt_eq])
  have h₁ := hσ 1 m (by rw [e.src_eq])
  let he : SSet.Edge a b := SSet.Edge.mk (C.δ 2 (SSet.yonedaEquiv σ)) (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
        stdSimplex_δ_one_δ_two, Category.assoc, stdSimplex.yonedaEquiv_δ_comp,
        stdSimplex.yonedaEquiv_δ_comp]
      exact (congrArg (C.δ 1) h₁).trans m.src_eq) (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
        stdSimplex_δ_zero_δ_two, Category.assoc, stdSimplex.yonedaEquiv_δ_comp,
        stdSimplex.yonedaEquiv_δ_comp]
      exact (congrArg (C.δ 1) h₀).trans n.src_eq)
  exact ⟨homMk he, SSet.HomotopyCategory.homMk_comp_homMk
    (SSet.Edge.CompStruct.mk (SSet.yonedaEquiv σ) rfl h₀ h₁)⟩

private theorem stdSimplex_map_inr'_one_zero :
    stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) =
      (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) := by
  rw [CosimplicialObject.δ, CosimplicialObject.δ, ← Functor.map_comp]
  congr 1
  ext j : 3
  fin_cases j
  rfl

/-- **Factorizations are maps in `C_{/x}`.** Conversely to
`exists_comp_eq_of_edge_overcategoryVertex`, a factorization `h ≫ n = m` in the homotopy category
of a quasicategory is realized by a 2-simplex of `C` with faces `h`, `n` and `m`, which is an edge
from `m` to `n` in `C_{/x}`. This lemma comes from the semantic review of hub #3138. -/
theorem nonempty_edge_overcategoryVertex_of_comp_eq {C : SSet.{u}} [C.Quasicategory]
    {x a b : C _⦋0⦌} {m : SSet.Edge a x} {n : SSet.Edge b x}
    (h : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) (hh : h ≫ homMk n = homMk m) :
    Nonempty (SSet.Edge (overcategoryVertex m) (overcategoryVertex n)) := by
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom h
  obtain ⟨cs⟩ := compStruct_of_homMk_comp_eq hh
  let σ : (Δ[2] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm cs.simplex
  have hσ0 : stdSimplex.δ 0 ≫ σ = SSet.yonedaEquiv.symm n.edge := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, cs.d₀]
    rfl
  have hσ1 : stdSimplex.δ 1 ≫ σ = SSet.yonedaEquiv.symm m.edge := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, cs.d₁]
    rfl
  let J : simplicialJoin (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ C :=
    (simplicialJoinStdIso 1 0).hom ≫ σ
  have hJ : simplicialJoinInr (Δ[1] : SSet.{u}) Δ[0] ≫ J = SSet.const x := by
    dsimp only [J]
    rw [← Category.assoc, simplicialJoinStdIso_inr, stdSimplex_map_inr'_one_zero, Category.assoc,
      hσ0]
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const, n.tgt_eq]
  let θ := (simplicialOvercategoryHomEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) Δ[1]).symm
    ⟨J, hJ⟩
  have hend (i : Fin 2) {c : C _⦋0⦌} (k : SSet.Edge c x)
      (hk : stdSimplex.δ i.castSucc ≫ σ = SSet.yonedaEquiv.symm k.edge) :
      (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).δ i (SSet.yonedaEquiv θ) =
        overcategoryVertex k := by
    apply (simplicialOvercategoryVertexEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).injective
    apply Subtype.ext
    rw [simplicialOvercategoryVertexEquiv_overcategoryVertex,
      simplicialOvercategoryVertexEquiv_apply_val, ← stdSimplex.yonedaEquiv_δ_comp,
      Equiv.symm_apply_apply, simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
    dsimp only [J]
    have key : simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialJoinStdIso 1 0).hom =
          (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ i.castSucc := by
      rw [← Iso.inv_comp_eq, ← Category.assoc, ← δ_comp_simplicialJoinStdIso_one_zero_inv i,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← hk, ← Category.assoc, key, Category.assoc]
  exact ⟨SSet.Edge.mk (SSet.yonedaEquiv θ) (hend 1 m hσ1) (hend 0 n hσ0)⟩

/-- `m ≤ m'` exactly when there is a map from `m` to `m'` in `C_{/x}`. -/
theorem InfinityMonoOver.le_iff_nonempty_edge {C : SSet.{u}} [C.Quasicategory] {x : C _⦋0⦌}
    {m m' : InfinityMonoOver x} :
    m ≤ m' ↔ Nonempty (SSet.Edge (overcategoryVertex m.hom) (overcategoryVertex m'.hom)) :=
  ⟨fun ⟨h, hh⟩ ↦ nonempty_edge_overcategoryVertex_of_comp_eq h hh,
    fun ⟨e⟩ ↦ exists_comp_eq_of_edge_overcategoryVertex e⟩

/-! ### Moving a colimit cone along an equivalence -/

private theorem isColimitDiagram_iff_isHInitial_of_eq {K C : SSet.{u}} [C.Quasicategory]
    {d : K ⟶ C} {f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C}
    (hf : simplicialJoinInl K Δ[0] ≫ f = d) :
    IsColimitDiagram f ↔
      SimplicialMap.IsHInitial ((simplicialUndercategoryVertexEquiv d).symm ⟨f, hf⟩) := by
  subst hf
  exact isColimitDiagram_iff_isHInitial f

/-- Let `Φ : (K ⋆ Δ⁰) ⋆ Δ⁰ ⟶ C` have a colimit diagram as inner cone. If the edge `V → X` between
the two cone points is an equivalence, then the outer cone is a colimit diagram too. The edge of
the undercategory of the diagram on `K` between the two cones is built as in
`CechTruncation.isEquivalenceEdge_apexEdge_of_isColimitDiagram` (the converse); it lies over the
equivalence `V → X`, so it is an equivalence because the projection is a left fibration. -/
private theorem isColimitDiagram_outer_of_isEquivalenceEdge {K C : SSet.{u}} [C.Quasicategory]
    {Ψ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C}
    (h₀ : IsColimitDiagram (simplicialJoinInl (simplicialJoin K Δ[0]) Δ[0] ≫ Ψ))
    (he : IsEquivalenceEdge (CechTruncation.apexEdge Ψ)) :
    IsColimitDiagram
      (simplicialJoinBifunctor.map (simplicialJoinInl K Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Ψ) := by
  let a : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ≅
      simplicialJoin K (simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})) :=
    LeanFormalizations.Quasicategories.simplicialJoinAssociator K (Δ[0] : SSet.{u}) Δ[0]
  have a₁ : simplicialJoinInl (simplicialJoin K Δ[0]) Δ[0] ≫ a.hom =
      simplicialJoinBifunctor.map (𝟙 K ×ₘ simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0]) :=
    LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator K Δ[0] Δ[0]
  have a₂ : simplicialJoinBifunctor.map (simplicialJoinInl K Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      a.hom = simplicialJoinBifunctor.map (𝟙 K ×ₘ simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]) :=
    LeanFormalizations.Quasicategories.simplicialJoinMapInl_comp_associator K Δ[0] Δ[0]
  have a₃ : simplicialJoinBifunctor.map (simplicialJoinInr K Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      a.hom = simplicialJoinInr K (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) :=
    LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator K Δ[0] Δ[0]
  let ψ₀ := simplicialJoinInl (simplicialJoin K Δ[0]) Δ[0] ≫ Ψ
  let ψ₁ := simplicialJoinBifunctor.map (simplicialJoinInl K Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Ψ
  let d := simplicialJoinInl K Δ[0] ≫ ψ₀
  have hd₁ : simplicialJoinInl K Δ[0] ≫ ψ₁ = d := by
    dsimp only [ψ₁, d, ψ₀]
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
  let Θ : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ C :=
    simplicialJoinBifunctor.map (𝟙 K ×ₘ (simplicialJoinStdIso 0 0).inv) ≫ a.inv ≫ Ψ
  have hinl : simplicialJoinInl K (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ≫ a.inv =
      simplicialJoinInl K Δ[0] ≫ simplicialJoinInl (simplicialJoin K Δ[0]) Δ[0] := by
    rw [Iso.comp_inv_eq, Category.assoc, a₁, simplicialJoinInl_naturality, Category.id_comp]
  have hΘl : simplicialJoinInl K Δ[1] ≫ Θ = d := by
    dsimp only [Θ, d, ψ₀]
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, ← Category.assoc, hinl,
      Category.assoc]
  have hΘ₀ : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ Θ = ψ₀ := by
    dsimp only [Θ, ψ₀]
    rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp,
      CechTruncation.δ_one_comp_simplicialJoinStdIso_inv, ← a₁, Category.assoc,
      Iso.hom_inv_id_assoc]
  have hΘ₁ : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ Θ = ψ₁ := by
    dsimp only [Θ, ψ₁]
    rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp,
      CechTruncation.δ_zero_comp_simplicialJoinStdIso_inv, ← a₂, Category.assoc,
      Iso.hom_inv_id_assoc]
  have hΘr : simplicialJoinInr K Δ[1] ≫ Θ = CechTruncation.apexEdge Ψ := by
    dsimp only [Θ, CechTruncation.apexEdge]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, ← a₃, Category.assoc,
      Iso.hom_inv_id_assoc]
  have : (simplicialUndercategory d).Quasicategory := quasicategory_simplicialUndercategory d
  let θ := (simplicialUndercategoryHomEquiv d Δ[1]).symm ⟨Θ, hΘl⟩
  let c₀ := (simplicialUndercategoryVertexEquiv d).symm ⟨ψ₀, rfl⟩
  let c₁ := (simplicialUndercategoryVertexEquiv d).symm ⟨ψ₁, hd₁⟩
  have hend (i : Fin 2) (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
      (hf : simplicialJoinInl K Δ[0] ≫ f = d)
      (hi : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ i) ≫ Θ = f) :
      (simplicialUndercategory d).δ i (SSet.yonedaEquiv θ) =
        (simplicialUndercategoryVertexEquiv d).symm ⟨f, hf⟩ := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, simplicialUndercategoryVertexEquiv_symm_apply]
    congr 1
    apply (simplicialUndercategoryHomEquiv d Δ[0]).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
    exact hi
  let E : (simplicialUndercategory d).Edge c₀ c₁ :=
    SSet.Edge.mk (SSet.yonedaEquiv θ) (hend 1 ψ₀ rfl hΘ₀) (hend 0 ψ₁ hd₁ hΘ₁)
  let ρ := simplicialUndercategoryProjection d
  have hρ : IsIso (homMk (E.map ρ)) := by
    refine isIso_homMk_of_edge_eq _ _ ?_ he
    change SSet.yonedaEquiv (CechTruncation.apexEdge Ψ) = ρ.app _ (SSet.yonedaEquiv θ)
    rw [← SSet.yonedaEquiv_comp, simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply,
      hΘr]
  have hE : IsIso (homMk E) :=
    isIso_homMk_of_isLeftFibration ρ (isLeftFibration_simplicialUndercategoryProjection d) E hρ
  rw [isColimitDiagram_iff_isHInitial_of_eq hd₁]
  exact (SimplicialMap.isHInitial_iff_of_homotopyCategoryIso (asIso (homMk E))).1
    ((isColimitDiagram_iff_isHInitial ψ₀).1 h₀)

/-! ### HTT Proposition 6.2.3.10 -/

/-- The edge `[0] → ∞` of the cone `N(Δ)ᵒᵖ ⋆ Δ⁰`. -/
private abbrev coneEdge : (Δ[1] : SSet.{u}) ⟶ simplicialJoin (simplexCategoryNerve.{u}).op Δ[0] :=
  (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map
    ((SSet.const (CechTruncation.degreeVertex.{u} 0) : (Δ[0] : SSet.{u}) ⟶ _) ×ₘ
      𝟙 (Δ[0] : SSet.{u}))

private theorem δ_zero_coneEdge :
    stdSimplex.δ 0 ≫ coneEdge.{u} = simplicialJoinInr (simplexCategoryNerve.{u}).op Δ[0] := by
  rw [← Category.assoc, CechTruncation.δ_zero_comp_simplicialJoinStdIso_inv,
    simplicialJoinInr_naturality, Category.id_comp]

private theorem δ_one_coneEdge :
    stdSimplex.δ 1 ≫ coneEdge.{u} = SSet.const (CechTruncation.degreeVertex.{u} 0) ≫
      simplicialJoinInl (simplexCategoryNerve.{u}).op Δ[0] := by
  rw [← Category.assoc, CechTruncation.δ_one_comp_simplicialJoinStdIso_inv,
    simplicialJoinInl_naturality]

private theorem coneEdge_comp_cone {C : SSet.{u}} {W : AugmentedSimplicialObjectIn C}
    {c d : C _⦋0⦌} {f : SSet.Edge c d} (hW : IsCechNerveOf W f) :
    coneEdge ≫ augmentedSimplicialObjectConeEquiv C W = SSet.yonedaEquiv.symm f.edge := by
  rw [augmentedSimplicialObjectConeEquiv_apply, ← Category.assoc,
    Category.assoc (simplicialJoinStdIso 0 0).inv,
    CechTruncation.joinEdge_degreeVertex_zero_augmentation, augmentationEdgeMap_comp, hW.2]

/-- **HTT Proposition 6.2.3.10, `⇐`.** Let `C` have universal `N(Δ)ᵒᵖ`-indexed colimits (hence
pullbacks) and all `N(Δ)ᵒᵖ`-indexed colimits, and let `f : c → d` be a morphism. If
`f^* : Sub(d) → Sub(c)` is injective, then `f` is an effective epimorphism.

The morphism `f` has a Čech nerve, built from pullbacks (`exists_isCechNerveOf_of_hasPullbacks`).
Let `V` be a colimit of the Čech groupoid of `f`. The induced map `p₀ : V → d` is a monomorphism
through which `f` factors (HTT Proposition 6.2.3.4), so `f^* [V] = ⊤ = f^* [d]`. Injectivity gives
`[V] = [d]`, so `p₀` has a section and is an equivalence; hence the Čech nerve is a colimit
diagram. -/
theorem isEffectiveEpimorphism_of_injective_pullback {C : SSet.{u}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {c d : C _⦋0⦌} {f : SSet.Edge c d}
    (h : Function.Injective (InfinitySubobject.pullback hU.1 f)) : IsEffectiveEpimorphism f := by
  obtain ⟨W, hW⟩ := exists_isCechNerveOf_of_hasPullbacks hU.1 f
  let N := augmentedSimplicialObjectConeEquiv C W
  let L := simplicialJoinInl (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ≫ N
  obtain ⟨v, hv⟩ := hColim L
  let ψ := (simplicialUndercategoryVertexEquiv L v).val
  have hψ : IsColimitDiagram ψ := (isInfinityColimit_iff_isColimitDiagram L v).1 hv
  obtain ⟨Φ, hΦin, hΦout⟩ := CechTruncation.exists_of_isColimitDiagram hψ N
    (simplicialUndercategoryVertexEquiv L v).property.symm
  have hΦ : IsColimitDiagram (simplicialJoinInl _ Δ[0] ≫ Φ) := hΦin ▸ hψ
  obtain ⟨htr, hiff⟩ := CechTruncation.isTruncation_of_isCechNerveOf hU hColim hW hΦ hΦout
  obtain ⟨hd, hbase⟩ :=
    CechTruncation.base_degreeVertex_zero_eq_overcategoryVertex_of_isCechNerveOf hW hΦout
  subst hd
  let p₀ := CechTruncation.apexEdgeToTarget Φ
  have hp₀ : IsMonomorphism p₀ :=
    (isMonomorphism_congr (e := SSet.Edge.mk' (SSet.yonedaEquiv (CechTruncation.apexEdge Φ)))
      (e' := p₀) rfl).1 ((CechTruncation.isTruncatedObject_apex_iff Φ).1 htr)
  let M : InfinityMonoOver (CechTruncation.target Φ) := ⟨_, p₀, hp₀⟩
  obtain ⟨e⟩ := (hiff htr).1 ⟨SSet.Edge.id _⟩
  rw [hbase, CechTruncation.apex_eq_overcategoryVertex] at e
  obtain ⟨k, hk⟩ := exists_comp_eq_of_edge_overcategoryVertex e
  have htop : InfinitySubobject.pullback hU.1 f (InfinitySubobject.mk M) =
      InfinitySubobject.pullback hU.1 f ⊤ := by
    rw [InfinitySubobject.pullback_top, InfinitySubobject.pullback_mk]
    exact le_antisymm le_top (InfinitySubobject.mk_le_mk.2
      (InfinityMonoOver.id_le_pullback hU.1 f ⟨k, hk⟩))
  have hM := InfinitySubobject.mk_eq_mk.1 ((h htop).trans InfinitySubobject.top_eq)
  have hiso := InfinityMonoOver.isIso_of_id_le hU.1 M hM.2
  have he : IsEquivalenceEdge (CechTruncation.apexEdge Φ) :=
    isIso_homMk_of_edge_eq _ _ (by rw [SSet.Edge.mk'_edge]; rfl) hiso
  refine ⟨W, hW, ?_⟩
  have := isColimitDiagram_outer_of_isEquivalenceEdge hΦ he
  rwa [hΦout] at this

/-- **HTT Proposition 6.2.3.10, `⇒`, in order form.** Let `C` have pullbacks, universal
`N(Δ)ᵒᵖ`-indexed colimits and all `N(Δ)ᵒᵖ`-indexed colimits, and let `f : c → d` be an effective
epimorphism. If `f^* m ≤ f^* m'` for monomorphisms `m, m'` into `d`, then `m ≤ m'`.

Let `w : W → a` be the base change of `m'` along `m`; it suffices that `w` is an equivalence.
Pull the Čech nerve of `f`, a colimit diagram, back along `m`, and then along `w`. By
universality of colimits the first pullback is again a colimit diagram, and the second is a
Cartesian transformation over it whose component at `[0]` is the base change of `w` to
`c ×_d a`. That component is a monomorphism with a section because `f^* m ≤ f^* m'`, hence an
equivalence. Equivalences descend along universal `N(Δ)ᵒᵖ`-colimits
(`isEquivalenceEdge_apex_of_isCartesianTransformation_degreeVertex_zero`), so `w` is one. -/
theorem InfinityMonoOver.le_of_pullback_le {C : SSet.{u}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {c d : C _⦋0⦌} {f : SSet.Edge c d} (hf : IsEffectiveEpimorphism f)
    {m m' : InfinityMonoOver d}
    (hle : InfinityMonoOver.pullback hU.1 f m ≤ InfinityMonoOver.pullback hU.1 f m') :
    m ≤ m' := by
  have hp := hU.1
  obtain ⟨W, hW, hres⟩ := hf
  let N := augmentedSimplicialObjectConeEquiv C W
  have hN : IsColimitDiagram N := hres
  have hNe := coneEdge_comp_cone hW
  have hNr : simplicialJoinInr _ Δ[0] ≫ N = SSet.const d := by
    rw [← δ_zero_coneEdge, Category.assoc, hNe, SSet.Edge.δ_zero_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero]
  -- Pull `N` back along `m`.
  let vm := (arrowVertexEquiv C).symm (SSet.yonedaEquiv.symm m.hom.edge)
  have hvm (i : Fin 2) : SSet.const vm ≫ arrowEndpoint C i =
      edgeEndpointPoint (SSet.yonedaEquiv.symm m.hom.edge) i := by
    rw [arrowEndpoint_of_point, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
  obtain ⟨β₁, hβ₁, hβ₁t, hβ₁a, hβ₁s⟩ := exists_isCartesianTransformation_isColimitDiagram hU hColim
    hN (SSet.const vm) (by
      rw [hvm, edgeEndpointPoint_one, SSet.Edge.δ_zero_yonedaEquiv_symm, hNr,
        SSet.yonedaEquiv_symm_zero])
  have hF₁ : IsMonoPullbackSquare (coneEdge ≫ β₁) f m.hom := by
    refine ⟨(isCartesianTransformation_iff_cartesianEdges β₁).1 hβ₁ _, ?_, ?_⟩
    · rw [Category.assoc, hβ₁t, hNe]
    · rw [← Category.assoc, δ_zero_coneEdge, hβ₁a, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
  -- The base change `w` of `m'` along `m`.
  obtain ⟨Fw, hFw⟩ := exists_isMonoPullbackSquare hp m.hom m'.hom
  let vw := pullbackVertex Fw
  -- Pull the source of `β₁` back along `w`.
  obtain ⟨β₂, hβ₂, hβ₂t, hβ₂a⟩ := exists_isCartesianTransformation_of_apex hp
    (β₁ ≫ arrowEndpoint C 0) (SSet.const vw) (by
      rw [← Category.assoc, hβ₁a, hvm, edgeEndpointPoint_zero, SSet.Edge.δ_one_yonedaEquiv_symm,
        SSet.yonedaEquiv_symm_zero, SSet.const_comp, pullbackVertex_target hFw])
  let k₁ : SSet.Edge ((arrowEndpoint C 0).app _ (pullbackVertex (coneEdge ≫ β₁))) m.source :=
    pullbackSourceEdge hF₁
  have hF₂ : IsMonoPullbackSquare (coneEdge ≫ β₂) k₁ (pullbackEdge hFw) := by
    refine ⟨(isCartesianTransformation_iff_cartesianEdges β₂).1 hβ₂ _, ?_, ?_⟩
    · rw [Category.assoc, hβ₂t, pullbackSourceEdge_edge, Equiv.symm_apply_apply]
      simp only [Category.assoc]
    · rw [← Category.assoc, δ_zero_coneEdge, hβ₂a, SSet.yonedaEquiv_const, pullbackEdge_edge,
        Equiv.symm_apply_apply, stdSimplex.yonedaEquiv_δ_comp]
  -- The component of `β₂` at `[0]` has a section.
  have hm₀ : (⟨_, pullbackEdge hF₁, isMonomorphism_pullbackEdge hF₁ m.isMonomorphism⟩ :
      InfinityMonoOver c) ≤ InfinityMonoOver.pullback hp f m :=
    (le_pullback_iff hp f m _).2 ⟨_, pullback_square hF₁⟩
  obtain ⟨ψ', hψ'⟩ := (le_pullback_iff hp f m' _).1 (hm₀.trans hle)
  obtain ⟨ψ₂, hψ₂⟩ := exists_lift_of_isPullbackSquare hFw (homMk k₁) ψ'
    (by rw [hψ', pullback_square hF₁])
  obtain ⟨χ, hχ⟩ := exists_lift_of_isPullbackSquare hF₂ (𝟙 _) ψ₂ (by rw [hψ₂, Category.id_comp])
  have hw₀ : IsIso (homMk (pullbackEdge hF₂)) :=
    InfinityMonoOver.isIso_of_id_le hp
      ⟨_, pullbackEdge hF₂, isMonomorphism_pullbackEdge hF₂
        (isMonomorphism_pullbackEdge hFw m'.isMonomorphism)⟩
      ⟨χ, by simpa [InfinityMonoOver.id] using hχ⟩
  -- Descent along the colimit diagram `β₁ ≫ arrowEndpoint C 0`.
  have hdesc := isEquivalenceEdge_apex_of_isCartesianTransformation_degreeVertex_zero hU hColim
    hβ₂ (by rw [hβ₂t]; exact hβ₁s) (by
      refine isIso_homMk_of_edge_eq _ _ ?_ hw₀
      rw [SSet.Edge.mk'_edge, pullbackEdge_edge, ← Category.assoc, δ_one_coneEdge, Category.assoc,
        SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const])
  rw [hβ₂a, SSet.yonedaEquiv_const] at hdesc
  have hw : IsIso (homMk (pullbackEdge hFw)) := isIso_homMk_of_edge_eq _ _
    (by rw [SSet.Edge.mk'_edge, pullbackEdge_edge, stdSimplex.yonedaEquiv_δ_comp]) hdesc
  exact ⟨inv (homMk (pullbackEdge hFw)) ≫ homMk (pullbackSourceEdge hFw),
    by rw [Category.assoc, pullback_square hFw, IsIso.inv_hom_id_assoc]⟩

/-- **HTT Proposition 6.2.3.10, `⇒`.** In the setting of `InfinityMonoOver.le_of_pullback_le`,
`f^* : Sub(d) → Sub(c)` is injective; in fact it reflects the order. -/
theorem InfinitySubobject.pullback_le_pullback_iff {C : SSet.{u}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {c d : C _⦋0⦌} {f : SSet.Edge c d} (hf : IsEffectiveEpimorphism f)
    {S S' : InfinitySubobject d} :
    InfinitySubobject.pullback hU.1 f S ≤ InfinitySubobject.pullback hU.1 f S' ↔ S ≤ S' := by
  refine ⟨fun h ↦ ?_, fun h ↦ (InfinitySubobject.pullback hU.1 f).monotone h⟩
  obtain ⟨m, rfl⟩ := mk_surjective S
  obtain ⟨m', rfl⟩ := mk_surjective S'
  rw [pullback_mk, pullback_mk, mk_le_mk] at h
  exact mk_le_mk.2 (InfinityMonoOver.le_of_pullback_le hU hColim hf h)

theorem InfinitySubobject.injective_pullback {C : SSet.{u}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {c d : C _⦋0⦌} {f : SSet.Edge c d} (hf : IsEffectiveEpimorphism f) :
    Function.Injective (InfinitySubobject.pullback hU.1 f) := fun _ _ h ↦
  le_antisymm ((pullback_le_pullback_iff hU hColim hf).1 h.le)
    ((pullback_le_pullback_iff hU hColim hf).1 h.ge)

/-- **HTT Proposition 6.2.3.10.** Let `C` have universal `N(Δ)ᵒᵖ`-indexed colimits (hence
pullbacks) and all `N(Δ)ᵒᵖ`-indexed colimits. A morphism `f : c → d` is an effective epimorphism
exactly when `f^* : Sub(d) → Sub(c)` is injective. -/
theorem isEffectiveEpimorphism_iff_injective_pullback {C : SSet.{u}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {c d : C _⦋0⦌} {f : SSet.Edge c d} :
    IsEffectiveEpimorphism f ↔ Function.Injective (InfinitySubobject.pullback hU.1 f) :=
  ⟨InfinitySubobject.injective_pullback hU hColim,
    isEffectiveEpimorphism_of_injective_pullback hU hColim⟩

/-! ### HTT Corollary 6.2.3.12 -/

/-- **HTT Corollary 6.2.3.12 (1).** In the setting of HTT Proposition 6.2.3.10, let `h ≃ g ∘ f`.
Effective epimorphisms are closed under composition: `h` is one whenever `f` and `g` are. -/
theorem isEffectiveEpimorphism_comp {C : SSet.{u}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {x y z : C _⦋0⦌} {f : SSet.Edge x y} {g : SSet.Edge y z} {h : SSet.Edge x z}
    (hfgh : homMk f ≫ homMk g = homMk h) (hf : IsEffectiveEpimorphism f)
    (hg : IsEffectiveEpimorphism g) : IsEffectiveEpimorphism h := by
  refine isEffectiveEpimorphism_of_injective_pullback hU hColim ?_
  rw [InfinitySubobject.pullback_comp hU.1 hfgh]
  exact (InfinitySubobject.injective_pullback hU hColim hf).comp
    (InfinitySubobject.injective_pullback hU hColim hg)

/-- **HTT Corollary 6.2.3.12 (2).** In the setting of HTT Proposition 6.2.3.10, let `h ≃ g ∘ f`.
The second factor `g` of an effective epimorphism `h` is an effective epimorphism. -/
theorem isEffectiveEpimorphism_of_comp {C : SSet.{u}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {x y z : C _⦋0⦌} {f : SSet.Edge x y} {g : SSet.Edge y z} {h : SSet.Edge x z}
    (hfgh : homMk f ≫ homMk g = homMk h) (hh : IsEffectiveEpimorphism h) :
    IsEffectiveEpimorphism g := by
  refine isEffectiveEpimorphism_of_injective_pullback hU hColim ?_
  have := InfinitySubobject.injective_pullback hU hColim hh
  rw [InfinitySubobject.pullback_comp hU.1 hfgh] at this
  exact Function.Injective.of_comp this

end

end HigherToposTheory
