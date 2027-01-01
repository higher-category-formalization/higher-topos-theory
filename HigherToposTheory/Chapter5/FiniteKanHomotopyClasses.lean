module

public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.CardinalSmallness
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.CategoryTheory.Limits.Types.CardinalFiltered

import LeanFormalizations.Quasicategories.FilteredColimitFiniteCotensor
import LeanFormalizations.Quasicategories.KanHomotopyCategory
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.SectionSpaceRestriction
import Mathlib.CategoryTheory.ObjectProperty.FunctorCategory.PreservesLimits

/-!
# Finite-domain homotopy classes in filtered colimits

This proves the first size claim in the proof of
[HTT Lemma 5.4.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=446)
(April 2017, printed p. 428) with the actual colimit maps on homotopy classes.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w q

namespace HigherToposTheory

noncomputable section

/-- The given simplicial colimit cocone induces a colimit on connected components. -/
def isColimit_simplicialComponents {J : Type v} [Category.{w} J]
    [HasColimitsOfShape J (Type u)] {F : J ⥤ SSet.{u}} {c : Cocone F}
    (hc : IsColimit c) : IsColimit (π₀Functor.mapCocone c) := by
  let P : ObjectProperty (SSet.{u} ⥤ Type u) :=
    ObjectProperty.preservesColimit F
  letI : PreservesColimit F π₀Functor :=
    P.prop_of_isColimit SSet.isColimitCoforkπ₀Functor (by
      rintro (_ | _)
      · change PreservesColimit F (SSet.evaluation.obj (op ⦋1⦌))
        infer_instance
      · change PreservesColimit F (SSet.evaluation.obj (op ⦋0⦌))
        infer_instance)
  exact isColimitOfPreserves π₀Functor hc

/-- The functor of homotopy classes of maps with domain `K`, represented by
components of its actual simplicial function space. -/
abbrev simplicialMapClasses (K : SSet.{u}) : SSet.{u} ⥤ Type u :=
  ihom K ⋙ π₀Functor

/-- The class of an actual simplicial map. -/
@[expose] noncomputable def simplicialMapClass {K X : SSet.{u}} (f : K ⟶ X) :
    (simplicialMapClasses K).obj X :=
  π₀.mk (functionSpaceVertexEquiv K X f)

@[simp]
theorem simplicialMapClasses_map_class {K X Y : SSet.{u}} (f : K ⟶ X) (g : X ⟶ Y) :
    (simplicialMapClasses K).map g (simplicialMapClass f) = simplicialMapClass (f ≫ g) :=
  congrArg π₀.mk (functionSpaceVertexEquiv_post f g)

theorem simplicialMapClass_surjective (K X : SSet.{u}) :
    Function.Surjective (simplicialMapClass (K := K) (X := X)) :=
  π₀.mk_surjective.comp (functionSpaceVertexEquiv K X).surjective

private theorem homotopyEdgeEndpoint {K X : SSet.{u}} (H : K ⊗ Δ[1] ⟶ X) (i : Fin 2)
    (f : K ⟶ X)
    (hf : CartesianMonoidalCategory.lift (𝟙 K)
      (SSet.const (stdSimplex.obj₀Equiv.symm i.rev)) ≫ H = f) :
    ((ihom K).obj X).δ i (SSet.yonedaEquiv (curry H)) = functionSpaceVertexEquiv K X f := by
  let d : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ i
  have hd : K ◁ d = CartesianMonoidalCategory.fst K Δ[0] ≫
      CartesianMonoidalCategory.lift (𝟙 K)
        (SSet.const (stdSimplex.obj₀Equiv.symm i.rev)) := by
    fin_cases i
    · apply CartesianMonoidalCategory.hom_ext <;>
        simp [d, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    · apply CartesianMonoidalCategory.hom_ext <;>
        simp [d, stdSimplex.δ_one_eq_const, SSet.comp_const]
  have e : d ≫ curry H = functionSpaceDiagramPoint f := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, hd, Category.assoc, hf]
    have hpoint := uncurry_functionSpaceDiagramPoint f (Δ[0] : SSet.{u})
    rwa [show (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _
      from stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp] at hpoint
  change ((ihom K).obj X).map (SimplexCategory.δ i).op (SSet.yonedaEquiv (curry H)) = _
  rw [SSet.yonedaEquiv_naturality]
  change SSet.yonedaEquiv (d ≫ curry H) = _
  simpa only [d, functionSpaceDiagramPoint, Equiv.apply_symm_apply] using
    congrArg (SSet.yonedaEquiv (n := ⦋0⦌)) e

private theorem nonempty_edge_iff_homotopy {K X : SSet.{u}} (f g : K ⟶ X) :
    Nonempty (((ihom K).obj X).Edge (functionSpaceVertexEquiv K X f)
      (functionSpaceVertexEquiv K X g)) ↔ Nonempty (SSet.Homotopy f g) := by
  constructor
  · rintro ⟨e⟩
    let H := uncurry (SSet.yonedaEquiv.symm e.edge)
    have hc : SSet.yonedaEquiv (curry H) = e.edge := by simp [H]
    refine ⟨simplicialHomotopyOfCylinder H ?_ ?_⟩
    · apply (functionSpaceVertexEquiv K X).injective
      have h := homotopyEdgeEndpoint H 1 (SSet.ι₀ ≫ H) rfl
      rw [hc, e.src_eq] at h
      exact h.symm
    · apply (functionSpaceVertexEquiv K X).injective
      have h := homotopyEdgeEndpoint H 0 (SSet.ι₁ ≫ H) rfl
      rw [hc, e.tgt_eq] at h
      exact h.symm
  · rintro ⟨H⟩
    exact ⟨⟨SSet.yonedaEquiv (curry H.h),
      homotopyEdgeEndpoint H.h 1 f H.h₀, homotopyEdgeEndpoint H.h 0 g H.h₁⟩⟩

/-- The component of a map records exactly ordinary simplicial homotopy into
a Kan target. -/
theorem simplicialMapClass_eq_iff_homotopy {K X : SSet.{u}} [X.KanComplex] (f g : K ⟶ X) :
    simplicialMapClass f = simplicialMapClass g ↔ Nonempty (SSet.Homotopy f g) := by
  constructor
  · intro h
    have eqv := (π₀.mk_eq_mk_iff _ _).mp h
    let e := functionSpaceVertexEquiv K X
    have hEq (x y : ((ihom K).obj X) _⦋0⦌) :
        π₀Rel x y → Nonempty (SSet.Homotopy (e.symm x) (e.symm y)) := by
      intro hEdge
      apply (nonempty_edge_iff_homotopy _ _).mp
      simpa only [e, Equiv.apply_symm_apply, π₀Rel] using hEdge
    let r := equivalence_simplicialHomotopy K X
    have hc : ∀ {x y}, Relation.EqvGen (π₀Rel (X := (ihom K).obj X)) x y →
        Nonempty (SSet.Homotopy (e.symm x) (e.symm y)) := by
      intro x y hxy
      induction hxy with
      | rel x y hxy => exact hEq x y hxy
      | refl x => exact r.refl _
      | symm x y _ hxy => exact r.symm hxy
      | trans x y z _ _ hxy hyz => exact r.trans hxy hyz
    simpa only [e, Equiv.symm_apply_apply] using hc eqv
  · intro h
    obtain ⟨e⟩ := (nonempty_edge_iff_homotopy f g).mpr h
    exact π₀.sound e

/-- For a finite domain, homotopy classes preserve filtered colimits with the
actual postcomposition legs. -/
def isColimit_finiteSimplicialMapClasses (K : SSet.{u}) [K.Finite]
    {J : Type v} [Category.{w} J] [IsFiltered J] [UnivLE.{v, u}] [UnivLE.{w, u}]
    {F : J ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c) :
    IsColimit ((simplicialMapClasses K).mapCocone c) :=
  isColimit_simplicialComponents (isColimitOfPreserves (ihom K) hc)

@[reassoc]
theorem finiteSimplicialMapClasses_colimitIso_ι (K : SSet.{u}) [K.Finite]
    {J : Type v} [Category.{w} J] [IsFiltered J] [UnivLE.{v, u}] [UnivLE.{w, u}]
    {F : J ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c)
    [HasColimit (F ⋙ simplicialMapClasses K)] (j : J) :
    colimit.ι (F ⋙ simplicialMapClasses K) j ≫
        (IsColimit.coconePointUniqueUpToIso (colimit.isColimit (F ⋙ simplicialMapClasses K))
          (isColimit_finiteSimplicialMapClasses K (J := J) (F := F) (c := c) hc)).hom =
      (simplicialMapClasses K).map (c.ι.app j) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom _ _ _

/-- Any family of fewer than `τ) finite-domain classes is represented at
one stage of a `τ`-filtered diagram. -/
theorem finiteSimplicialMapClasses_jointly_surjective (K : SSet.{u}) [K.Finite]
    {J : Type v} [Category.{w} J] [UnivLE.{v, u}] [UnivLE.{w, u}]
    {τ : Cardinal.{q}} [Fact τ.IsRegular] [IsCardinalFiltered J τ]
    {F : J ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c)
    {I : Type*} (hI : HasCardinalLT I τ) (x : I → (simplicialMapClasses K).obj c.pt) :
    ∃ j : J, ∃ y : I → (simplicialMapClasses K).obj (F.obj j),
      ∀ i, (simplicialMapClasses K).map (c.ι.app j) (y i) = x i := by
  let : IsFiltered J := isFiltered_of_isCardinalFiltered J τ
  exact Types.FilteredColimit.jointly_surjective_of_isColimit_of_hasCardinalLT τ
    (isColimit_finiteSimplicialMapClasses K (J := J) (F := F) (c := c) hc) hI x

/-- Maps from a finite simplicial set into a κ-small simplicial set form a κ-small type. -/
theorem hasCardinalLT_finiteSimplicialHom {K X : SSet.{u}} [K.Finite]
    {κ : Cardinal.{q}} [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ)
    (hX : IsKappaSmall X κ) : HasCardinalLT (K ⟶ X) κ := by
  classical
  have hd (n : ℕ) : HasCardinalLT (X _⦋n⦌) κ := by
    have h : HasCardinalLT (Σ y : X.N, ⦋n⦌ ⟶ ⦋y.dim⦌) κ :=
      hasCardinalLT_sigma _ κ hX fun y ↦ hasCardinalLT_of_finite _ κ hκ.le
    refine h.of_surjective (fun ⟨y, f⟩ ↦ X.map f.op y.simplex) ?_
    intro y
    obtain ⟨m, f, _, z, hz⟩ := X.exists_nonDegenerate y
    exact ⟨⟨SSet.N.mk z.1 z.2, f⟩, hz.symm⟩
  let : Fintype K.N := Fintype.ofFinite K.N
  let V := Σ y : K.N, X _⦋y.dim⦌
  have hV : HasCardinalLT V κ := hasCardinalLT_sigma _ κ
    (hasCardinalLT_of_finite _ _ hκ.le) (fun y ↦ hd y.dim)
  have hFun : HasCardinalLT (K.N → V) κ := by
    rw [HasCardinalLT, Cardinal.mk_arrow, Cardinal.lift_id,
      Cardinal.lift_id, Cardinal.mk_fintype (K.N), Cardinal.lift_power, Cardinal.lift_natCast]
    have hω : Cardinal.aleph0.{max q u} < Cardinal.lift.{u} κ := by
      rw [← Cardinal.lift_aleph0.{u, q}, Cardinal.lift_lt]
      exact hκ
    exact Cardinal.power_nat_le_max.trans_lt (max_lt hV hω)
  let encode (f : K ⟶ X) (y : K.N) : V := ⟨y, f.app _ y.simplex⟩
  refine hFun.of_injective encode ?_
  intro f g h
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨m, a, _, y, hy⟩ := K.exists_nonDegenerate x
  rw [hy, NatTrans.naturality_apply f a.op y.1, NatTrans.naturality_apply g a.op y.1]
  have he := congrFun h (SSet.N.mk y.1 y.2)
  exact congrArg (X.map a.op) (eq_of_heq (Sigma.mk.inj he).2)

/-- Finite-domain homotopy classes are small when the Kan target has a small
Kan model. The model map is required to have a simplicial homotopy inverse. -/
theorem hasCardinalLT_finiteSimplicialMapClasses_of_model {K X M : SSet.{u}} [K.Finite]
    [X.KanComplex] {κ : Cardinal.{q}} [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ)
    (hM : IsKappaSmall M κ) (a : M ⟶ X) (ha : HasSimplicialHomotopyInverse a) :
    HasCardinalLT ((simplicialMapClasses K).obj X) κ := by
  obtain ⟨b, _, ⟨h⟩⟩ := ha
  refine (hasCardinalLT_finiteSimplicialHom (K := K) hκ hM).of_surjective
    (fun f : K ⟶ M ↦ simplicialMapClass (f ≫ a)) ?_
  intro x
  obtain ⟨f, rfl⟩ := simplicialMapClass_surjective K X x
  refine ⟨f ≫ b, (simplicialMapClass_eq_iff_homotopy _ _).2 ?_⟩
  simpa only [Category.assoc, Category.comp_id] using
    KanHomotopyCategory.homotopy_precomp f h

/-- A `τ`-filtered colimit of `κ`-small types remains `κ`-small for `κ < τ`.
Any counterexample supplies a `κ`-sized family with distinct images, which
must be represented at one stage. -/
theorem hasCardinalLT_isCardinalFiltered_colimit {J : Type v} [Category.{w} J]
    {κ τ : Cardinal.{q}} [Fact τ.IsRegular] [IsCardinalFiltered J τ]
    (hκτ : κ < τ) {F : J ⥤ Type u} {c : Cocone F} (hc : IsColimit c)
    (hstage : ∀ j, HasCardinalLT (F.obj j) κ) : HasCardinalLT c.pt κ := by
  by_contra h
  rw [HasCardinalLT, not_lt, ← Cardinal.mk_out κ, Cardinal.lift_mk_le'] at h
  obtain ⟨x⟩ := h
  have hI : HasCardinalLT κ.out τ := by
    rwa [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_out]
  obtain ⟨j, y, hy⟩ :=
    Types.FilteredColimit.jointly_surjective_of_isColimit_of_hasCardinalLT τ hc hI x
  have hyinj : Function.Injective y := by
    intro i i' e
    apply x.injective
    rw [← hy i, ← hy i', e]
  have hlt := (hstage j).of_injective y hyinj
  rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_out] at hlt
  exact (lt_irrefl κ) hlt

/-- The first cardinality claim in the proof of HTT 5.4.3.1. A
`κ`-sized collection of distinct classes would lift to one stage, contradicting
the bound given by that stage's small Kan model. -/
theorem hasCardinalLT_finiteSimplicialMapClasses_filteredColimit (K : SSet.{u}) [K.Finite]
    {J : Type v} [Category.{w} J] [UnivLE.{v, u}] [UnivLE.{w, u}]
    {κ τ : Cardinal.{q}} [Fact κ.IsRegular] [Fact τ.IsRegular] [IsCardinalFiltered J τ]
    (hκ : Cardinal.aleph0 < κ) (hκτ : κ < τ)
    {F : J ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c)
    (hKan : ∀ j, (F.obj j).KanComplex)
    (hModel : ∀ j, ∃ M : SSet.{u}, M.KanComplex ∧ IsKappaSmall M κ ∧
      ∃ a : M ⟶ F.obj j, HasSimplicialHomotopyInverse a) :
    HasCardinalLT ((simplicialMapClasses K).obj c.pt) κ := by
  let : IsFiltered J := isFiltered_of_isCardinalFiltered J τ
  refine hasCardinalLT_isCardinalFiltered_colimit hκτ
    (isColimit_finiteSimplicialMapClasses K (F := F) (c := c) hc) ?_
  intro j
  let : (F.obj j).KanComplex := hKan j
  obtain ⟨M, _, hM, a, ha⟩ := hModel j
  exact hasCardinalLT_finiteSimplicialMapClasses_of_model hκ hM a ha

end

end HigherToposTheory
