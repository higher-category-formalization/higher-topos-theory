module

public import HigherToposTheory.Chapter5.RightAdjointUniqueness
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.PairedUnits
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.PointPairs
import all HigherToposTheory.Chapter5.RightAdjointUniqueness

/-!
# Uniqueness of left adjoints

The dual of
[HTT Remark 5.2.2.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=358)
(April 9, 2017, printed p. 340), as it is used in
[HTT Remark 6.3.1.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=618)
(printed p. 600).

Fix ∞-categories `C` and `D` and a functor `g : D ⟶ C` with a left adjoint. `LeftAdjointSpace g hg`
is the fibre over `g` of the right endpoint projection of the simplicial set of paired adjunctions
of `HigherToposTheory.Chapter5.AdjointFunctorCategories`. A vertex consists of a functor
`f : C ⟶ D` and a universal unit `id ⟹ g ∘ f`.

* The functors at the vertices are exactly the left adjoints of `g`
  (`LeftAdjointSpace.exists_functor_eq_iff`).
* The space is a contractible Kan complex (`trivialKanFibrations_leftAdjointSpace`,
  `kanComplex_leftAdjointSpace`, `isWeaklyContractible_leftAdjointSpace`).
* Two left adjoints of `g` are homotopic
  (`IsQuasicategoryLeftAdjoint.areHomotopic_of_commonRightAdjoint`).

The companion for right adjoints is `HigherToposTheory.Chapter5.RightAdjointUniqueness`. As there,
the unit is part of the data: without it the space of left adjoints need not be contractible. This
last remark is not formalized.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.AdjointFunctorCategories

noncomputable section

variable {C D : SSet.{u}}

/-- The two functors at a vertex of the simplicial set of paired adjunctions are adjoint. -/
private theorem adjoint_endpoints [C.Quasicategory] [D.Quasicategory] (p : (Paired C D) _⦋0⦌) :
    IsQuasicategoryLeftAdjoint
      (functorSimplicialSetVertexEquiv C D ((leftEndpoint C D).app _ p).val)
      (functorSimplicialSetVertexEquiv D C
        (SSet.opObjEquiv ((rightEndpoint C D).app _ p)).val) := by
  have h := Families.adjoint_at p.property (𝟙 Pt)
  rwa [leftAt_id, rightAt_id] at h

/-- Every adjoint pair is the pair of functors at such a vertex. -/
private theorem exists_endpoints_eq [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}
    (h : IsQuasicategoryLeftAdjoint f g) :
    ∃ p : (Paired C D) _⦋0⦌,
      functorSimplicialSetVertexEquiv C D ((leftEndpoint C D).app _ p).val = f ∧
        functorSimplicialSetVertexEquiv D C
          (SSet.opObjEquiv ((rightEndpoint C D).app _ p)).val = g := by
  obtain ⟨p, hpl, hpr⟩ := lift_adjoint_pair h
  refine ⟨p, ?_, ?_⟩
  · calc
      _ = functorSimplicialSetVertexEquiv C D
          (SSet.yonedaEquiv (p.val.left ≫ (FunLeft C D).ι)) := rfl
      _ = f := by rw [hpl, vert_embed]
  · change functorSimplicialSetVertexEquiv D C
      (SSet.opObjEquiv (SSet.yonedaEquiv p.val.right)).val = g
    rw [hpr, rightPoint_vertex]
    calc
      _ = functorSimplicialSetVertexEquiv D C
          (SSet.yonedaEquiv (rightPointUnop h ≫ (FunRight D C).ι)) := rfl
      _ = g := by rw [rightPointUnop_inclusion, vert_embed]

/-- The point of the opposite of the quasicategory of right adjoints at a functor that has a left
adjoint. -/
def rightAdjointPoint {g : D ⟶ C} (hg : ∃ f, IsQuasicategoryLeftAdjoint f g) :
    (Δ[0] : SSet.{u}) ⟶ (FunRight D C : SSet).op :=
  SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm ⟨(functorSimplicialSetVertexEquiv D C).symm g,
    (mem_fullSubcategory_obj_zero _ _).2 (by
      obtain ⟨f, h⟩ := hg
      refine ⟨f, ?_⟩
      change IsQuasicategoryLeftAdjoint f
        (functorSimplicialSetVertexEquiv D C ((functorSimplicialSetVertexEquiv D C).symm g))
      rwa [Equiv.apply_symm_apply])⟩)

/-- The point `rightAdjointPoint hg` is the functor `g`. -/
theorem rightAdjointPoint_functor {g : D ⟶ C} (hg : ∃ f, IsQuasicategoryLeftAdjoint f g) :
    functorSimplicialSetVertexEquiv D C
      (SSet.opObjEquiv (SSet.yonedaEquiv (rightAdjointPoint hg))).val = g := by
  rw [rightAdjointPoint, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact Equiv.apply_symm_apply _ _

/-- The space of left adjoints of `g` with unit data (HTT Remarks 5.2.2.2 and 6.3.1.2). It is the
fibre over `g` of the right endpoint projection of the paired adjunctions. A vertex is a functor
`f : C ⟶ D` with a universal unit `id ⟹ g ∘ f`. -/
abbrev LeftAdjointSpace [C.Quasicategory] (g : D ⟶ C)
    (hg : ∃ f, IsQuasicategoryLeftAdjoint f g) : SSet.{u} :=
  pullback (rightEndpoint C D) (rightAdjointPoint hg)

/-- The projection of the space of left adjoints to the quasicategory of left adjoints: the left
endpoint of the paired adjunction. -/
abbrev LeftAdjointSpace.leftProjection [C.Quasicategory] (g : D ⟶ C)
    (hg : ∃ f, IsQuasicategoryLeftAdjoint f g) :
    LeftAdjointSpace g hg ⟶ (FunLeft C D : SSet) :=
  pullback.fst (rightEndpoint C D) (rightAdjointPoint hg) ≫ leftEndpoint C D

/-- The left adjoint at a vertex of the space of left adjoints. -/
def LeftAdjointSpace.functor [C.Quasicategory] {g : D ⟶ C}
    {hg : ∃ f, IsQuasicategoryLeftAdjoint f g} (v : (LeftAdjointSpace g hg) _⦋0⦌) : C ⟶ D :=
  functorSimplicialSetVertexEquiv C D ((LeftAdjointSpace.leftProjection g hg).app _ v).val

/-- Every vertex of the space of left adjoints carries a left adjoint of `g`. -/
theorem LeftAdjointSpace.isQuasicategoryLeftAdjoint_functor [C.Quasicategory]
    [D.Quasicategory] {g : D ⟶ C} {hg : ∃ f, IsQuasicategoryLeftAdjoint f g}
    (v : (LeftAdjointSpace g hg) _⦋0⦌) :
    IsQuasicategoryLeftAdjoint (LeftAdjointSpace.functor v) g := by
  have h := adjoint_endpoints
    ((pullback.fst (rightEndpoint C D) (rightAdjointPoint hg)).app _ v)
  have hv := congrArg (fun φ ↦ φ.app (op ⦋0⦌) v)
    (pullback.condition (f := rightEndpoint C D) (g := rightAdjointPoint hg))
  have hs : (pullback.snd (rightEndpoint C D) (rightAdjointPoint hg)).app (op ⦋0⦌) v =
      SSet.yonedaEquiv (𝟙 _) :=
    SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)
  change (rightEndpoint C D).app _
      ((pullback.fst (rightEndpoint C D) (rightAdjointPoint hg)).app _ v) =
    (rightAdjointPoint hg).app _
      ((pullback.snd (rightEndpoint C D) (rightAdjointPoint hg)).app _ v) at hv
  rw [hs, ← SSet.yonedaEquiv_comp, Category.id_comp] at hv
  rw [hv, rightAdjointPoint_functor] at h
  exact h

/-- The left adjoints of `g` are exactly the functors at the vertices of the space of left
adjoints. -/
theorem LeftAdjointSpace.exists_functor_eq_iff [C.Quasicategory] [D.Quasicategory]
    {g : D ⟶ C} (hg : ∃ f, IsQuasicategoryLeftAdjoint f g) (f : C ⟶ D) :
    (∃ v : (LeftAdjointSpace g hg) _⦋0⦌, LeftAdjointSpace.functor v = f) ↔
      IsQuasicategoryLeftAdjoint f g := by
  constructor
  · rintro ⟨v, rfl⟩
    exact LeftAdjointSpace.isQuasicategoryLeftAdjoint_functor v
  · intro h
    obtain ⟨p, hpl, hpr⟩ := exists_endpoints_eq h
    have hp : SSet.yonedaEquiv.symm p ≫ rightEndpoint C D = 𝟙 _ ≫ rightAdjointPoint hg := by
      rw [Category.id_comp]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      apply SSet.opObjEquiv.injective
      apply Subtype.ext
      apply (functorSimplicialSetVertexEquiv D C).injective
      rw [rightAdjointPoint_functor, hpr]
    refine ⟨SSet.yonedaEquiv (pullback.lift _ _ hp), ?_⟩
    have hfst : (pullback.fst (rightEndpoint C D) (rightAdjointPoint hg)).app _
        (SSet.yonedaEquiv (pullback.lift _ _ hp)) = p := by
      rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
    change functorSimplicialSetVertexEquiv C D ((leftEndpoint C D).app _
      ((pullback.fst (rightEndpoint C D) (rightAdjointPoint hg)).app _
        (SSet.yonedaEquiv (pullback.lift _ _ hp)))).val = f
    rw [hfst, hpl]

/-- The space of left adjoints of `g` with unit data is contractible: its map to the point is a
trivial Kan fibration. -/
theorem trivialKanFibrations_leftAdjointSpace [C.Quasicategory] [D.Quasicategory]
    {g : D ⟶ C} (hg : ∃ f, IsQuasicategoryLeftAdjoint f g) :
    trivialKanFibrations (stdSimplex.isTerminalObj₀.from (LeftAdjointSpace g hg)) := by
  have hp : trivialKanFibrations (rightEndpoint C D) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact TwistedAttachment.endpointFibrations.2
  rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _)
    (pullback.snd (rightEndpoint C D) (rightAdjointPoint hg))]
  exact trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hp

/-- The space of left adjoints with unit data is a Kan complex. -/
theorem kanComplex_leftAdjointSpace [C.Quasicategory] [D.Quasicategory]
    {g : D ⟶ C} (hg : ∃ f, IsQuasicategoryLeftAdjoint f g) :
    (LeftAdjointSpace g hg).KanComplex := by
  have := LeanFormalizations.Quasicategories.kanComplex_standardPoint.{u}
  have := fibration_of_trivialKanFibrations (trivialKanFibrations_leftAdjointSpace hg)
  exact HomotopicalAlgebra.isFibrant_of_fibration (stdSimplex.isTerminalObj₀.from _)

/-- The space of left adjoints with unit data is weakly contractible. -/
theorem isWeaklyContractible_leftAdjointSpace [C.Quasicategory] [D.Quasicategory]
    {g : D ⟶ C} (hg : ∃ f, IsQuasicategoryLeftAdjoint f g) :
    IsWeaklyContractible (LeftAdjointSpace g hg) := by
  have := kanComplex_leftAdjointSpace hg
  exact (trivialKanFibrations_terminal_iff_isWeaklyContractible_of_kanComplex _).1
    (trivialKanFibrations_leftAdjointSpace hg)

end

end HigherToposTheory.AdjointFunctorCategories

namespace HigherToposTheory

open AdjointFunctorCategories

variable {C D : SSet.{u}}

/-- Any two left adjoints of the same functor are homotopic, i.e. equivalent as objects of
`Fun(C, D)`. This is the dual of HTT Remark 5.2.2.2, used in HTT Remarks 6.3.1.2 and 6.3.1.3. -/
theorem IsQuasicategoryLeftAdjoint.areHomotopic_of_commonRightAdjoint [C.Quasicategory]
    [D.Quasicategory] {f f' : C ⟶ D} {g : D ⟶ C} (h : IsQuasicategoryLeftAdjoint f g)
    (h' : IsQuasicategoryLeftAdjoint f' g) : AreHomotopic f f' := by
  let hg : ∃ f, IsQuasicategoryLeftAdjoint f g := ⟨f, h⟩
  obtain ⟨v, hv⟩ := (LeftAdjointSpace.exists_functor_eq_iff hg f).2 h
  obtain ⟨v', hv'⟩ := (LeftAdjointSpace.exists_functor_eq_iff hg f').2 h'
  by_cases hne : v = v'
  · rw [← hv, ← hv', hne]
    exact AreHomotopic.refl _
  have := kanComplex_leftAdjointSpace hg
  refine (areHomotopic_iff_exists_contractibleKan_hom (isWeaklyContractible_leftAdjointSpace hg)
    hne f f').2 ⟨LeftAdjointSpace.leftProjection g hg ≫ (FunLeft C D).ι, ?_, ?_⟩
  · rw [Equiv.eq_symm_apply, ← hv]
    rfl
  · rw [Equiv.eq_symm_apply, ← hv']
    rfl

end HigherToposTheory
