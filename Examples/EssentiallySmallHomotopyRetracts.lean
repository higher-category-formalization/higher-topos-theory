module

import HigherToposTheory.Chapter2.MinimalInnerFibrations
import HigherToposTheory.Chapter5.EssentiallySmallHomotopyRetracts

/-!
# Witnesses for essential `κ`-smallness of homotopy retracts

Examples for `HigherToposTheory.Chapter5.EssentiallySmallHomotopyRetracts`.

* **Positive.** For a nonempty type `α` with `¬ HasCardinalLT α κ`, the codiscrete nerve
  `nerve (Codiscrete α)` is not `κ`-small. Choose a vertex `a`. The collapse
  `nerve (Codiscrete α) ⟶ Δ[0]` followed by the vertex `a` is homotopic to the identity, so the
  new theorem shows that `nerve (Codiscrete α)` is essentially `κ`-small, through `Δ[0]`.
* **Negative.** The collapse `Δ[1] ⟶ Δ[0]` followed by the vertex `0` is related to
  `𝟙 Δ[1]` by an ordinary simplicial homotopy `Δ[1] ⊗ Δ[1] ⟶ Δ[1]` (pointwise minimum).
  However `Δ[0]` is `2`-small while `Δ[1]`, a minimal quasicategory with two vertices, is not
  essentially `2`-small. So the new theorem shows that the composite is not homotopic to
  `𝟙 Δ[1]` by an invertible homotopy, and the hypothesis cannot be weakened to an ordinary
  homotopy.
* **Moving, non-groupoidal.** Let `MovingObj` be `Fin 2 × ℕ`, preordered by the first
  coordinate only. Projection to `Δ[1]` followed by the tag-zero section is not the identity of
  `nerve MovingObj`, but an invertible homotopy over `coherentIso` joins it to the identity. So
  `nerve MovingObj`, which has infinitely many vertices, is essentially `ℵ₀`-small through `Δ[1]`.
  The projection is not a monomorphism, and the directed edge `(0, 5) ⟶ (1, 9)` survives as the
  nondegenerate edge of `Δ[1]`.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open HigherToposTheory
open HigherToposTheory.EssentiallySmallInfinityCategories
open LeanFormalizations.Quasicategories (IsKappaSmall)
open scoped Simplicial

universe u v

namespace EssentiallySmallHomotopyRetractsExamples

/-! ### Positive witness: codiscrete nerves retract onto a point -/

/-- Any two maps into the codiscrete nerve on a nonempty type are homotopic: the copairing
`f ∐ g` extends over the coherent cylinder `K ⊗ coherentIso` because the terminal map of
`nerve (Codiscrete α)` lifts against every monomorphism. -/
theorem areHomotopic_of_nerve_codiscrete {K : SSet.{u}} {α : Type u} [Nonempty α]
    (f g : K ⟶ nerve (Codiscrete α)) : AreHomotopic f g := by
  rw [areHomotopic_iff_areLeftHomotopic, areLeftHomotopic_iff_coprod_desc]
  let I := coherentIsoCylinder K
  have : HasLiftingProperty (coprod.desc I.i₀ I.i₁) (terminal.from (nerve (Codiscrete α))) :=
    rlp_monomorphisms_terminal_nerve_codiscrete α _ I.mono_desc
  let sq : CommSq (coprod.desc f g) (coprod.desc I.i₀ I.i₁)
      (terminal.from (nerve (Codiscrete α))) (terminal.from I.obj) :=
    ⟨terminal.hom_ext _ _⟩
  exact ⟨I, sq.lift, sq.fac_left⟩

/-- The collapse of a codiscrete nerve onto the point. -/
noncomputable abbrev codiscreteCollapse (α : Type u) : nerve (Codiscrete α) ⟶ (Δ[0] : SSet.{u}) :=
  stdSimplex.isTerminalObj₀.from _

/-- The section of the collapse picking the vertex `a`. -/
abbrev codiscreteVertex {α : Type u} (a : α) : (Δ[0] : SSet.{u}) ⟶ nerve (Codiscrete α) :=
  SSet.const (ComposableArrows.mk₀ (Codiscrete.mk a))

/-- The codiscrete nerve on a type of cardinality at least `κ` is essentially `κ`-small,
through the homotopy retract onto `Δ[0]`, without being `κ`-small. -/
theorem isEssentiallyKappaSmall_nerve_codiscrete_of_retract {α : Type u} (a : α)
    {κ : Cardinal.{v}} (hκ : Cardinal.aleph0 ≤ κ) (hα : ¬ HasCardinalLT α κ) :
    IsEssentiallyKappaSmall (nerve (Codiscrete α)) κ ∧
      ¬ IsKappaSmall (nerve (Codiscrete α)) κ := by
  have : Nonempty α := ⟨a⟩
  exact ⟨isEssentiallyKappaSmall_of_homotopyRetract (codiscreteCollapse α) (codiscreteVertex a)
      (areHomotopic_of_nerve_codiscrete _ _) (isEssentiallyKappaSmall_of_finite hκ),
    not_isKappaSmall_nerve_codiscrete_of_not_hasCardinalLT hα⟩

/-- The same witness through the composite-equivalence form. The vertex is a categorical
equivalence by main's `isCategoricalEquivalence_const_nerve_codiscrete`, so the collapse is one
too, and so is their composite. -/
theorem isEssentiallyKappaSmall_nerve_codiscrete_of_compositeEquivalence {α : Type u} (a : α)
    {κ : Cardinal.{v}} (hκ : Cardinal.aleph0 ≤ κ) :
    IsEssentiallyKappaSmall (nerve (Codiscrete α)) κ := by
  have hv : SimplicialMap.IsCategoricalEquivalence (codiscreteVertex a) :=
    isCategoricalEquivalence_const_nerve_codiscrete a
  have hc : SimplicialMap.IsCategoricalEquivalence (codiscreteCollapse α) := by
    refine hv.of_precomp ?_
    rw [show codiscreteVertex a ≫ codiscreteCollapse α = 𝟙 _ from
      stdSimplex.isTerminalObj₀.hom_ext _ _]
    exact .id _
  exact isEssentiallyKappaSmall_of_retractCompositeEquivalence _ _ (hc.comp hv)
    (isEssentiallyKappaSmall_of_finite hκ)

/-- `nerve (Codiscrete ℕ)` is essentially `ℵ₀`-small but not `ℵ₀`-small. This recovers, through
the retract theorem, the `ℵ₀` case of main's `isEssentiallyKappaSmall_nerve_codiscrete` and
`exists_isEssentiallyKappaSmall_not_isKappaSmall`. -/
example : IsEssentiallyKappaSmall (nerve (Codiscrete ℕ)) Cardinal.aleph0.{0} ∧
    ¬ IsKappaSmall (nerve (Codiscrete ℕ)) Cardinal.aleph0.{0} :=
  isEssentiallyKappaSmall_nerve_codiscrete_of_retract 0 le_rfl (by
    rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_nat]
    exact lt_irrefl _)

/-! ### Positive witness: a non-groupoidal retract that moves

Let `Obj` be `Fin 2 × ℕ`, preordered by the first coordinate only, and let `C := nerve Obj`.
The projection `baseProj : C ⟶ Δ[1]` forgets the tag, and the section `baseIncl : Δ[1] ⟶ C`
picks the tag `0`. The composite `baseProj ≫ baseIncl` is not the identity, but it is joined to
`𝟙 C` by an invertible homotopy `C ⊗ coherentIso ⟶ C` that keeps the height and moves the tag
between `0` and its original value. So `C`, which has infinitely many vertices, is essentially
`ℵ₀`-small through the finite `Δ[1]`. The directed edge `(0, 5) ⟶ (1, 9)` is not invertible and
maps to the nondegenerate edge of `Δ[1]`, so neither `C` nor `Δ[1]` is groupoidal. -/

/-- `Fin 2 × ℕ`, preordered by the first coordinate only. -/
structure MovingObj where
  /-- The coordinate seen by the order. -/
  height : Fin 2
  /-- The coordinate the order ignores. -/
  tag : ℕ

instance : Preorder MovingObj where
  le a b := a.height ≤ b.height
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans

/-- The nerve of `MovingObj`. -/
abbrev movingC : SSet.{0} := nerve MovingObj

/-- The section of `MovingObj` over `Fin 2` with tag `0`. -/
def zeroTag (p : Fin 2) : MovingObj := ⟨p, 0⟩

/-- The projection `nerve MovingObj ⟶ Δ[1]` forgetting the tag. -/
def baseProj : movingC ⟶ Δ[1] where
  app _ := ↾fun a ↦ stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk ⟨fun j ↦ (a.obj j).height, fun _ _ h ↦ a.monotone h⟩)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply stdSimplex.ext
    intro j
    rfl

/-- The section `Δ[1] ⟶ nerve MovingObj` with tag `0`. -/
def baseIncl : (Δ[1] : SSet.{0}) ⟶ movingC where
  app _ := ↾fun a ↦ (show Monotone (fun j ↦ zeroTag ((stdSimplex.objEquiv a).toOrderHom j)) from
    fun _ _ h ↦ (stdSimplex.objEquiv a).toOrderHom.monotone h).functor
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply nerve.ext_of_isThin
    funext j
    rfl

/-- `baseIncl` is a strict section of `baseProj`. -/
theorem baseIncl_baseProj : baseIncl ≫ baseProj = 𝟙 _ := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro z
  apply stdSimplex.ext
  intro j
  rfl

/-- The tag at time `t` of the homotopy: `0` at `WalkingIso.zero`, the original tag at
`WalkingIso.one`. -/
def selectTag (x : MovingObj) (t : WalkingIso.{0}) : MovingObj :=
  ⟨x.height, if t.as.down then x.tag else 0⟩

/-- The invertible homotopy `nerve MovingObj ⊗ coherentIso ⟶ nerve MovingObj`. -/
def movingHomotopy : movingC ⊗ coherentIso.{0} ⟶ movingC where
  app _ := ↾fun z ↦ (show Monotone (fun j ↦ selectTag (z.1.obj j) (z.2.obj j)) from
    fun _ _ h ↦ z.1.monotone h).functor
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro z
    apply nerve.ext_of_isThin
    funext j
    rfl

theorem movingHomotopy_zero :
    lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ movingHomotopy = baseProj ≫ baseIncl := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro z
  apply nerve.ext_of_isThin
  funext j
  rfl

theorem movingHomotopy_one :
    lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ movingHomotopy = 𝟙 _ := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro z
  apply nerve.ext_of_isThin
  funext j
  rfl

/-- `baseProj ≫ baseIncl` is homotopic to `𝟙 (nerve MovingObj)` by an invertible homotopy. -/
theorem areHomotopic_baseProj_baseIncl : AreHomotopic (baseProj ≫ baseIncl) (𝟙 movingC) := by
  have : (coherentIso.{0}).KanComplex := coherentIso_kanComplex
  exact (areHomotopic_iff_exists_contractibleKanCylinder_hom coherentIso_isWeaklyContractible
    coherentIso_x₀_ne_x₁ _ _).2 ⟨movingHomotopy, movingHomotopy_zero, movingHomotopy_one⟩

/-- The vertex `(0, n)`. -/
def movingVertex (n : ℕ) : movingC _⦋0⦌ := ComposableArrows.mk₀ ⟨0, n⟩

theorem movingVertex_injective : Function.Injective movingVertex := fun _ _ h ↦
  congrArg (fun x : movingC _⦋0⦌ ↦ (x.obj 0).tag) h

/-- The retract moves: `baseProj ≫ baseIncl` is not the identity. -/
theorem baseProj_baseIncl_ne_id : baseProj ≫ baseIncl ≠ 𝟙 movingC := by
  intro h
  have := congrArg (fun f : movingC ⟶ movingC ↦ ((f.app (op ⦋0⦌) (movingVertex 1)).obj 0).tag) h
  change (0 : ℕ) = 1 at this
  omega

/-- `baseProj` is not a monomorphism, so `κ`-smallness cannot be pulled back along it directly. -/
theorem not_mono_baseProj : ¬ Mono baseProj := by
  intro h
  have hinj := (mono_iff_injective (baseProj.app (op ⦋0⦌))).1
    ((NatTrans.mono_iff_mono_app baseProj).1 h _)
  have := movingVertex_injective (hinj (a₁ := movingVertex 0) (a₂ := movingVertex 1)
    (stdSimplex.ext _ _ fun _ ↦ rfl))
  omega

/-- The edge `(0, 5) ⟶ (1, 9)` of `nerve MovingObj`. -/
def movingEdge : movingC _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE (show (⟨0, 5⟩ : MovingObj) ≤ ⟨1, 9⟩ from by decide))

/-- `movingEdge` is not invertible, and `baseProj` sends it to the nondegenerate edge of
`Δ[1]`. -/
theorem movingEdge_directed :
    ¬ (⟨1, 9⟩ : MovingObj) ≤ ⟨0, 5⟩ ∧
      baseProj.app (op ⦋1⦌) movingEdge = stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
  refine ⟨by change ¬ (1 : Fin 2) ≤ 0; decide, ?_⟩
  apply stdSimplex.ext
  intro j
  fin_cases j <;> rfl

/-- `nerve MovingObj` is essentially `ℵ₀`-small, as a homotopy retract of `Δ[1]`, but it is not
`ℵ₀`-small. -/
theorem isEssentiallyKappaSmall_movingC :
    IsEssentiallyKappaSmall movingC Cardinal.aleph0.{0} ∧
      ¬ IsKappaSmall movingC Cardinal.aleph0.{0} := by
  refine ⟨isEssentiallyKappaSmall_of_homotopyRetract baseProj baseIncl
    areHomotopic_baseProj_baseIncl (isEssentiallyKappaSmall_of_finite le_rfl), fun h ↦ ?_⟩
  have := h.vertices.of_injective movingVertex movingVertex_injective
  rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_nat] at this
  exact lt_irrefl _ this

/-! ### Negative test: `Δ[1]` and the point -/

/-- The collapse `Δ[1] ⟶ Δ[0]`. -/
abbrev collapse : (Δ[1] : SSet.{0}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

/-- The minimum-vertex section `Δ[0] ⟶ Δ[1]`. -/
abbrev vertexZero : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 0)

/-- The pointwise minimum `Δ[1] ⊗ Δ[1] ⟶ Δ[1]`. -/
def minHomotopy : (Δ[1] ⊗ Δ[1] : SSet.{0}) ⟶ Δ[1] where
  app _ := ↾fun z ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun j ↦ min ((stdSimplex.objEquiv z.1).toOrderHom j) ((stdSimplex.objEquiv z.2).toOrderHom j),
      fun _ _ h ↦ min_le_min ((stdSimplex.objEquiv z.1).toOrderHom.monotone h)
        ((stdSimplex.objEquiv z.2).toOrderHom.monotone h)⟩)
  naturality _ _ _ := rfl

/-- `minHomotopy` is an ordinary simplicial homotopy from `collapse ≫ vertexZero` to `𝟙 Δ[1]`. -/
theorem minHomotopy_endpoints :
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ minHomotopy =
        collapse ≫ vertexZero ∧
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ minHomotopy = 𝟙 _ := by
  constructor
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro z
    apply stdSimplex.ext
    intro j
    exact min_eq_right (Fin.zero_le _)
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro z
    apply stdSimplex.ext
    intro j
    exact min_eq_left (Fin.le_last _)

/-- `Δ[0]` is `2`-small: it has a single nondegenerate simplex. -/
theorem isKappaSmall_stdSimplex_zero_two : IsKappaSmall (Δ[0] : SSet.{0}) (2 : Cardinal.{0}) := by
  have hdim : ∀ {k : ℕ} (z : (Δ[0] : SSet.{0}) _⦋k⦌), z ∈ Δ[0].nonDegenerate k → k = 0 := by
    intro k z hz
    rw [stdSimplex.mem_nonDegenerate_iff_strictMono] at hz
    by_contra hk
    have hlt := hz (show (0 : Fin (k + 1)) < Fin.last k by
      rw [Fin.lt_def]
      simp only [Fin.val_zero, Fin.val_last]
      omega)
    have h₀ := (z 0).isLt
    have h₁ := (z (Fin.last k)).isLt
    rw [Fin.lt_def] at hlt
    omega
  have hsub : Subsingleton (Δ[0] : SSet.{0}).N := by
    constructor
    intro x y
    obtain ⟨n, ⟨s, hs⟩, rfl⟩ := x.mk_surjective
    obtain ⟨m, ⟨t, ht⟩, rfl⟩ := y.mk_surjective
    obtain rfl := hdim s hs
    obtain rfl := hdim t ht
    have hst : s = t := stdSimplex.ext _ _ fun i ↦ Fin.ext (by
      have := (s i).isLt
      have := (t i).isLt
      omega)
    subst hst
    rfl
  rw [IsKappaSmall, hasCardinalLT_iff_cardinal_mk_lt]
  exact (Cardinal.le_one_iff_subsingleton.2 hsub).trans_lt Cardinal.one_lt_two

/-- `Δ[1]` is minimal with two vertices, so it is not essentially `2`-small. -/
theorem not_isEssentiallyKappaSmall_stdSimplex_one_two :
    ¬ IsEssentiallyKappaSmall (Δ[1] : SSet.{0}) (2 : Cardinal.{0}) := by
  intro h
  have hs := (isKappaSmall_of_isMinimalQuasicategory h (isMinimalQuasicategory_stdSimplex 1)
    (.id _)).vertices
  rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_congr stdSimplex.obj₀Equiv,
    Cardinal.mk_fin] at hs
  exact lt_irrefl _ (by exact_mod_cast hs)

/-- The ordinary homotopy `minHomotopy` is not invertible: `collapse ≫ vertexZero` is not
homotopic to `𝟙 Δ[1]`, since otherwise `Δ[1]` would be essentially `2`-small. -/
theorem not_areHomotopic_collapse_vertexZero :
    ¬ AreHomotopic (collapse ≫ vertexZero) (𝟙 (Δ[1] : SSet.{0})) := fun h ↦
  not_isEssentiallyKappaSmall_stdSimplex_one_two
    (isEssentiallyKappaSmall_of_homotopyRetract collapse vertexZero h
      (isEssentiallyKappaSmall_of_isKappaSmall isKappaSmall_stdSimplex_zero_two))

/-- For the same reason, `collapse ≫ vertexZero` is not a categorical equivalence. -/
example : ¬ SimplicialMap.IsCategoricalEquivalence (collapse ≫ vertexZero) := fun h ↦
  not_isEssentiallyKappaSmall_stdSimplex_one_two
    (isEssentiallyKappaSmall_of_retractCompositeEquivalence collapse vertexZero h
      (isEssentiallyKappaSmall_of_isKappaSmall isKappaSmall_stdSimplex_zero_two))

end EssentiallySmallHomotopyRetractsExamples
