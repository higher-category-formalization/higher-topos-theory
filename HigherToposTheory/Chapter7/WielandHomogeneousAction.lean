module

public import HigherToposTheory.Chapter7.WielandSingularHomotopyQuotient
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete
public import LeanFormalizations.Quasicategories.CodiscreteNerveProjection
public import HigherToposTheory.Chapter1.GeometricKanLifting
public import HigherToposTheory.Chapter1.WeakContractibility


/-!
# The homogeneous model of the Wieland homotopy quotient

The native nerve of the codiscrete category on the original finite kernel
is the simplicial model of its free contractible space. The product with the
actual singular larger circle maps to the existing action-groupoid diagonal
by the homogeneous bar formula. Its fibers are the diagonal group orbits.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

section GroupActionChains

variable {G X : Type u} [Group G] [MulAction G X]

/-- Two chains in a native action groupoid are equal when their underlying
objects and their group labels are equal. -/
theorem actionChain_ext {k : ℕ} {a b : ComposableArrows (ActionCategory G X) k}
    (ho : ∀ i, (a.obj i).back = (b.obj i).back)
    (hm : ∀ i j (f : i ⟶ j), (show G from (a.map f).hom) = (show G from (b.map f).hom)) :
    a = b := by
  fapply CategoryTheory.Functor.ext
  · intro i
    exact (ActionCategory.objEquiv G X).symm.injective (ho i)
  · intro i j f
    apply Functor.Elements.hom_ext
    have he {x y : ActionCategory G X} (h : x = y) :
        (show G from (eqToHom h).hom) = 1 := by
      subst y
      rfl
    simp only [ActionCategory.comp_hom, he, mul_one, one_mul]
    exact hm i j f

/-- A homogeneous tuple of group coordinates and a point determine a chain in
the native action groupoid. Arrows carry labels `gⱼ⁻¹ * gᵢ`. -/
def homogeneousActionChain {k : ℕ} (g : Fin (k + 1) → G) (x : X) :
    ComposableArrows (ActionCategory G X) k where
  obj i := (ActionCategory.objEquiv G X) ((g i)⁻¹ • x)
  map {i j} f := Functor.Elements.homMk ((g j)⁻¹ * g i) (by
    change ((g j)⁻¹ * g i) • ((g i)⁻¹ • x) = (g j)⁻¹ • x
    rw [mul_smul, smul_inv_smul])
  map_id i := by
    apply Functor.Elements.hom_ext
    change (g i)⁻¹ * g i = 1
    simp
  map_comp {i j l} f₁ f₂ := by
    apply Functor.Elements.hom_ext
    change (g l)⁻¹ * g i = ((g l)⁻¹ * g j) * ((g j)⁻¹ * g i)
    rw [mul_assoc, ← mul_assoc (g j), mul_inv_cancel, one_mul]

/-- The actual underlying object at an index. -/
@[simp] theorem homogeneousActionChain_obj {k : ℕ} (g : Fin (k + 1) → G) (x : X)
    (i : Fin (k + 1)) : ((homogeneousActionChain g x).obj i).back = (g i)⁻¹ • x := rfl

/-- The literal group label of each arrow. -/
@[simp] theorem homogeneousActionChain_map {k : ℕ} (g : Fin (k + 1) → G) (x : X)
    {i j : Fin (k + 1)} (f : i ⟶ j) :
    (show G from ((homogeneousActionChain g x).map f).hom) = (g j)⁻¹ * g i := rfl

/-- The homogeneous chain is invariant under simultaneous left translation. -/
theorem homogeneousActionChain_smul {k : ℕ} (g : Fin (k + 1) → G) (x : X) (a : G) :
    homogeneousActionChain (fun i => a * g i) (a • x) = homogeneousActionChain g x := by
  apply actionChain_ext
  · intro i
    simp [mul_inv_rev, mul_smul]
  · intro i j f
    simp [mul_inv_rev, mul_assoc]

/-- Every chain in the actual action groupoid has homogeneous coordinates. -/
theorem homogeneousActionChain_surjective (k : ℕ) :
    Function.Surjective (fun z : (Fin (k + 1) → G) × X => homogeneousActionChain z.1 z.2) := by
  intro a
  let g (i : Fin (k + 1)) : G := (show G from (a.map (homOfLE (Fin.zero_le i))).hom)⁻¹
  let x := (a.obj 0).back
  refine ⟨(g, x), ?_⟩
  apply actionChain_ext
  · intro i
    rw [homogeneousActionChain_obj]
    dsimp only [g, x]
    rw [inv_inv]
    exact (a.map (homOfLE (Fin.zero_le i))).map_val
  · intro i j f
    rw [homogeneousActionChain_map]
    have he : a.map (homOfLE (Fin.zero_le j)) = a.map (homOfLE (Fin.zero_le i)) ≫ a.map f := by
      rw [← a.map_comp]
      congr 1
    have hh := congrArg (fun t : a.obj 0 ⟶ a.obj j => (show G from t.hom)) he
    change (show G from (a.map (homOfLE (Fin.zero_le j))).hom) =
      (show G from (a.map f).hom) * (show G from (a.map (homOfLE (Fin.zero_le i))).hom) at hh
    dsimp only [g]
    rw [inv_inv]
    let b : G := (a.map (homOfLE (Fin.zero_le i))).hom
    let c : G := (a.map (homOfLE (Fin.zero_le j))).hom
    let d : G := (a.map f).hom
    change c * b⁻¹ = d
    change c = d * b at hh
    rw [hh, mul_assoc, mul_inv_cancel, mul_one]

/-- Equality of homogeneous chains is exactly equality up to a common left
translation of all coordinates and the original point. -/
theorem homogeneousActionChain_eq_iff {k : ℕ} (g g' : Fin (k + 1) → G) (x x' : X) :
    homogeneousActionChain g x = homogeneousActionChain g' x' ↔
      ∃ a : G, (∀ i, a * g i = g' i) ∧ a • x = x' := by
  constructor
  · intro he
    let a := g' 0 * (g 0)⁻¹
    refine ⟨a, ?_, ?_⟩
    · intro i
      have hh := congrArg (fun c : ComposableArrows (ActionCategory G X) k =>
        (show G from ((c ⋙ ActionCategory.π G X).map (homOfLE (Fin.zero_le i))))) he
      change (g i)⁻¹ * g 0 = (g' i)⁻¹ * g' 0 at hh
      have hh' := congrArg (fun b : G => b⁻¹) hh
      simp only [mul_inv_rev, inv_inv] at hh'
      change (g' 0 * (g 0)⁻¹) * g i = g' i
      rw [mul_assoc, hh', ← mul_assoc, mul_inv_cancel, one_mul]
    · have hh := congrArg (fun c : ComposableArrows (ActionCategory G X) k => (c.obj 0).back) he
      change (g 0)⁻¹ • x = (g' 0)⁻¹ • x' at hh
      change (g' 0 * (g 0)⁻¹) • x = x'
      rw [mul_smul, hh, smul_inv_smul]
  · rintro ⟨a, hg, hx⟩
    have hg' : (fun i => a * g i) = g' := funext hg
    rw [← hg', ← hx, homogeneousActionChain_smul]

end GroupActionChains

/-- A degreewise surjective simplicial map is a quotient for any simplicial
map constant on all its degreewise fibers. -/
theorem existsUnique_simplicialMap_desc_of_degreewise_surjective {D B Q : SSet.{u}}
    (q : D ⟶ B) (f : D ⟶ Q) (hs : ∀ k, Function.Surjective (q.app k))
    (hsame : ∀ k (x y : D.obj k), q.app k x = q.app k y → f.app k x = f.app k y) :
    ∃! g : B ⟶ Q, q ≫ g = f := by
  let s (k) := (hs k).hasRightInverse.choose
  have hsec (k) (y : B.obj k) : q.app k (s k y) = y := (hs k).hasRightInverse.choose_spec y
  let g : B ⟶ Q := {
    app k := ↾fun y => f.app k (s k y)
    naturality k l t := by
      apply ConcreteCategory.hom_ext
      intro y
      change f.app l (s l (B.map t y)) = Q.map t (f.app k (s k y))
      have he : q.app l (s l (B.map t y)) = q.app l (D.map t (s k y)) := by
        rw [hsec, q.naturality_apply, hsec]
      rw [hsame l _ _ he, f.naturality_apply] }
  refine ⟨g, ?_, ?_⟩
  · ext k x
    exact hsame k _ _ (hsec k (q.app k x))
  · intro g' hg'
    ext k y
    have he := congrArg (fun z : D ⟶ Q => z.app k (s k y)) hg'
    change g'.app k (q.app k (s k y)) = f.app k (s k y) at he
    rw [hsec] at he
    exact he

namespace WielandProfiniteSite

variable (p : ℕ) [Fact p.Prime] {m n : ℕ} (h : n ≤ m)
attribute [local instance] singularCoverMulAction

/-- The homogeneous free space of the actual finite reduction kernel. -/
def singularCoverEG : SSet.{0} := nerve (Codiscrete (singularCoverGroup p h))

omit [Fact (Nat.Prime p)] in
/-- The native terminal lifting property expresses contractibility of this
free space, since it is the nerve of a nonempty codiscrete groupoid. -/
theorem singularCoverEG_terminal_rlp :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (Limits.terminal.from (singularCoverEG p h)) :=
  SSet.rlp_terminal_from_nerveCodiscrete _

omit [Fact (Nat.Prime p)] in
/-- The homogeneous free space is weakly contractible. -/
theorem singularCoverEG_weaklyContractible : IsWeaklyContractible (singularCoverEG p h) := by
  let : Fibration (terminal.from (singularCoverEG p h)) := by
    rw [fibration_iff]
    intro A B f hf
    exact singularCoverEG_terminal_rlp p h f (modelCategoryQuillen.J_le_monomorphisms f hf)
  have hw := (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).1
    (singularCoverEG_terminal_rlp p h)
  let e := terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀
  change simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from (singularCoverEG p h))
  rw [show stdSimplex.isTerminalObj₀.from (singularCoverEG p h) =
    terminal.from (singularCoverEG p h) ≫ e.hom from stdSimplex.isTerminalObj₀.hom_ext _ _]
  let : simplicialGeometricWeakEquivalences.{0}.IsMultiplicative := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ hw (simplicialGeometricWeakEquivalences.of_isIso _)

/-- The finite group acts on its free homogeneous model by left multiplication
in every coordinate. -/
def singularCoverEGTranslation (a : singularCoverGroup p h) : singularCoverEG p h ⟶ singularCoverEG p h :=
  nerveMap (Codiscrete.functorOfFun (fun g : singularCoverGroup p h => a * g))

omit [Fact (Nat.Prime p)] in
/-- The homogeneous model has a free action in each simplicial degree. -/
theorem singularCoverEGTranslation_free (k : SimplexCategoryᵒᵖ) (a : singularCoverGroup p h)
    (z : (singularCoverEG p h).obj k) (he : (singularCoverEGTranslation p h a).app k z = z) : a = 1 := by
  have hcoord := congrArg (fun w : (singularCoverEG p h).obj k => (w.obj 0).as) he
  change a * (z.obj 0).as = (z.obj 0).as at hcoord
  exact mul_right_cancel (hcoord.trans (one_mul _).symm)

omit [Fact (Nat.Prime p)] in
/-- The native action on EG has the original group identity. -/
theorem singularCoverEGTranslation_one : singularCoverEGTranslation p h 1 = 𝟙 _ := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro z
  apply Codiscrete.equivFun.injective
  funext i
  change (1 : singularCoverGroup p h) * (z.obj i).as = _
  exact one_mul _

omit [Fact (Nat.Prime p)] in
/-- The action on EG composes in the original left-action order. -/
theorem singularCoverEGTranslation_comp (a b : singularCoverGroup p h) :
    singularCoverEGTranslation p h b ≫ singularCoverEGTranslation p h a =
      singularCoverEGTranslation p h (a * b) := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro z
  apply Codiscrete.equivFun.injective
  funext i
  change a * (b * (z.obj i).as) = (a * b) * (z.obj i).as
  exact (mul_assoc _ _ _).symm

/-- The literal diagonal action of an original kernel element, by left
multiplication on the homogeneous coordinates and actual circle translation. -/
def singularCoverHomogeneousAction (a : singularCoverGroup p h) :
    singularCoverEG p h ⊗ (wielandSingularCircleFunctor p).obj ⟨m⟩ ⟶
      singularCoverEG p h ⊗ (wielandSingularCircleFunctor p).obj ⟨m⟩ :=
  singularCoverEGTranslation p h a ⊗ₘ singularCoverTranslation p h a

/-- The homogeneous coordinates define the actual diagonal action-groupoid
chain. This is a simplicial map in the original singular simplex index. -/
def singularCoverHomogeneousQuotientMap :
    singularCoverEG p h ⊗ (wielandSingularCircleFunctor p).obj ⟨m⟩ ⟶
      singularCoverHomotopyQuotient p h where
  app k := ↾fun z => homogeneousActionChain (fun i => (z.1.obj i).as) z.2
  naturality k l f := by
    apply ConcreteCategory.hom_ext
    intro z
    apply actionChain_ext
    · intro i
      change ((z.1.obj (f.unop.toOrderHom i)).as)⁻¹ •
          ((wielandSingularCircleFunctor p).obj ⟨m⟩).map f z.2 =
        ((wielandSingularCircleFunctor p).obj ⟨m⟩).map f
          (((z.1.obj (f.unop.toOrderHom i)).as)⁻¹ • z.2)
      exact (singularCover_map_smul p h f _ z.2).symm
    · intro i j g
      rfl

/-- Every simplex of the native action-groupoid diagonal has a homogeneous
representative. -/
theorem singularCoverHomogeneousQuotientMap_surjective (k : SimplexCategoryᵒᵖ) :
    Function.Surjective ((singularCoverHomogeneousQuotientMap p h).app k) := by
  rcases k with ⟨⟨k⟩⟩
  intro a
  obtain ⟨⟨g, x⟩, he⟩ := homogeneousActionChain_surjective k a
  refine ⟨(Codiscrete.equivFun.symm g, x), ?_⟩
  exact he

/-- The homogeneous quotient map is invariant under the literal diagonal action. -/
theorem singularCoverHomogeneousAction_comp_quotient (a : singularCoverGroup p h) :
    singularCoverHomogeneousAction p h a ≫ singularCoverHomogeneousQuotientMap p h =
      singularCoverHomogeneousQuotientMap p h := by
  ext k z
  exact homogeneousActionChain_smul (fun i => (z.1.obj i).as) z.2 a

/-- The actual homogeneous product has a free diagonal action: if a translation
fixes a simplex, its value on the first group coordinate forces the label to be 1. -/
theorem singularCoverHomogeneousAction_free (k : SimplexCategoryᵒᵖ) (a : singularCoverGroup p h)
    (z : (singularCoverEG p h ⊗ (wielandSingularCircleFunctor p).obj ⟨m⟩).obj k)
    (he : (singularCoverHomogeneousAction p h a).app k z = z) : a = 1 := by
  have hx := congrArg (fun w : (singularCoverEG p h ⊗
    (wielandSingularCircleFunctor p).obj ⟨m⟩).obj k => (w.1.obj 0).as) he
  change a * (z.1.obj 0).as = (z.1.obj 0).as at hx
  exact mul_right_cancel (hx.trans (one_mul _).symm)

/-- Equality in the actual quotient occurs exactly on diagonal orbits in every degree. -/
theorem singularCoverHomogeneousQuotientMap_eq_iff (k : SimplexCategoryᵒᵖ)
    (x y : (singularCoverEG p h ⊗ (wielandSingularCircleFunctor p).obj ⟨m⟩).obj k) :
    (singularCoverHomogeneousQuotientMap p h).app k x =
      (singularCoverHomogeneousQuotientMap p h).app k y ↔
        ∃ a : singularCoverGroup p h, (singularCoverHomogeneousAction p h a).app k x = y := by
  rcases k with ⟨⟨k⟩⟩
  constructor
  · intro he
    obtain ⟨a, hg, hx⟩ := (homogeneousActionChain_eq_iff
      (fun i => (x.1.obj i).as) (fun i => (y.1.obj i).as) x.2 y.2).1 he
    refine ⟨a, Prod.ext ?_ hx⟩
    apply Codiscrete.equivFun.injective
    funext i
    exact hg i
  · rintro ⟨a, rfl⟩
    exact (homogeneousActionChain_smul (fun i => (x.1.obj i).as) x.2 a).symm

/-- The identity finite group element acts by the identity simplicial map. -/
theorem singularCoverHomogeneousAction_one :
    singularCoverHomogeneousAction p h 1 = 𝟙 _ := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro z
  apply Prod.ext
  · apply Codiscrete.equivFun.injective
    funext i
    change (1 : singularCoverGroup p h) * (z.1.obj i).as = _
    exact one_mul _
  · exact one_smul (singularCoverGroup p h) z.2

/-- The diagonal translations compose in the native left-action order. -/
theorem singularCoverHomogeneousAction_comp (a b : singularCoverGroup p h) :
    singularCoverHomogeneousAction p h b ≫ singularCoverHomogeneousAction p h a =
      singularCoverHomogeneousAction p h (a * b) := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro z
  apply Prod.ext
  · apply Codiscrete.equivFun.injective
    funext i
    change a * (b * (z.1.obj i).as) = (a * b) * (z.1.obj i).as
    exact (mul_assoc _ _ _).symm
  · exact (mul_smul a b z.2).symm

/-- The homogeneous product quotient has its literal simplicial universal
property, including after product with an arbitrary parameter simplicial set.
Every invariant parameterized map factors uniquely through the native action nerve. -/
theorem singularCoverHomogeneousQuotientMap_tensor_desc (T Q : SSet.{0})
    (f : (singularCoverEG p h ⊗ (wielandSingularCircleFunctor p).obj ⟨m⟩) ⊗ T ⟶ Q)
    (hf : ∀ a, (singularCoverHomogeneousAction p h a ▷ T) ≫ f = f) :
    ∃! g : singularCoverHomotopyQuotient p h ⊗ T ⟶ Q,
      (singularCoverHomogeneousQuotientMap p h ▷ T) ≫ g = f := by
  let D := (singularCoverEG p h ⊗ (wielandSingularCircleFunctor p).obj ⟨m⟩) ⊗ T
  let B := singularCoverHomotopyQuotient p h ⊗ T
  let q : D ⟶ B := singularCoverHomogeneousQuotientMap p h ▷ T
  have hs (k) : Function.Surjective (q.app k) := by
    rintro ⟨y, t⟩
    obtain ⟨x, hx⟩ := singularCoverHomogeneousQuotientMap_surjective p h k y
    exact ⟨(x, t), Prod.ext hx rfl⟩
  have hsame (k) (x y : D.obj k) (he : q.app k x = q.app k y) : f.app k x = f.app k y := by
    have hfst : (singularCoverHomogeneousQuotientMap p h).app k x.1 =
        (singularCoverHomogeneousQuotientMap p h).app k y.1 := congrArg Prod.fst he
    have hsnd : x.2 = y.2 := congrArg (fun z : B.obj k => z.2) he
    obtain ⟨a, ha⟩ := (singularCoverHomogeneousQuotientMap_eq_iff p h k x.1 y.1).1 hfst
    have hxy : (singularCoverHomogeneousAction p h a ▷ T).app k x = y := Prod.ext ha hsnd
    have hh := congrArg (fun g : D ⟶ Q => g.app k x) (hf a)
    exact hh.symm.trans (congrArg (f.app k) hxy)
  exact existsUnique_simplicialMap_desc_of_degreewise_surjective q f hs hsame

/-- The homogeneous product quotient has its literal simplicial universal
property: every invariant map factors uniquely through the native action nerve. -/
theorem singularCoverHomogeneousQuotientMap_desc (Q : SSet.{0})
    (f : singularCoverEG p h ⊗ (wielandSingularCircleFunctor p).obj ⟨m⟩ ⟶ Q)
    (hf : ∀ a, singularCoverHomogeneousAction p h a ≫ f = f) :
    ∃! g : singularCoverHomotopyQuotient p h ⟶ Q, singularCoverHomogeneousQuotientMap p h ≫ g = f := by
  let D := singularCoverEG p h ⊗ (wielandSingularCircleFunctor p).obj ⟨m⟩
  let B := singularCoverHomotopyQuotient p h
  let q := singularCoverHomogeneousQuotientMap p h
  have hs (k) := singularCoverHomogeneousQuotientMap_surjective p h k
  have hsame (k) (x y : D.obj k) (he : q.app k x = q.app k y) : f.app k x = f.app k y := by
    obtain ⟨a, ha⟩ := (singularCoverHomogeneousQuotientMap_eq_iff p h k x y).1 he
    have hh := congrArg (fun g : D ⟶ Q => g.app k x) (hf a)
    exact hh.symm.trans (congrArg (f.app k) ha)
  exact existsUnique_simplicialMap_desc_of_degreewise_surjective q f hs hsame


end WielandProfiniteSite

end HigherToposTheory
